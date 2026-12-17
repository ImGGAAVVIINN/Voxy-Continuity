package me.cortex.voxy.client.core.model;

import it.unimi.dsi.fastutil.ints.IntOpenHashSet;
import it.unimi.dsi.fastutil.objects.Object2IntMap;
import it.unimi.dsi.fastutil.objects.Object2IntOpenHashMap;
import it.unimi.dsi.fastutil.objects.ObjectOpenHashSet;
import it.unimi.dsi.fastutil.objects.ObjectSet;
import me.cortex.voxy.client.core.gl.GlBuffer;
import me.cortex.voxy.client.core.gl.GlTexture;
import me.cortex.voxy.client.core.model.bakery.SoftwareModelTextureBakery;
import me.cortex.voxy.client.core.rendering.util.UploadStream;
import me.cortex.voxy.client.config.VoxyConfig;
import me.cortex.voxy.common.Logger;
import me.cortex.voxy.common.util.MemoryBuffer;
import me.cortex.voxy.common.util.Pair;
import me.cortex.voxy.common.world.other.Mapper;
import net.fabricmc.loader.api.FabricLoader;
import net.minecraft.client.Minecraft;
import net.minecraft.client.color.block.BlockTintSource;
import net.minecraft.client.renderer.block.BlockAndTintGetter;
import net.minecraft.client.renderer.chunk.ChunkSectionLayer;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.core.registries.Registries;
import net.minecraft.resources.Identifier;
import net.minecraft.tags.BlockTags;
import net.minecraft.world.level.CardinalLighting;
import net.minecraft.world.level.ColorResolver;
import net.minecraft.world.level.LightLayer;
import net.minecraft.world.level.biome.Biome;
import net.minecraft.world.level.biome.Biomes;
import net.minecraft.world.level.block.LiquidBlock;
import net.minecraft.world.level.block.StairBlock;
import net.minecraft.world.level.block.entity.BlockEntity;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.lighting.LevelLightEngine;
import net.minecraft.world.level.material.FluidState;
import org.jetbrains.annotations.Nullable;
import org.lwjgl.system.MemoryUtil;

import java.lang.invoke.VarHandle;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.ConcurrentLinkedDeque;
import java.util.concurrent.locks.ReentrantLock;

import static me.cortex.voxy.client.core.model.ModelStore.MODEL_SIZE;
import static org.lwjgl.opengl.ARBDirectStateAccess.nglTextureSubImage2D;
import static org.lwjgl.opengl.GL11.*;

//Manages the storage and updating of model states, textures and colours

//Also has a fast long[] based metadata lookup for when the terrain mesher needs to look up the face occlusion data

//TODO: support more than 65535 states, what should actually happen is a blockstate is registered, the model data is generated, then compared
// to all other models already loaded, if it is a duplicate, create a mapping from the id to the already loaded id, this will help with meshing aswell
// as leaves and such will be able to be merged



//TODO: NOTE!!! is it worth even uploading as a 16x16 texture, since automatic lod selection... doing 8x8 textures might be perfectly ok!!!
// this _quarters_ the memory requirements for the texture atlas!!! WHICH IS HUGE saving
public class ModelFactory {
    public static final int MODEL_TEXTURE_SIZE = 16;
    public static final int LAYERS = Integer.numberOfTrailingZeros(MODEL_TEXTURE_SIZE);

    private static final byte CTM_STATE_UNKNOWN = 0;
    private static final byte CTM_STATE_SENSITIVE = 1;
    private static final byte CTM_STATE_INSENSITIVE = 2;
    //Number of neighbor block ids in a CTM signature: the 26 face adjacent, edge and corner neighbors, which
    //covers every position the connected texture methods of e.g. Continuity can query
    public static final int CTM_SIGNATURE_LENGTH = 26;
    //All air neighbor signature, the context free (default) bake of a block doubles as this variant
    private static final long[] ISOLATED_CTM_SIG = new long[CTM_SIGNATURE_LENGTH];

    //Canonical order of the 26 signature entries: dz, dy and dx each iterating -1, 0, 1 with the center
    //(0, 0, 0) skipped. Both the model bake (SoftwareModelTextureBakery.CtmLevel) and the mesher
    //(RenderDataFactory) must use this exact ordering
    public static int ctmSignatureSlot(int dx, int dy, int dz) {
        if (dx < -1 || dx > 1 || dy < -1 || dy > 1 || dz < -1 || dz > 1) {
            return -1;
        }
        int idx = ((dz + 1) * 3 + (dy + 1)) * 3 + (dx + 1);
        if (idx == 13) {
            return -1;//Center, this is the block being baked, not a neighbor
        }
        return idx > 13 ? idx - 1 : idx;
    }

    //TODO: replace the fluid BlockState with a client model id integer of the fluidState, requires looking up
    // the fluid state in the mipper
    private record ModelEntry(ColourDepthTextureData down, ColourDepthTextureData up, ColourDepthTextureData north, ColourDepthTextureData south, ColourDepthTextureData west, ColourDepthTextureData east, int fluidBlockStateId, int tintingColour) {
        public ModelEntry(ColourDepthTextureData[] textures, int fluidBlockStateId, int tintingColour) {
            this(textures[0], textures[1], textures[2], textures[3], textures[4], textures[5], fluidBlockStateId, tintingColour);
        }
    }

    private final Biome DEFAULT_BIOME = Minecraft.getInstance().level.registryAccess().lookupOrThrow(Registries.BIOME).getValue(Biomes.PLAINS);

    public final SoftwareModelTextureBakery bakery2;
    private final long bakeScratchBuffer = MemoryUtil.nmemAlloc(MODEL_TEXTURE_SIZE*MODEL_TEXTURE_SIZE*8*6);
    //Second scratch buffer used by the CTM sensitivity probe (baked with all neighbors being the block itself)
    private final long probeScratchBuffer;

    //Whether connected textures aware baking is active (continuity loaded and a fabric renderer is available)
    private final boolean ctmEnabled;
    //Per block state id CTM sensitivity: 0 = not probed, 1 = context sensitive, 2 = probed insensitive
    private final byte[] ctmFlags;
    //Copy-on-write map of (blockId, 26 neighbor block ids) -> model id for CTM sensitive blocks
    private volatile VariantTable variantTable = new VariantTable(16);
    //Variant puts waiting to be applied to variantTable, keyed by (blockId, signature) so repeated puts
    //(e.g. an in flight marker overwritten by the resolved id) collapse onto one entry in O(1). Applying
    //a put rebuilds the whole table, so instead of rebuilding once per resolved variant (quadratic in the
    //number of variants) puts are batched and applied with a single rebuild per processAllThings pass.
    //Guarded by blockStatesInFlightLock
    private final java.util.HashMap<VariantKey, Integer> pendingVariantPuts = new java.util.HashMap<>();
    //Array keyed wrapper giving value equality over the 26 long signature
    private static final class VariantKey {
        final int blockId;
        final long[] sig;

        VariantKey(int blockId, long[] sig) {
            this.blockId = blockId;
            this.sig = sig;
        }

        @Override
        public int hashCode() {
            int h = this.blockId;
            for (int i = 0; i < CTM_SIGNATURE_LENGTH; i++) {
                long v = this.sig[i];
                h = h*31 + (int) (v ^ (v >>> 32));
            }
            return h;
        }

        @Override
        public boolean equals(Object o) {
            if (!(o instanceof VariantKey other) || other.blockId != this.blockId) {
                return false;
            }
            return VariantTable.sigMatches(this.sig, other.sig);
        }
    }


    //Model data might also contain a constant colour if the colour resolver produces a constant colour, this saves space in the
    // section buffer reverse indexing

    //model data also contains if a face should be randomly rotated,flipped etc to get rid of moire effect
    // this would be done in the fragment shader

    //The Meta-cache contains critical information needed for meshing, colour provider bit, per-face = is empty, has alpha, is solid, full width, full height
    // alpha means that some pixels have alpha values and belong in the translucent rendering layer,
    // is empty means that the face is air/shouldent be rendered as there is nothing there
    // is solid means that every pixel is fully opaque
    // full width, height, is if the blockmodel dimentions occupy a full block, e.g. comparator, some faces do some dont and some only in a specific axis

    //FIXME: the issue is e.g. leaves are translucent but the alpha value is used to colour the leaves, so a block can have alpha but still be only made up of transparent or opaque pixels
    // will need to find a way to send this info to the shader via the material, if it is in the opaque phase render as transparent with blending shiz

    //TODO: ADD an occlusion mask that can be queried (16x16 pixels takes up 4 longs) this mask shows what pixels are exactly occluded at the edge of the block
    // so that full block occlusion can work nicely


    //TODO: what might work maybe, is that all the transparent pixels should be set to the average of the other pixels
    // that way the block is always "fully occluding" (if the block model doesnt cover the entire thing), maybe
    // this has some issues with quad merging
    //TODO: ACTUALLY, full out all the transparent pixels that are _within_ the bounding box of the model
    // this will mean that when quad merging and rendering, the transparent pixels of the block where there shouldent be
    // might still work???

    // this has an issue with scaffolding i believe tho, so maybe make it a probability to render??? idk
    private final long[] metadataCache;
    private final int[] fluidStateLUT;

    //Provides a map from id -> model id as multiple ids might have the same internal model id
    private final int[] idMappings;
    private final Object2IntOpenHashMap<ModelEntry> modelTexture2id = new Object2IntOpenHashMap<>();

    //Contains the set of all block ids that are currently inflight/being baked
    // this is required due to "async" nature of gpu feedback
    private final IntOpenHashSet blockStatesInFlight = new IntOpenHashSet();
    private final ReentrantLock blockStatesInFlightLock = new ReentrantLock();

    private final List<Biome> biomes = new ArrayList<>();
    private record ModelBlockStatePair(int model, BlockState state) {}
    private final List<ModelBlockStatePair> modelsRequiringBiomeColours = new ArrayList<>();

    private final Mapper mapper;
    private final ModelStore storage;

    private final ConcurrentLinkedDeque<BlockBake> bakeQueue = new ConcurrentLinkedDeque<>();

    private final ConcurrentLinkedDeque<ResultUploader> uploadResults = new ConcurrentLinkedDeque<>();

    private Object2IntMap<BlockState> customBlockStateIdMapping;
    private final boolean rasterUV;

    //TODO: NOTE!!! is it worth even uploading as a 16x16 texture, since automatic lod selection... doing 8x8 textures might be perfectly ok!!!
    // this _quarters_ the memory requirements for the texture atlas!!! WHICH IS HUGE saving
    public ModelFactory(Mapper mapper, ModelStore storage) {
        this.mapper = mapper;
        this.storage = storage;
        boolean ctmRequested = FabricLoader.getInstance().isModLoaded("continuity") && VoxyConfig.CONFIG.connectedTextures;
        this.bakery2 = new SoftwareModelTextureBakery(mapper, ctmRequested);
        this.bakery2.setupTexture();
        this.ctmEnabled = this.bakery2.isCtmActive();
        this.probeScratchBuffer = this.ctmEnabled?MemoryUtil.nmemAlloc(MODEL_TEXTURE_SIZE*MODEL_TEXTURE_SIZE*8*6):0;
        this.ctmFlags = this.ctmEnabled?new byte[1<<20]:null;

        this.rasterUV = false;

        this.metadataCache = new long[1<<16];
        this.fluidStateLUT = new int[1<<16];
        this.idMappings = new int[1<<20];//Max of 1 million blockstates mapping to 65k model states
        Arrays.fill(this.idMappings, -1);
        Arrays.fill(this.fluidStateLUT, -1);

        this.modelTexture2id.defaultReturnValue(-1);
        this.addEntry(0);//Add air as the first entry
    }

    public void setCustomBlockStateMapping(Object2IntMap<BlockState> mapping) {
        this.customBlockStateIdMapping = mapping;
    }

    private static final record BlockBake(int blockId, BlockState state, long[] ctmSig) {
    }

    private BlockState resolveBlockState(int blockId) {
        var blockState = this.mapper.getBlockStateFromBlockId(blockId);
        if (blockState.getBlock() instanceof StairBlock sb) {
                /*
                if (sb.baseState.hasProperty(BlockStateProperties.WATERLOGGED)) {
                    blockState = sb.baseState.setValue(BlockStateProperties.WATERLOGGED, blockState.getValue(BlockStateProperties.WATERLOGGED));
                } else {
                    blockState = sb.baseState;
                }*/
            blockState = sb.baseState.getBlock().withPropertiesOf(blockState);
        }
        return blockState;
    }

    public boolean addEntry(int blockId) {
        return this.addEntry(blockId, null);
    }

    //ctmSig non null requests a bake of the specific CTM variant of the block keyed by the 26 neighbor
    // block ids, the default model of the block is required to already exist/be in flight
    public boolean addEntry(int blockId, long[] ctmSig) {
        if (ctmSig != null) {
            var blockState = this.resolveBlockState(blockId);
            this.blockStatesInFlightLock.lock();
            try {
                if (this.variantGetIncludingPending(blockId, ctmSig) != VariantTable.ABSENT) {
                    //Variant is already baked or in flight
                    return false;
                }

                VarHandle.loadLoadFence();

                this.addPendingVariant(blockId, ctmSig, VariantTable.IN_FLIGHT);
                this.bakeQueue.add(new BlockBake(blockId, blockState, ctmSig));
                return true;
            } finally {
                this.blockStatesInFlightLock.unlock();
            }
        }

        if (this.idMappings[blockId] != -1) {
            return false;
        }



        var blockState = this.resolveBlockState(blockId);

        //We do this first so that it is always guarenteed that fluid models are ordered before the block models

        //Before we enqueue the baking of this blockstate, we must check if it has a fluid state associated with it
        // if it does, we must ensure that it is (effectivly) baked BEFORE we bake this blockstate
        boolean isFluid = blockState.getBlock() instanceof LiquidBlock;
        if ((!isFluid) && (!blockState.getFluidState().isEmpty())) {
            //Insert into the fluid LUT
            var fluidState = blockState.getFluidState().createLegacyBlock();

            int fluidStateId = this.mapper.getIdForBlockState(fluidState);

            if (this.idMappings[fluidStateId] == -1) {
                //Dont have to check for inflight as that is done recursively :p

                //This is a hack but does work :tm: due to how the download stream is setup
                // it should enforce that the fluid state is processed before our blockstate
                addEntry(fluidStateId);
            }
        }

        //We are (probably) going to be baking the block id
        // check that it is currently not inflight, if it is, return as its already being baked
        // else add it to the flight as it is going to be baked
        this.blockStatesInFlightLock.lock();
        try {
            if (!this.blockStatesInFlight.add(blockId)) {
                //Block baking is already in-flight
                return false;
            }

            VarHandle.loadLoadFence();

            //We must do this in here as otherwise there is a race condition, the order in which blocks are added to the
            // blockStatesInFlight must be the the oder they are added to the bake queue

            //We need to get it twice cause of threading
            if (this.idMappings[blockId] != -1) {
                return false;
            }
            this.bakeQueue.add(new BlockBake(blockId, blockState, null));
            return true;

        } finally {
            this.blockStatesInFlightLock.unlock();
        }
    }

    private boolean processModelResult() {
        var bake = this.bakeQueue.poll();
        if (bake == null) return false;

        int flags = this.bakery2.renderToOutput(bake.state, this.bakeScratchBuffer, this.rasterUV, bake.ctmSig);
        ColourDepthTextureData[] textureData = readTextureData(this.bakeScratchBuffer);

        //CTM sensitivity probe: render the block a second time with all 6 face neighbors being the block
        // itself. If the output differs from the context free bake the model reacts to its neighbors (e.g.
        // Continuity CTM), so every neighbor signature needs its own model variant for this block.
        // The probe result is processed as a variant below so its model id is available immediately.
        ColourDepthTextureData[] probeTextureData = null;
        int probeFlags = 0;
        long[] selfSig = null;
        if (this.ctmEnabled && bake.ctmSig == null && !(bake.state.getBlock() instanceof LiquidBlock)
                && this.ctmFlags[bake.blockId] == CTM_STATE_UNKNOWN) {
            selfSig = new long[CTM_SIGNATURE_LENGTH];
            Arrays.fill(selfSig, bake.blockId);
            probeFlags = this.bakery2.renderToOutput(bake.state, this.probeScratchBuffer, this.rasterUV, selfSig);
            boolean sensitive = probeFlags != flags || !buffersEqual(this.bakeScratchBuffer, this.probeScratchBuffer);
            //NOTE: the flag is written before idMappings is published (in processTextureBakeResult below),
            // mesh threads read the flag only after they observe a model id for this block, so the flag is
            // guaranteed to be visible to them
            this.ctmFlags[bake.blockId] = sensitive ? CTM_STATE_SENSITIVE : CTM_STATE_INSENSITIVE;
            if (sensitive) {
                probeTextureData = readTextureData(this.probeScratchBuffer);
            } else {
                selfSig = null;
            }
        }

        //The probe variant is processed BEFORE the default bake so that no mesh thread can ever observe the
        // completed default model without the probe variant also being present
        if (probeTextureData != null) {
            ChunkSectionLayer probeLayer = computeLayer(probeTextureData, probeFlags, bake.state);
            var probeResult = this.processTextureBakeResult(bake.blockId, bake.state, probeTextureData,
                    (probeFlags&1)!=0, (probeFlags&2)!=0, probeLayer, selfSig);
            if (probeResult != null) {
                this.uploadResults.add(probeResult);
            }
        }

        ChunkSectionLayer layer = computeLayer(textureData, flags, bake.state);
        var bakeResult = this.processTextureBakeResult(bake.blockId, bake.state, textureData, (flags&1)!=0, (flags&2)!=0, layer, bake.ctmSig);
        if (bakeResult!=null) {
            this.uploadResults.add(bakeResult);
        }

        if (probeTextureData != null) {
            //The context free bake IS the all air neighbor variant of this block, register it as such so
            // that cells surrounded by air dont need an extra bake round trip
            this.putVariant(bake.blockId, ISOLATED_CTM_SIG, this.idMappings[bake.blockId]);
        }
        return !this.bakeQueue.isEmpty();
    }

    private static ColourDepthTextureData[] readTextureData(long ptr) {
        ColourDepthTextureData[] textureData = new ColourDepthTextureData[6];
        final int FACE_SIZE = MODEL_TEXTURE_SIZE * MODEL_TEXTURE_SIZE;
        for (int face = 0; face < 6; face++) {
            long faceDataPtr = ptr + (FACE_SIZE * 4) * face * 2;
            int[] colour = new int[FACE_SIZE];
            int[] depth = new int[FACE_SIZE];

            //Copy out colour
            for (int i = 0; i < FACE_SIZE; i++) {
                long value = MemoryUtil.memGetLong(faceDataPtr+i*8);
                colour[i] = (int)value;
                depth[i] = (int) (value>>>32);
            }
            textureData[face] = new ColourDepthTextureData(colour, depth, MODEL_TEXTURE_SIZE, MODEL_TEXTURE_SIZE);
        }
        return textureData;
    }

    private static boolean buffersEqual(long a, long b) {
        final int PIXELS = MODEL_TEXTURE_SIZE * MODEL_TEXTURE_SIZE * 6;
        for (int i = 0; i < PIXELS; i++) {
            if (MemoryUtil.memGetLong(a + (long) i*8) != MemoryUtil.memGetLong(b + (long) i*8)) {
                return false;
            }
        }
        return true;
    }

    private static ChunkSectionLayer computeLayer(ColourDepthTextureData[] textureData, int flags, BlockState state) {
        ChunkSectionLayer layer = null;
        if (layer==null && (flags&4)!=0) {
            //we do an extra check here to be sure texture is translucent

            //TODO: check this is right
            boolean anyTranslucent = false;
            for (var face : textureData) {
                anyTranslucent|=TextureUtils.hasTranslucentPixel(face);
                if (anyTranslucent) break;
            }
            if (anyTranslucent) {
                layer = ChunkSectionLayer.TRANSLUCENT;
            } else {
                boolean solid = true;
                for (var face : textureData) {
                    solid&=TextureUtils.isSolidWhereDrawn(face);
                    if (!solid) break;
                }
                if (solid) {
                    layer = ChunkSectionLayer.SOLID;
                } else {
                    layer = ChunkSectionLayer.CUTOUT;
                }
            }
        }
        if (layer==null && (flags&8)!=0) {
            layer = ChunkSectionLayer.CUTOUT;
        }
        if (state.is(BlockTags.LEAVES)) {
            layer = ChunkSectionLayer.SOLID;
        }
        if (layer == null) {
            layer = ChunkSectionLayer.SOLID;
        }
        return layer;
    }

    private final ConcurrentLinkedDeque<Mapper.BiomeEntry> biomeQueue = new ConcurrentLinkedDeque<>();
    public void addBiome(Mapper.BiomeEntry biome) {
        this.biomeQueue.add(biome);
    }

    public boolean processAllThings() {
        var biomeEntry = this.biomeQueue.poll();
        while (biomeEntry != null) {
            var biomeRegistry = Minecraft.getInstance().level.registryAccess().lookupOrThrow(Registries.BIOME);
            var mcbiomeEntry = biomeRegistry.get(Identifier.parse(biomeEntry.biome));
            if (!mcbiomeEntry.isPresent()) {
                Logger.warn("Could not find biome: " + biomeEntry.biome + " using default");
            }
            var res = this.addBiome0(biomeEntry.id, mcbiomeEntry.isPresent()?mcbiomeEntry.orElseThrow().value():DEFAULT_BIOME);
            if (res != null) {
                this.uploadResults.add(res);
            }
            biomeEntry = this.biomeQueue.poll();
        }

        while (this.processModelResult());
        //Apply the variant puts produced above in a single batch (see putVariant/flushVariantPuts)
        this.flushVariantPuts();
        return (this.blockStatesInFlight.size()!=0)||(!this.bakeQueue.isEmpty())||!this.biomeQueue.isEmpty();
    }

    public void processUploads() {
        var upload = this.uploadResults.poll();
        if (upload==null) return;

        glPixelStorei(GL_UNPACK_ROW_LENGTH, 0);
        glPixelStorei(GL_UNPACK_SKIP_PIXELS, 0);
        glPixelStorei(GL_UNPACK_SKIP_ROWS, 0);
        glPixelStorei(GL_UNPACK_ALIGNMENT, 4);
        do {
            upload.upload(this.storage);
            upload.free();
            upload = this.uploadResults.poll();
        } while (upload != null);
        UploadStream.INSTANCE.commit();
    }

    private interface ResultUploader {
        void upload(ModelStore store);
        void free();
    }

    private static final class ModelBakeResultUpload implements ResultUploader {
        private final MemoryBuffer model = new MemoryBuffer(MODEL_SIZE).zero();
        private final MemoryBuffer texture;
        private final boolean hasMips;

        public int modelId = -1;

        public int biomeUploadIndex = -1;
        public @Nullable MemoryBuffer biomeUpload;

        private ModelBakeResultUpload(boolean useMips) {
            this.hasMips = useMips;
            this.texture = new MemoryBuffer((2L*3*(useMips?computeSizeWithMips(MODEL_TEXTURE_SIZE):MODEL_TEXTURE_SIZE*MODEL_TEXTURE_SIZE))*4);
        }

        public void upload(ModelStore store) {//Uploads and resets for reuse
            this.upload(store.modelBuffer, store.modelColourBuffer, store.textures);
        }

        public void upload(GlBuffer modelBuffer, GlBuffer colourBuffer, GlTexture atlas) {//Uploads and resets for reuse
            this.model.cpyTo(UploadStream.INSTANCE.upload(modelBuffer, (long) this.modelId * MODEL_SIZE, MODEL_SIZE));
            if (this.biomeUploadIndex != -1) {
                this.biomeUpload.cpyTo(UploadStream.INSTANCE.upload(colourBuffer, this.biomeUploadIndex * 4L, this.biomeUpload.size));
                this.biomeUploadIndex = -1;
                this.biomeUpload.free();
                this.biomeUpload = null;
            }

            int X = (this.modelId&0xFF) * MODEL_TEXTURE_SIZE*3;
            int Y = ((this.modelId>>8)&0xFF) * MODEL_TEXTURE_SIZE*2;

            long cAddr = this.texture.address;
            int fmt = atlas.getPixelTransferFormat();
            int dtype = atlas.getPixelDataFormat();
            for (int lvl = 0; lvl < (this.hasMips?LAYERS:1); lvl++) {
                nglTextureSubImage2D(atlas.id, lvl, X >> lvl, Y >> lvl, (MODEL_TEXTURE_SIZE*3) >> lvl, (MODEL_TEXTURE_SIZE*2) >> lvl, fmt, dtype, cAddr);
                cAddr += (MODEL_TEXTURE_SIZE*MODEL_TEXTURE_SIZE*3*2*4)>>(lvl<<1);
            }

            this.modelId = -1;
        }

        public void free() {
            this.model.free();
            this.texture.free();
            if (this.biomeUpload != null) {
                this.biomeUpload.free();
            }
        }
    }

    private ModelBakeResultUpload processTextureBakeResult(int blockId, BlockState blockState, ColourDepthTextureData[] textureData, boolean isShaded, boolean darkenedTinting, ChunkSectionLayer layer, long[] ctmSig) {
        boolean isVariant = ctmSig != null;
        if (!isVariant) {
            if (this.idMappings[blockId] != -1) {
                //This should be impossible to reach as it means that multiple bakes for the same blockId happened and where inflight at the same time!
                throw new IllegalStateException("Block id already added: " + blockId + " for state: " + blockState);
            }

            this.blockStatesInFlightLock.lock();
            if (!this.blockStatesInFlight.contains(blockId)) {
                this.blockStatesInFlightLock.unlock();
                throw new IllegalStateException("processing a texture bake result but the block state was not in flight!!");
            }
            this.blockStatesInFlightLock.unlock();
        } else {
            //Variant results are deduplicated against the variant table instead, a variant that was already
            // resolved (e.g. raced with the probe registration) is simply dropped
            this.blockStatesInFlightLock.lock();
            int existing = this.variantGetIncludingPending(blockId, ctmSig);
            this.blockStatesInFlightLock.unlock();
            if (existing >= 0) {
                return null;
            }
        }

        //TODO: add thing for `blockState.hasEmissiveLighting()` and `blockState.getLuminance()`

        boolean isFluid = blockState.getBlock() instanceof LiquidBlock;
        int modelId = -1;


        int clientFluidStateId = -1;

        if ((!isFluid) && (!blockState.getFluidState().isEmpty())) {
            //Insert into the fluid LUT
            var fluidState = blockState.getFluidState().createLegacyBlock();

            int fluidStateId = this.mapper.getIdForBlockState(fluidState);

            clientFluidStateId = this.idMappings[fluidStateId];
            if (clientFluidStateId == -1) {
                throw new IllegalStateException("Block has a fluid state but fluid state is not already baked!!!");
            }
        }

        var tintSources = getTintSources(blockState);

        boolean isBiomeColourDependent = false;
        if (tintSources != null) {
            isBiomeColourDependent = isBiomeDependentColour(tintSources, blockState);
        }

        ModelEntry entry;
        {//Deduplicate same entries
            entry = new ModelEntry(textureData, clientFluidStateId, isBiomeColourDependent||tintSources==null?-1:captureColourConstant(tintSources, blockState, DEFAULT_BIOME)|0xFF000000);
            int possibleDuplicate = this.modelTexture2id.getInt(entry);
            if (possibleDuplicate != -1) {//Duplicate found
                if (isVariant) {
                    this.putVariant(blockId, ctmSig, possibleDuplicate);
                    return null;
                }
                this.idMappings[blockId] = possibleDuplicate;
                modelId = possibleDuplicate;
                //Remove from flight
                this.blockStatesInFlightLock.lock();
                if (!this.blockStatesInFlight.remove(blockId)) {
                    this.blockStatesInFlightLock.unlock();
                    throw new IllegalStateException();
                }
                this.blockStatesInFlightLock.unlock();
                return null;
            } else {//Not a duplicate so create a new entry
                if (this.modelTexture2id.size() >= (1<<16)) {
                    //Model ids are limited to 16 bits by the texture atlas/metadata layout, degrade
                    // gracefully instead of silently corrupting the upload addressing
                    return this.degradeModelSpaceExhausted(blockId, ctmSig, isVariant, blockState);
                }
                modelId = this.modelTexture2id.size();
                //NOTE: we set the mapping at the very end so that race conditions with this and getMetadata dont occur
                //this.idMappings[blockId] = modelId;
                this.modelTexture2id.put(entry, modelId);
            }
        }

        if (isFluid) {
            this.fluidStateLUT[modelId] = modelId;
        } else if (clientFluidStateId != -1) {
            this.fluidStateLUT[modelId] = clientFluidStateId;
        }


        int checkMode = layer==ChunkSectionLayer.SOLID?TextureUtils.WRITE_CHECK_STENCIL:TextureUtils.WRITE_CHECK_ALPHA;




        ModelBakeResultUpload uploadResult = new ModelBakeResultUpload(!this.rasterUV);
        uploadResult.modelId = modelId;
        long uploadPtr = uploadResult.model.address;

        //TODO: implement;
        // TODO: if it has a constant colour instead... idk why (apparently for things like spruce leaves)?? but premultiply the texture data by the constant colour

        //If it contains fluid but isnt a fluid
        if ((!isFluid) && (!blockState.getFluidState().isEmpty()) && clientFluidStateId != -1) {

            //Or it with the fluid state biome dependency
            isBiomeColourDependent |= ModelQueries.isBiomeColoured(this.getModelMetadataFromClientId(clientFluidStateId));
        }



        //TODO: special case stuff like vines and glow lichen, where it can be represented by a single double sided quad
        // since that would help alot with perf of lots of vines, can be done by having one of the faces just not exist and the other be in no occlusion mode

        var depths = computeModelDepth(textureData, checkMode, layer!=ChunkSectionLayer.SOLID?TextureUtils.DEPTH_MODE_MIN:TextureUtils.DEPTH_MODE_AVG);

        //TODO: THIS, note this can be tested for in 2 ways, re render the model with quad culling disabled and see if the result
        // is the same, (if yes then needs double sided quads)
        // another way to test it is if e.g. up and down havent got anything rendered but the sides do (e.g. all plants etc)
        boolean needsDoubleSidedQuads = (depths[0] < -0.1 && depths[1] < -0.1) || (depths[2] < -0.1 && depths[3] < -0.1) || (depths[4] < -0.1 && depths[5] < -0.1);


        boolean cullsSame = false;

        {
            //TODO: Could also move this into the RenderDataFactory and do it on the actual blockstates instead of a guestimation
            boolean allTrue = true;
            boolean allFalse = true;
            //Guestimation test for if the block culls itself
            for (var dir : Direction.values()) {
                if (blockState.skipRendering(blockState, dir)) {
                    allFalse = false;
                } else {
                    allTrue = false;
                }
            }

            if (allFalse == allTrue) {//If only some sides where self culled then abort
                cullsSame = false;
                //if (LOGGED_SELF_CULLING_WARNING.add(blockState))
                //    Logger.info("Warning! blockstate: " + blockState + " only culled against its self some of the time");
            }

            if (allTrue) {
                cullsSame = true;
            }
        }


        //Each face gets 1 byte, with the top 2 bytes being for whatever
        long metadata = 0;
        metadata |= isBiomeColourDependent?1:0;
        metadata |= layer == ChunkSectionLayer.TRANSLUCENT?2:0;
        metadata |= needsDoubleSidedQuads?4:0;
        metadata |= ((!isFluid) && !blockState.getFluidState().isEmpty())?8:0;//Has a fluid state accosiacted with it and is not itself a fluid
        metadata |= isFluid?16:0;//Is a fluid

        metadata |= cullsSame?32:0;

        boolean fullyOpaque = true;

        //TODO: FIXME faces that have the same "alignment depth" e.g. (sizes[0]+sizes[1])~=1 can be merged into a double faced single quad

        //TODO: add a bunch of control config options for overriding/setting options of metadata for each face of each type
        int injectTintBitMask = 0;
        for (int face = 5; face != -1; face--) {//In reverse order to make indexing into the metadata long easier
            long faceUploadPtr = uploadPtr + 4L * face;//Each face gets 4 bytes worth of data
            metadata <<= 8;
            float offset = depths[face];
            if (offset < -0.1) {//Face is empty, so ignore
                metadata |= 0xFF;//Mark the face as non-existent
                //Set to -1 as safepoint
                MemoryUtil.memPutInt(faceUploadPtr, -1);

                fullyOpaque = false;
                continue;
            }
            var faceSize = TextureUtils.computeBounds(textureData[face], checkMode);
            int writeCount = TextureUtils.getWrittenPixelCount(textureData[face], checkMode);

            boolean faceCoversFullBlock = faceSize[0] == 0 && faceSize[2] == 0 &&
                    faceSize[1] == (MODEL_TEXTURE_SIZE-1) && faceSize[3] == (MODEL_TEXTURE_SIZE-1);

            //TODO: use faceSize and the depths to compute if mesh can be correctly rendered

            metadata |= faceCoversFullBlock?2:0;

            //TODO: add alot of config options for the following
            boolean occludesFace = true;
            occludesFace &= layer != ChunkSectionLayer.TRANSLUCENT;//If its translucent, it doesnt occlude

            //TODO: make this an option, basicly if the face is really close, it occludes otherwise it doesnt
            occludesFace &= offset < 0.1;//If the face is rendered far away from the other face, then it doesnt occlude

            if (occludesFace) {
                occludesFace &= ((float)writeCount)/(MODEL_TEXTURE_SIZE * MODEL_TEXTURE_SIZE) > 0.9;// only occlude if the face covers more than 90% of the face
            }
            metadata |= occludesFace?1:0;
            fullyOpaque &= occludesFace;



            boolean canBeOccluded = true;
            //TODO: make this an option on how far/close
            canBeOccluded &= offset < 0.3;//If the face is rendered far away from the other face, then it cant be occluded

            metadata |= canBeOccluded?4:0;

            //Face uses its own lighting if its not flat against the adjacent block & isnt traslucent
            metadata |= (offset > 0.01 || layer == ChunkSectionLayer.TRANSLUCENT)?0b1000:0;



            if (MODEL_TEXTURE_SIZE-1 != 15) {
                //Scale face size from 0->this.modelTextureSize-1 to 0->15
                for (int i = 0; i < 4; i++) {
                    faceSize[i] = Math.round((((float) faceSize[i]) / (MODEL_TEXTURE_SIZE - 1)) * 15);
                }
            }

            int faceModelData = 0;
            faceModelData |= faceSize[0] | (faceSize[1]<<4) | (faceSize[2]<<8) | (faceSize[3]<<12);
            //Change the scale from 0->1 (ends inclusive)
            // this is cursed also warning stuff at 63 (i.e half a pixel from the end will be clamped to the end)
            int enc = Math.round(offset*64);
            faceModelData |= Math.min(enc,62)<<16;
            //Still have 11 bits free

            //Stuff like fences are solid, however they have extra side piece that mean it needs to have discard on
            int area = (faceSize[1]-faceSize[0]+1) * (faceSize[3]-faceSize[2]+1);
            boolean needsAlphaDiscard = ((float)writeCount)/area<0.9;//If the amount of area covered by written pixels is less than a threashold, disable discard as its not needed

            needsAlphaDiscard |= layer != ChunkSectionLayer.SOLID;
            needsAlphaDiscard &= layer != ChunkSectionLayer.TRANSLUCENT;//Translucent doesnt have alpha discard
            faceModelData |= needsAlphaDiscard?1<<22:0;

            faceModelData |= ((!faceCoversFullBlock)&&layer != ChunkSectionLayer.TRANSLUCENT)?1<<23:0;//Alpha discard override, translucency doesnt have alpha discard

            //Bits 24,25 are tint metadata
            if (tintSources!=null) {//We have a tint
                int tintState = TextureUtils.computeFaceTint(textureData[face], checkMode);
                if (tintState == 2) {//Partial tint
                    faceModelData |= 1<<24;
                    injectTintBitMask |= 1<<face;
                } else if (tintState == 3) {//Full tint
                    faceModelData |= 2<<24;
                }
            }

            MemoryUtil.memPutInt(faceUploadPtr, faceModelData);
        }

        metadata |= fullyOpaque?(1L<<(48+6)):0;

        boolean canBeCorrectlyRendered = true;//This represents if a model can be correctly (perfectly) represented
        // i.e. no gaps

        //block emission
        metadata |= ((long)getBlockLightEmission(blockState))<<(48+7);

        this.metadataCache[modelId] = metadata;

        uploadPtr += 4*6;
        //Have 40 bytes free for remaining model data
        // todo: put in like the render layer type ig? along with colour resolver info
        int modelFlags = 0;
        modelFlags |= tintSources != null?1:0;
        modelFlags |= isBiomeColourDependent?2:0;//Basicly whether to use the next int as a colour or as a base index/id into a colour buffer for biome dependent colours
        modelFlags |= layer == ChunkSectionLayer.TRANSLUCENT?4:0;//Is translucent


        //TODO: THIS
        modelFlags |= isShaded?8:0;//model has AO and shade

        //modelFlags |= blockRenderLayer == RenderLayer.getSolid()?0:1;// should discard alpha
        MemoryUtil.memPutInt(uploadPtr, modelFlags); uploadPtr += 4;


        //Temporary override to always be non biome specific
        if (tintSources == null) {
            MemoryUtil.memPutInt(uploadPtr, -1);//Set the default to nothing so that its faster on the gpu
        } else if (!isBiomeColourDependent) {
            MemoryUtil.memPutInt(uploadPtr, entry.tintingColour);
        } else {
            //Populate the list of biomes for the model state
            int biomeIndex = this.modelsRequiringBiomeColours.size() * this.biomes.size();
            MemoryUtil.memPutInt(uploadPtr, biomeIndex);
            this.modelsRequiringBiomeColours.add(new ModelBlockStatePair(modelId, blockState));
            if (!this.biomes.isEmpty()) {
                uploadResult.biomeUploadIndex = biomeIndex;
                long clrUploadPtr = (uploadResult.biomeUpload = new MemoryBuffer(4L * this.biomes.size())).address;
                for (var biome : this.biomes) {
                    MemoryUtil.memPutInt(clrUploadPtr, captureColourConstant(tintSources, blockState, biome) | 0xFF000000); clrUploadPtr += 4;
                }
            }
        }
        uploadPtr += 4;

        //have 32 bytes of free space after here

        //install the custom mapping id if it exists
        if (this.customBlockStateIdMapping != null && this.customBlockStateIdMapping.containsKey(blockState)) {
            MemoryUtil.memPutInt(uploadPtr, this.customBlockStateIdMapping.getInt(blockState));
        } else {
            MemoryUtil.memPutInt(uploadPtr, 0);
        } uploadPtr += 4;



        //Note: if the layer isSolid then need to fill all the points in the texture where alpha == 0 with the average colour
        // of the surrounding blocks but only within the computed face size bounds

        //TODO callback to inject extra data into the model data

        if (uploadResult.hasMips)
            MipGen.putTextures(darkenedTinting, textureData, injectTintBitMask, uploadResult.texture);
        else
            MipGen.putTexturesNoMip(textureData, uploadResult.texture);


        //glGenerateTextureMipmap(this.textures.id);

        //Set the mapping at the very end
        if (isVariant) {
            this.putVariant(blockId, ctmSig, modelId);
        } else {
            this.idMappings[blockId] = modelId;

            this.blockStatesInFlightLock.lock();
            if (!this.blockStatesInFlight.remove(blockId)) {
                this.blockStatesInFlightLock.unlock();
                throw new IllegalStateException("processing a texture bake result but the block state was not in flight!!");
            }
            this.blockStatesInFlightLock.unlock();
        }

        return uploadResult;
    }

    //Called when no more model ids can be allocated, maps the block/variant onto a safe fallback so that
    // in flight bookkeeping always terminates
    private ModelBakeResultUpload degradeModelSpaceExhausted(int blockId, long[] ctmSig, boolean isVariant, BlockState blockState) {
        Logger.error("Voxy model id space exhausted (65536 models), degrading block state: " + blockState);
        if (isVariant) {
            this.blockStatesInFlightLock.lock();
            try {
                int existing = this.variantGetIncludingPending(blockId, ctmSig);
                int base = this.idMappings[blockId];
                if (existing == VariantTable.ABSENT && base == -1) {
                    //Probe path racing the default bake, leave it absent so the variant gets re-requested
                    // once the default model exists and then degrades to the default model id
                    return null;
                }
                this.addPendingVariant(blockId, ctmSig, Math.max(0, base));
            } finally {
                this.blockStatesInFlightLock.unlock();
            }
            return null;
        }
        this.idMappings[blockId] = 0;//0 is the air/empty model
        this.blockStatesInFlightLock.lock();
        if (!this.blockStatesInFlight.remove(blockId)) {
            this.blockStatesInFlightLock.unlock();
            throw new IllegalStateException("processing a texture bake result but the block state was not in flight!!");
        }
        this.blockStatesInFlightLock.unlock();
        return null;
    }

    private static int getBlockLightEmission(BlockState state) {
        boolean isEmissive = state.emissiveRendering();
        if (isEmissive) {
            return 15;//full bright
        }
        return Math.clamp(state.getLightEmission(),0,15);
    }

    private static final class BiomeUploadResult implements ResultUploader {
        private final MemoryBuffer biomeColourBuffer;
        private final MemoryBuffer modelBiomeIndexPairs;
        private BiomeUploadResult(int biomes, int models) {
            this.biomeColourBuffer = new MemoryBuffer(biomes*models*4);
            this.modelBiomeIndexPairs = new MemoryBuffer(models*8);
        }

        public void upload(ModelStore store) {
            this.upload(store.modelBuffer, store.modelColourBuffer);
        }

        public void upload(GlBuffer modelBuffer, GlBuffer modelColourBuffer) {
            this.biomeColourBuffer.cpyTo(UploadStream.INSTANCE.upload(modelColourBuffer, 0, this.biomeColourBuffer.size));

            //TODO: optimize this to like a compute scatter update or something
            long ptr = this.modelBiomeIndexPairs.address;
            for (long offset = 0; offset < this.modelBiomeIndexPairs.size; offset += 8) {
                long v = MemoryUtil.memGetLong(ptr);ptr += 8;
                MemoryUtil.memPutInt(UploadStream.INSTANCE.upload(modelBuffer, (MODEL_SIZE*(v&((1L<<32)-1)))+ 4*6 + 4, 4), (int) (v>>>32));
            }

            this.biomeColourBuffer.free();
            this.modelBiomeIndexPairs.free();
        }

        public void free() {
            if (!this.biomeColourBuffer.isFreed()) {
                this.biomeColourBuffer.free();
                this.modelBiomeIndexPairs.free();
            }
        }
    }

    private BiomeUploadResult addBiome0(int id, Biome biome) {
        if (biome == null) {
            throw new IllegalStateException("Null biome");
        }
        for (int i = this.biomes.size(); i <= id; i++) {
            this.biomes.add(null);
        }
        var oldBiome = this.biomes.set(id, biome);

        if (oldBiome != null && oldBiome != biome) {
            throw new IllegalStateException("Biome was put in an id that was not null");
        }
        if (oldBiome == biome) {
            Logger.error("Biome added was a duplicate: " + id);
            return null;
        }

        if (this.modelsRequiringBiomeColours.isEmpty()) return null;

        var result = new BiomeUploadResult(this.biomes.size(), this.modelsRequiringBiomeColours.size());

        int i = 0;
        long modelUpPtr = result.modelBiomeIndexPairs.address;
        for (var entry : this.modelsRequiringBiomeColours) {
            var colourProvider = getTintSources(entry.state);
            if (colourProvider == null) {
                throw new IllegalStateException();
            }
            //Populate the list of biomes for the model state
            int biomeIndex = (i++) * this.biomes.size();
            MemoryUtil.memPutLong(modelUpPtr, Integer.toUnsignedLong(entry.model)|(Integer.toUnsignedLong(biomeIndex)<<32));modelUpPtr+=8;
            long clrUploadPtr = result.biomeColourBuffer.address + biomeIndex * 4L;
            for (var biomeE : this.biomes) {
                if (biomeE == null) {
                    continue;//If null, ignore
                }
                MemoryUtil.memPutInt(clrUploadPtr, captureColourConstant(colourProvider, entry.state, biomeE)|0xFF000000); clrUploadPtr += 4;
            }
        }

        return result;
    }

    private static List<BlockTintSource> getTintSources(BlockState block) {
        if (block.getBlock() instanceof LiquidBlock) {//If is pure fluid
            var tintSource = Minecraft.getInstance().getModelManager().getFluidStateModelSet().get(block.getFluidState()).tintSource();
            if (tintSource == null) return null;
            return List.of(tintSource);
        } else {
            var tints = Minecraft.getInstance().getBlockColors().getTintSources(block);
            if (tints.isEmpty()) return null;
            //TODO: check if all the elements inside the tint are null, if so return null
            return tints;
        }
    }

    //TODO: add a method to detect biome dependent colours (can do by detecting if getColor is ever called)
    // if it is, need to add it to a list and mark it as biome colour dependent or something then the shader
    // will either use the uint as an index or a direct colour multiplier
    private static int captureColourConstant(List<BlockTintSource> tintSources, BlockState state, Biome biome) {
        var getter = new BlockAndTintGetter() {

            @Override
            public int getBrightness(LightLayer type, BlockPos pos) {
                return 0;
            }

            @Override
            public LevelLightEngine getLightEngine() {
                return LevelLightEngine.EMPTY;
            }

            @Override
            public CardinalLighting cardinalLighting() {
                return CardinalLighting.DEFAULT;
            }

            @Override
            public int getBlockTint(BlockPos pos, ColorResolver colorResolver) {
                return colorResolver.getColor(biome, 0, 0);
            }

            @Nullable
            @Override
            public BlockEntity getBlockEntity(BlockPos pos) {
                return null;
            }

            @Override
            public BlockState getBlockState(BlockPos pos) {
                return state;
            }

            @Override
            public FluidState getFluidState(BlockPos pos) {
                return state.getFluidState();
            }

            @Override
            public int getHeight() {
                return 0;
            }

            @Override
            public int getMinY() {
                return 0;
            }
        };
        for (var source : tintSources) {
            if (source != null) {
                //Multiple layer bs to do with flower beds
                int c = source.colorInWorld(state, getter, BlockPos.ZERO);
                if (c!=-1) return c;
            }
        }
        return -1;
    }

    private static boolean isBiomeDependentColour(List<BlockTintSource> tintSources, BlockState state) {
        boolean[] biomeDependent = new boolean[1];
        var getter = new BlockAndTintGetter() {

            @Override
            public int getBrightness(LightLayer type, BlockPos pos) {
                return 0;
            }

            @Override
            public LevelLightEngine getLightEngine() {
                return LevelLightEngine.EMPTY;
            }

            @Override
            public CardinalLighting cardinalLighting() {
                return CardinalLighting.DEFAULT;
            }

            @Override
            public int getBlockTint(BlockPos pos, ColorResolver colorResolver) {
                biomeDependent[0] = true;
                return 0;
            }

            @Nullable
            @Override
            public BlockEntity getBlockEntity(BlockPos pos) {
                return null;
            }

            @Override
            public BlockState getBlockState(BlockPos pos) {
                return state;
            }

            @Override
            public FluidState getFluidState(BlockPos pos) {
                return state.getFluidState();
            }

            @Override
            public int getHeight() {
                return 0;
            }

            @Override
            public int getMinY() {
                return 0;
            }
        };
        for (var source : tintSources) {
            if (source != null) {
                source.colorInWorld(state, getter, BlockPos.ZERO);
            }
        }
        return biomeDependent[0];
    }

    private static float[] computeModelDepth(ColourDepthTextureData[] textures, int checkMode) {
        return computeModelDepth(textures, checkMode, TextureUtils.DEPTH_MODE_AVG);
    }

    private static float[] computeModelDepth(ColourDepthTextureData[] textures, int checkMode, int computeMode) {
        float[] res = new float[6];
        for (var dir : Direction.values()) {
            var data = textures[dir.get3DDataValue()];
            float fd = TextureUtils.computeDepth(data, computeMode, checkMode);//Compute the min float depth, smaller means closer to the camera, range 0-1
            //int depth = Math.round(fd * MODEL_TEXTURE_SIZE);
            //If fd is -1, it means that there was nothing rendered on that face and it should be discarded
            if (fd < -0.1) {
                res[dir.ordinal()] = -1;
            } else {
                res[dir.ordinal()] = fd;//((float) depth)/MODEL_TEXTURE_SIZE;
            }
        }
        return res;
    }

    public int[] _unsafeRawAccess() {
        return this.idMappings;
    }

    public int getModelId(int blockId) {
        int map = this.idMappings[blockId];
        if (map == -1) {
            throw new IdNotYetComputedException(blockId, true);
        }
        return map;
    }

    public boolean hasModelForBlockId(int blockId) {
        return this.idMappings[blockId] != -1;
    }

    public boolean isCtmEnabled() {
        return this.ctmEnabled;
    }

    //Whether the block's model reacted to its face adjacent neighbors when probed, only meaningful
    // after the block's default model has been baked
    public boolean isCtmSensitive(int blockId) {
        return this.ctmEnabled && this.ctmFlags[blockId] == CTM_STATE_SENSITIVE;
    }

    //Returns the model id for the CTM variant of the block keyed by the signature, throws
    // IdNotYetComputedException (carrying the signature) when it has not been baked yet
    public int getVariantModelId(int blockId, long[] ctmSig) {
        int modelId = this.variantTable.get(blockId, ctmSig);
        if (modelId < 0) {//Absent or in flight
            throw new IdNotYetComputedException(blockId, true, ctmSig.clone());
        }
        return modelId;
    }

    //Returns the model id of the fully connected variant of a block (every neighbor being the block
    //itself). At LOD levels above 0 a cell aggregates many blocks so per cell edge signatures are
    //meaningless; using the fully connected variant there matches the seamless distant appearance
    //instead of producing a grid of edge/border variants
    public int getConnectedVariantModelId(int blockId) {
        long[] sig = this.getConnectedCtmSignature(blockId);
        int modelId = this.variantTable.get(blockId, sig);
        if (modelId < 0) {//Absent or in flight
            throw new IdNotYetComputedException(blockId, true, sig.clone());
        }
        return modelId;
    }

    //The all self neighbor signature for a block, allocated on first use (variants are only resolved
    //for CTM sensitive blocks, so this stays bounded by the number of sensitive blocks)
    private final java.util.concurrent.ConcurrentHashMap<Integer, long[]> connectedSigs = new java.util.concurrent.ConcurrentHashMap<>();
    public long[] getConnectedCtmSignature(int blockId) {
        long[] sig = this.connectedSigs.get(blockId);
        if (sig == null) {
            sig = new long[CTM_SIGNATURE_LENGTH];
            Arrays.fill(sig, blockId);
            this.connectedSigs.put(blockId, sig);
        }
        return sig;
    }

    //Publishes a resolved variant model id. The put is only recorded here and applied to the (copy on
    //write) variant table in a batch by flushVariantPuts, as applying a put rebuilds the whole table
    private void putVariant(int blockId, long[] ctmSig, int modelId) {
        this.blockStatesInFlightLock.lock();
        try {
            this.addPendingVariant(blockId, ctmSig, modelId);
        } finally {
            this.blockStatesInFlightLock.unlock();
        }
    }

    //Records a pending variant put. Must be called while holding blockStatesInFlightLock. Overwriting an
    //existing pending entry is O(1) as the map is keyed by (blockId, signature)
    private void addPendingVariant(int blockId, long[] ctmSig, int value) {
        this.pendingVariantPuts.put(new VariantKey(blockId, ctmSig.clone()), value);
    }

    //Applies all pending variant puts to the variant table with a single copy on write rebuild. Entries
    //that already hold their target value are skipped, so a batch that only re-resolves known variants
    //does not rebuild the table at all. Returns true if the table was rebuilt
    private boolean flushVariantPuts() {
        this.blockStatesInFlightLock.lock();
        try {
            if (this.pendingVariantPuts.isEmpty()) {
                return false;
            }
            VariantTable table = this.variantTable;
            boolean changed = false;
            for (var entry : this.pendingVariantPuts.entrySet()) {
                VariantKey key = entry.getKey();
                if (table.get(key.blockId, key.sig) != entry.getValue()) {
                    changed = true;
                    break;
                }
            }
            if (changed) {
                //Grow once for the whole batch rather than per entry
                int capacity = table.mask+1;
                long needed = (long) table.occupied + this.pendingVariantPuts.size();
                int newCapacity = capacity;
                while ((long) newCapacity < needed*2 && newCapacity < (1<<29)) {
                    newCapacity <<= 1;
                }
                VariantTable out = table.copy(newCapacity);
                for (var entry : this.pendingVariantPuts.entrySet()) {
                    VariantKey key = entry.getKey();
                    out.insert(key.blockId, key.sig, 0, entry.getValue());
                }
                this.variantTable = out;
            }
            this.pendingVariantPuts.clear();
            return changed;
        } finally {
            this.blockStatesInFlightLock.unlock();
        }
    }

    //Variant table lookup that also observes puts that are still pending, used by the factory thread
    //(and addEntry) so that bookkeeping sees in-flight variants before the batch is applied
    private int variantGetIncludingPending(int blockId, long[] ctmSig) {
        int existing = this.variantTable.get(blockId, ctmSig);
        if (existing != VariantTable.ABSENT) {
            return existing;
        }
        Integer pending = this.pendingVariantPuts.get(new VariantKey(blockId, ctmSig));
        return pending != null ? pending : VariantTable.ABSENT;
    }

    public int getFluidClientStateId(int clientBlockStateId) {
        int map = this.fluidStateLUT[clientBlockStateId];
        if (map == -1) {
            throw new IdNotYetComputedException(clientBlockStateId, false);
        }
        return map;
    }

    public final long getModelMetadataFromClientId(int clientId) {
        return this.metadataCache[clientId];
    }


    public void free() {
        this.bakery2.free();
        MemoryUtil.nmemFree(this.bakeScratchBuffer);
        if (this.ctmEnabled) {
            MemoryUtil.nmemFree(this.probeScratchBuffer);
        }
        while (!this.uploadResults.isEmpty()) {
            this.uploadResults.poll().free();
        }
    }

    public int getBakedCount() {
        return this.modelTexture2id.size();
    }

    public int getInflightCount() {
        //TODO replace all of this with an atomic?
        int size = this.blockStatesInFlight.size();
        size += this.uploadResults.size();
        size += this.biomeQueue.size();
        size += this.bakeQueue.size();
        return size;
    }


    private static int computeSizeWithMips(int size) {
        int total = 0;
        for (;size!=0;size>>=1) total += size*size;
        return total;
    }

    //Copy-on-write open addressed hash table mapping (blockId, 26 neighbor block ids) to a
    // model id. Written exclusively by the factory thread while holding blockStatesInFlightLock, the mesh
    // threads read it lock free via the volatile reference so they always observe a consistent snapshot.
    private static final class VariantTable {
        static final int ABSENT = -1;
        static final int IN_FLIGHT = -2;
        private static final int STRIDE = CTM_SIGNATURE_LENGTH + 1;//blockId + neighbor ids

        private final long[] keys;
        private final int[] values;
        private final int mask;//capacity - 1, capacity is a power of 2
        private int occupied;

        VariantTable(int capacity) {
            this.keys = new long[capacity*STRIDE];
            this.values = new int[capacity];
            this.mask = capacity-1;
            Arrays.fill(this.keys, ABSENT);//block ids are always >= 0 so -1 marks an empty slot
            Arrays.fill(this.values, ABSENT);
        }

        private static int slotFor(int blockId, long[] sig, int sigBase, int mask) {
            long h = 0x9E3779B97F4A7C15L * (blockId + 0x9E37L);
            for (int i = 0; i < CTM_SIGNATURE_LENGTH; i++) {
                long s = sig[sigBase+i] + 0x9E37L;
                h = (h ^ s) * 0xC2B2AE3D27D4EB4FL;
                h ^= (h >>> 31);
            }
            h ^= (h >>> 29);
            return ((int) h) & mask;
        }

        private static boolean sigMatches(long[] keys, int base, long[] sig, int sigBase) {
            boolean match = true;
            for (int i = 0; i < CTM_SIGNATURE_LENGTH; i++) {
                match &= keys[base+1+i] == sig[sigBase+i];
            }
            return match;
        }

        static boolean sigMatches(long[] a, long[] b) {
            boolean match = true;
            for (int i = 0; i < CTM_SIGNATURE_LENGTH; i++) {
                match &= a[i] == b[i];
            }
            return match;
        }

        int get(int blockId, long[] sig) {
            int slot = slotFor(blockId, sig, 0, this.mask);
            while (true) {
                int base = slot*STRIDE;
                long key = this.keys[base];
                if (key == ABSENT) {
                    return ABSENT;
                }
                if (key == blockId && sigMatches(this.keys, base, sig, 0)) {
                    return this.values[slot];
                }
                slot = (slot+1) & this.mask;
            }
        }

        //Copies the signature (starting at srcBase in `src`) into the table
        void insert(int blockId, long[] src, int srcBase, int value) {
            int slot = slotFor(blockId, src, srcBase, this.mask);
            while (true) {
                int base = slot*STRIDE;
                long key = this.keys[base];
                if (key == ABSENT) {
                    this.keys[base] = blockId;
                    System.arraycopy(src, srcBase, this.keys, base+1, CTM_SIGNATURE_LENGTH);
                    this.values[slot] = value;
                    this.occupied++;
                    return;
                }
                if (key == blockId && sigMatches(this.keys, base, src, srcBase)) {
                    this.values[slot] = value;
                    return;
                }
                slot = (slot+1) & this.mask;
            }
        }

        //Returns a new independent copy of this table with room for `capacity` entries, used to apply a
        //batch of puts with a single rebuild (`this` is never mutated as readers may be using it)
        VariantTable copy(int capacity) {
            VariantTable out = new VariantTable(capacity);
            for (int slot = 0; slot <= this.mask; slot++) {
                int base = slot*STRIDE;
                long key = this.keys[base];
                if (key == ABSENT) continue;
                out.insert((int) key, this.keys, base+1, this.values[slot]);
            }
            return out;
        }
    }
}
