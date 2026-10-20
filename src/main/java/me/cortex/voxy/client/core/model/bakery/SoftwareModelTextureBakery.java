package me.cortex.voxy.client.core.model.bakery;

import com.mojang.blaze3d.vertex.PoseStack;
import com.mojang.renderpearl.api.GpuFormat;
import com.mojang.renderpearl.backend.opengl.GlTexture;
import me.cortex.voxy.client.core.model.ModelFactory;
import me.cortex.voxy.common.Logger;
import me.cortex.voxy.common.util.UnsafeUtil;
import me.cortex.voxy.common.world.other.Mapper;
import net.fabricmc.fabric.api.client.renderer.v1.Renderer;
import net.fabricmc.fabric.api.client.renderer.v1.mesh.MutableMesh;
import net.fabricmc.fabric.api.client.renderer.v1.model.FabricBlockStateModel;
import net.fabricmc.fabric.api.client.renderer.v1.sprite.SpriteFinder;
import net.minecraft.client.Minecraft;
import net.minecraft.client.renderer.block.BlockAndTintGetter;
import net.minecraft.client.renderer.block.FluidRenderer;
import net.minecraft.client.model.geom.builders.UVPair;
import net.minecraft.client.renderer.block.dispatch.BlockStateModelPart;
import net.minecraft.client.renderer.chunk.ChunkSectionLayer;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.data.AtlasIds;
import net.minecraft.resources.Identifier;
import net.minecraft.tags.BlockTags;
import net.minecraft.world.level.CardinalLighting;
import net.minecraft.world.level.ColorResolver;
import net.minecraft.world.level.LightLayer;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.LiquidBlock;
import net.minecraft.world.level.block.RenderShape;
import net.minecraft.world.level.block.entity.BlockEntity;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.biome.Biome;
import net.minecraft.world.level.biome.Biomes;
import net.minecraft.world.level.levelgen.SingleThreadedRandomSource;
import net.minecraft.world.level.lighting.LevelLightEngine;
import net.minecraft.world.level.material.FluidState;
import net.minecraft.core.registries.Registries;
import org.jetbrains.annotations.Nullable;
import org.joml.Matrix4f;
import org.joml.Quaternionf;
import org.joml.Vector3f;
import org.lwjgl.system.MemoryUtil;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.function.Predicate;

import static org.lwjgl.opengl.ARBDirectStateAccess.glGetTextureImage;
import static org.lwjgl.opengl.GL11.*;
import static org.lwjgl.opengl.GL11C.GL_RGBA;
import static org.lwjgl.opengl.GL12.GL_PACK_IMAGE_HEIGHT;
import static org.lwjgl.opengl.GL15C.glBindBuffer;
import static org.lwjgl.opengl.GL21.GL_PIXEL_PACK_BUFFER;
import static org.lwjgl.opengl.GL30C.GL_FRAMEBUFFER;
import static org.lwjgl.opengl.GL30C.glBindFramebuffer;

public class SoftwareModelTextureBakery {
    //Note: the first bit of metadata is if alpha discard is enabled
    private static final Matrix4f[] VIEWS = new Matrix4f[6];

    private final ReuseVertexConsumer opaqueVC = new ReuseVertexConsumer();
    private final ReuseVertexConsumer translucentVC = new ReuseVertexConsumer(1/*has discard*/);
    private final SoftwareRasterizer rasterizer = new SoftwareRasterizer(ModelFactory.MODEL_TEXTURE_SIZE);

    private final FluidRenderer fr;

    private final Mapper mapper;

    //Connected textures (CTM) aware baking state, when active all block models are emitted via
    // FabricBlockStateModel.emitQuads with a fake level that provides the face adjacent neighbor states
    private final boolean ctmActive;
    private final MutableMesh ctmMesh;
    private final CtmLevel ctmLevel = new CtmLevel();
    private SpriteFinder spriteFinder;

    public SoftwareModelTextureBakery(Mapper mapper, boolean ctmRequested) {
        this.mapper = mapper;
        this.fr = new FluidRenderer(Minecraft.getInstance().getModelManager().getFluidStateModelSet());
        MutableMesh mesh = null;
        if (ctmRequested) {
            try {
                mesh = Renderer.get().mutableMesh();
            } catch (Throwable t) {
                Logger.error("Failed to obtain a fabric renderer mesh, LOD connected textures will be disabled", t);
            }
        }
        this.ctmActive = mesh != null;
        this.ctmMesh = mesh;
    }

    public boolean isCtmActive() {
        return this.ctmActive;
    }

    public void setupTexture() {
        var tex = Minecraft.getInstance().getTextureManager().getTexture(Identifier.fromNamespaceAndPath("minecraft", "textures/atlas/blocks.png")).textureView().texture();
        if (tex.getFormat() != GpuFormat.RGBA8_UNORM) {
            throw new IllegalStateException("Block atlas not rgba8: " + tex.getFormat());
        }

        int targetMipLevel = 0;// Math.min(tex.getMipLevels(), 4)-1;//todo: we want to target the mip layer that has the 16x16 sized textures

        int width = tex.getWidth(targetMipLevel);
        int height = tex.getHeight(targetMipLevel);

        //Just do it ourselves as doing it with b3d has some issues, (doing it ourselves is also just much much much shorter)
        var texture = new int[width * height];

        glFlush();
        glFinish();
        glBindFramebuffer(GL_FRAMEBUFFER, 0);
        glBindBuffer(GL_PIXEL_PACK_BUFFER, 0);
        glPixelStorei(GL_PACK_ROW_LENGTH, width);
        glPixelStorei(GL_PACK_IMAGE_HEIGHT, 0);
        glPixelStorei(GL_PACK_SKIP_ROWS, 0);
        glPixelStorei(GL_PACK_SKIP_PIXELS, 0);
        glPixelStorei(GL_PACK_ALIGNMENT, 4);
        glGetTextureImage(((GlTexture) tex).glId(), 0, GL_RGBA, GL_UNSIGNED_BYTE, texture);
        this.rasterizer.setSamplerTexture(texture, width, height);

        if (this.ctmActive) {
            //Sprite lookups for the fabric quad path (used for e.g. mipmap strategy detection), these go
            // stale on resource reload but so does the cpu side atlas copy above, so they stay consistent
            this.spriteFinder = Minecraft.getInstance().getAtlasManager().getAtlasOrThrow(AtlasIds.BLOCKS).spriteFinder();
            this.opaqueVC.setSpriteFinder(this.spriteFinder);
            this.translucentVC.setSpriteFinder(this.spriteFinder);
        }
    }

    private void bakeBlockModel(BlockState state, long[] ctmSig) {
        if (state.getRenderShape() == RenderShape.INVISIBLE) {
            return;//Dont bake if invisible
        }
        var model = Minecraft.getInstance()
                .getModelManager()
                .getBlockStateModelSet()
                .get(state);

        if (this.ctmActive) {
            //Emit via the fabric api path so that mods wrapping models (e.g. Continuity CTM) get a chance
            // to modify the geometry. The fake level provides the 6 face adjacent neighbor states of `ctmSig`
            // (all air when ctmSig is null) at BlockPos.ZERO, cullTest never culls so all geometry is emitted
            // exactly like the collectParts path below would produce for a context free bake.
            this.ctmLevel.init(state, ctmSig, this.mapper);
            this.ctmMesh.clear();
            var emitter = this.ctmMesh.emitter();
            ((FabricBlockStateModel) model).emitQuads(emitter, this.ctmLevel, BlockPos.ZERO, state,
                    new SingleThreadedRandomSource(42L), (Predicate<Direction>) d -> false);
            final boolean forceSolid = state.is(BlockTags.LEAVES);
            this.ctmMesh.forEach(quad ->
                    (quad.chunkLayer()==ChunkSectionLayer.TRANSLUCENT?this.translucentVC:this.opaqueVC)
                            .quad(quad, forceSolid));
            this.ctmMesh.clear();
            return;
        }

        List<BlockStateModelPart> out = new ArrayList<>();
        model.collectParts(new SingleThreadedRandomSource(42L), out);
        for (var part : out) {
            for (Direction direction : new Direction[]{Direction.DOWN, Direction.UP, Direction.NORTH, Direction.SOUTH, Direction.WEST, Direction.EAST, null}) {
                var quads = part.getQuads(direction);
                for (var quad : quads) {
                    (quad.materialInfo().layer()==ChunkSectionLayer.TRANSLUCENT?this.translucentVC:this.opaqueVC)
                            .quad(quad, state.is(BlockTags.LEAVES));
                }
            }
        }
    }


    private void bakeFluidState(BlockState state, int face) {
        this.fr.tesselate(new BlockAndTintGetter() {
            @Override
            public LevelLightEngine getLightEngine() {
                return LevelLightEngine.EMPTY;
            }

            @Override
            public int getBrightness(LightLayer type, BlockPos pos) {
                return 0;
            }

            @Override
            public CardinalLighting cardinalLighting() {
                return CardinalLighting.DEFAULT;
            }

            @Override
            public int getBlockTint(BlockPos pos, ColorResolver colorResolver) {
                //This is such a stupid and bad hack, we can inject tinting state here since this is called
                // before the quad is added
                //TODO: need to make a quad once tinting thing
                translucentVC.setDefaultMeta(translucentVC.getDefaultMeta()|4);//Tinting
                opaqueVC.setDefaultMeta(opaqueVC.getDefaultMeta()|4);//Tinting
                return -1;
            }

            @Nullable
            @Override
            public BlockEntity getBlockEntity(BlockPos pos) {
                return null;
            }

            @Override
            public BlockState getBlockState(BlockPos pos) {
                if (shouldReturnAirForFluid(pos, face)) {
                    return Blocks.AIR.defaultBlockState();
                }

                //Fixme:
                // This makes it so that the top face of water is always air, if this is commented out
                //  the up block will be a liquid state which makes the sides full
                // if this is uncommented, that issue is fixed but e.g. stacking water layers ontop of eachother
                //  doesnt fill the side of the block

                //if (pos.getY() == 1) {
                //    return Blocks.AIR.getDefaultState();
                //}
                return state;
            }

            @Override
            public FluidState getFluidState(BlockPos pos) {
                if (shouldReturnAirForFluid(pos, face)) {
                    return Blocks.AIR.defaultBlockState().getFluidState();
                }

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
        }, BlockPos.ZERO, (layer, fx, fy, fz, quad, tint, brightness, light)->{
            ReuseVertexConsumer vc;
            if (layer == ChunkSectionLayer.TRANSLUCENT) {
                vc = this.translucentVC;
            } else {
                vc = this.opaqueVC;
                if (layer == ChunkSectionLayer.CUTOUT) {
                    vc.setDefaultMeta(vc.getDefaultMeta()|1);//set discard
                } else {
                    vc.setDefaultMeta(vc.getDefaultMeta()&~1);//remove discard
                }
            }
            //Fluid quads have no material info, so emit the raw vertices (same as the old VertexConsumer path)
            for (int i = 0; i < 4; i++) {
                var pos = quad.position(i);
                long puv = quad.packedUV(i);
                vc.addVertex(fx + pos.x(), fy + pos.y(), fz + pos.z())
                  .setUv(UVPair.unpackU(puv), UVPair.unpackV(puv));
            }
        }, state, state.getFluidState());
        this.translucentVC.setDefaultMeta(0);//Reset default meta
        this.opaqueVC.setDefaultMeta(0);//Reset default meta
    }

    private static boolean shouldReturnAirForFluid(BlockPos pos, int face) {
        var fv = Direction.from3DDataValue(face).getUnitVec3i();
        int dot = fv.getX()*pos.getX() + fv.getY()*pos.getY() + fv.getZ()*pos.getZ();
        return dot >= 1;
    }

    public void free() {
        this.opaqueVC.free();
        this.translucentVC.free();
    }

    private static final long SINGLE_FACE_OUTPUT_SIZE = (ModelFactory.MODEL_TEXTURE_SIZE * ModelFactory.MODEL_TEXTURE_SIZE)*8;
    //The outputBuffer layout is different from the non software rasterized ModelTextureBakery
    // in this version the values are simply appended (0,0),(1,0),(2,0),(0,1),(1,1),(2,1)

    public int renderToOutput(BlockState state, long outputBuffer) {
        return renderToOutput(state, outputBuffer, false, null);
    }

    public int renderToOutput(BlockState state, long outputBuffer, boolean rasterAsUV) {
        return renderToOutput(state, outputBuffer, rasterAsUV, null);
    }

    //ctmSig: the 6 face adjacent neighbor block ids keyed variant of this block to render with, null for the
    // context free (all air neighbors) bake. Ignored for fluids.
    public int renderToOutput(BlockState state, long outputBuffer, boolean rasterAsUV, long[] ctmSig) {
        MemoryUtil.memSet(outputBuffer,0,16*16*8*6);


        boolean isBlock = true;
        if (state.getBlock() instanceof LiquidBlock) {
            isBlock = false;
        }

        //TODO: support block model entities
        //BakedBlockEntityModel bbem = null;
        if (state.hasBlockEntity()) {
            //bbem = BakedBlockEntityModel.bake(state);
        }

        boolean isAnyShaded = false;
        boolean isAnyDarkend = false;
        boolean anyTranslucent = false;
        boolean anyDiscard = false;
        if (isBlock) {
            this.opaqueVC.reset();
            this.translucentVC.reset();
            this.bakeBlockModel(state, ctmSig);
            isAnyShaded |= this.opaqueVC.anyShaded|this.translucentVC.anyShaded;
            isAnyDarkend |= this.opaqueVC.anyDarkendTex|this.translucentVC.anyDarkendTex;
            anyTranslucent |= !this.translucentVC.isEmpty();
            anyDiscard |= this.opaqueVC.anyDiscard;
            if (!(this.opaqueVC.isEmpty()&&this.translucentVC.isEmpty())) {//only render if there... is shit to render
                for (int i = 0; i < VIEWS.length; i++) {
                    this.rasterizer.setFaceCull(i==1||i==2||i==4);
                    this.rasterizer.clear();
                    this.rasterizer.setUVRaster(rasterAsUV);
                    this.rasterizer.setBlending(false);
                    this.rasterizer.raster(VIEWS[i], this.opaqueVC);
                    this.rasterizer.setBlending(!rasterAsUV);
                    this.rasterizer.raster(VIEWS[i], this.translucentVC);
                    UnsafeUtil.memcpy(this.rasterizer.getRawFramebuffer(), outputBuffer+(SINGLE_FACE_OUTPUT_SIZE*i));
                }
            }
        } else {//Is fluid, slow path :(

            if (!(state.getBlock() instanceof LiquidBlock)) throw new IllegalStateException();
            for (int i = 0; i < VIEWS.length; i++) {
                this.opaqueVC.reset();
                this.translucentVC.reset();
                this.bakeFluidState(state, i);
                if (this.opaqueVC.isEmpty()&&this.translucentVC.isEmpty()) continue;
                isAnyShaded |= this.opaqueVC.anyShaded|this.translucentVC.anyShaded;
                isAnyDarkend |= this.opaqueVC.anyDarkendTex|this.translucentVC.anyDarkendTex;
                anyTranslucent |= !this.translucentVC.isEmpty();
                anyDiscard |= this.opaqueVC.anyDiscard;

                this.rasterizer.setFaceCull(i==1||i==2||i==4);

                //The projection matrix
                this.rasterizer.clear();
                this.rasterizer.setUVRaster(rasterAsUV);
                this.rasterizer.setBlending(false);
                this.rasterizer.raster(VIEWS[i], this.opaqueVC);
                this.rasterizer.setBlending(!rasterAsUV);
                this.rasterizer.raster(VIEWS[i], this.translucentVC);
                UnsafeUtil.memcpy(this.rasterizer.getRawFramebuffer(), outputBuffer+(SINGLE_FACE_OUTPUT_SIZE*i));
            }
        }

        return (isAnyShaded?1:0)|(isAnyDarkend?2:0)|(anyTranslucent?4:0)|(anyDiscard?8:0);
    }

    //A fake block getter used for CTM aware model emission, the block at BlockPos.ZERO is the block being
    // baked and the 26 face adjacent, edge and corner neighbors resolve to the signature passed to init,
    // everything else is air. This makes model emission fully deterministic for a given signature, which is
    // what the variant keying relies on.
    private static final class CtmLevel implements BlockAndTintGetter {
        private static final BlockState AIR_STATE = Blocks.AIR.defaultBlockState();
        private static final Biome DEFAULT_BIOME = Minecraft.getInstance().level.registryAccess().lookupOrThrow(Registries.BIOME).getValue(Biomes.PLAINS);

        private BlockState self = AIR_STATE;
        private final BlockState[] neighbors = new BlockState[ModelFactory.CTM_SIGNATURE_LENGTH];

        public void init(BlockState self, long[] ctmSig, Mapper mapper) {
            this.self = self;
            if (ctmSig == null) {
                Arrays.fill(this.neighbors, AIR_STATE);
            } else {
                for (int i = 0; i < ctmSig.length; i++) {
                    long id = ctmSig[i];
                    if (id == 0) {
                        this.neighbors[i] = AIR_STATE;
                    } else {
                        this.neighbors[i] = mapper.getBlockStateFromBlockId((int) id);
                    }
                }
            }
        }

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
            //Constant, the actual tint colour is resolved later by voxy itself with the real biome
            return colorResolver.getColor(DEFAULT_BIOME, 0, 0);
        }

        @Nullable
        @Override
        public BlockEntity getBlockEntity(BlockPos pos) {
            return null;
        }

        @Override
        public BlockState getBlockState(BlockPos pos) {
            int dx = pos.getX(), dy = pos.getY(), dz = pos.getZ();
            if (dx == 0 && dy == 0 && dz == 0) return this.self;
            int slot = ModelFactory.ctmSignatureSlot(dx, dy, dz);
            if (slot == -1) return AIR_STATE;
            return this.neighbors[slot];
        }

        @Override
        public FluidState getFluidState(BlockPos pos) {
            return this.getBlockState(pos).getFluidState();
        }

        @Override
        public int getHeight() {
            return 320;
        }

        @Override
        public int getMinY() {
            return -64;
        }
    }




    static {
        //the face/direction is the face (e.g. down is the down face)
        addView(0, -90,0, 0, 0);//Direction.DOWN
        addView(1, 90,0, 0, 0b100);//Direction.UP

        addView(2, 0,180, 0, 0b001);//Direction.NORTH
        addView(3, 0,0, 0, 0);//Direction.SOUTH

        addView(4, 0,90, 270, 0b100);//Direction.WEST
        addView(5, 0,270, 270, 0);//Direction.EAST
    }

    private static void addView(int i, float pitch, float yaw, float rotation, int flip) {
        var stack = new PoseStack();
        stack.translate(0.5f,0.5f,0.5f);
        stack.rotate((makeQuatFromAxisExact(new Vector3f(0,0,1), rotation)));
        stack.rotate(makeQuatFromAxisExact(new Vector3f(1,0,0), pitch));
        stack.rotate(makeQuatFromAxisExact(new Vector3f(0,1,0), yaw));
        stack.mulPose(new Matrix4f().scale(1-2*(flip&1), 1-(flip&2), 1-((flip>>1)&2)));
        stack.translate(-0.5f,-0.5f,-0.5f);
        var mat = new Matrix4f(stack.last().pose());

        mat = new Matrix4f().set(
                        2,0,0,0,
                        0,2,0,0,
                        0,0,-2,0,
                        -1,-1,1,1)
                .mul(mat);
        VIEWS[i] = mat;
    }

    private static Quaternionf makeQuatFromAxisExact(Vector3f vec, float angle) {
        angle = (float) Math.toRadians(angle);
        float hangle = angle / 2.0f;
        float sinAngle = (float) Math.sin(hangle);
        float invVLength = (float) (1/Math.sqrt(vec.lengthSquared()));
        return new Quaternionf(vec.x * invVLength * sinAngle,
                vec.y * invVLength * sinAngle,
                vec.z * invVLength * sinAngle,
                Math.cos(hangle));
    }
}
