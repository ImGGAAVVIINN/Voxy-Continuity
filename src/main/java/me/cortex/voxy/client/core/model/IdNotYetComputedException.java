package me.cortex.voxy.client.core.model;

public class IdNotYetComputedException extends RuntimeException {
    public final int id;
    public final boolean isIdBlockId;
    //When non null, this exception is for a CTM model variant of the block id `id`, the array is the
    // 26 neighbor block ids that key the variant
    public final long[] ctmContext;
    public int auxBitMsk;
    public long[] auxData;
    public IdNotYetComputedException(int id, boolean isIdBlockId) {
        this(id, isIdBlockId, null);
    }
    public IdNotYetComputedException(int id, boolean isIdBlockId, long[] ctmContext) {
        super(null, null, false, false);
        this.id = id;
        this.isIdBlockId = isIdBlockId;
        this.ctmContext = ctmContext;
    }
}
