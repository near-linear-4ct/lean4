import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1152 : Stage tree1 (((pool1).drop 1152).take 48) ((end1.drop 344).take 25) := checkedCached 0x447006770000000000040000000007700667767777550757 (by decide +kernel)
theorem block1_1200 : Stage tree1 (((pool1).drop 1200).take 48) ((end1.drop 369).take 33) := checkedCached 0x4000044000550000004000000500000000040455677060 (by decide +kernel)
end DFlat.Flat
