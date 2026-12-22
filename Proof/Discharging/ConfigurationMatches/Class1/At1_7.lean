import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_672 : Stage tree1 (((pool1).drop 672).take 48) ((end1.drop 196).take 19) := checkedCached 0x30344000440044040444433000000044044003344443666 (by decide +kernel)
theorem block1_720 : Stage tree1 (((pool1).drop 720).take 48) ((end1.drop 215).take 4) := checkedCached 0x333333333444444333330044444445344343336344003344 (by decide +kernel)
end DFlat.Flat
