import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_192 : Stage tree1 (((pool1).drop 192).take 48) ((end1.drop 98).take 7) := checkedCached 0x555555555555555555555555000707777777777700666606 (by decide +kernel)
theorem block1_240 : Stage tree1 (((pool1).drop 240).take 48) ((end1.drop 105).take 20) := checkedCached 0x444400444400000440005555555500000000005565555555 (by decide +kernel)
end DFlat.Flat
