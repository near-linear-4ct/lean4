import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_2208 : Stage tree1 (((pool1).drop 2208).take 48) ((end1.drop 706).take 9) := checkedCached 0x700088004488888088555555555008844444444474477044 (by decide +kernel)
theorem block1_2256 : Stage tree1 (((pool1).drop 2256).take 48) ((end1.drop 715).take 15) := checkedCached 0x330373073333333303363636333300000400007444400077 (by decide +kernel)
end DFlat.Flat
