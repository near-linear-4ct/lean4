import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_864 : Stage tree1 (((pool1).drop 864).take 48) ((end1.drop 246).take 13) := checkedCached 0x605650505555606606065656557557770077770000777707 (by decide +kernel)
theorem block1_912 : Stage tree1 (((pool1).drop 912).take 48) ((end1.drop 259).take 8) := checkedCached 0x444444444444400444455577776655560006705676066760 (by decide +kernel)
end DFlat.Flat
