import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1344 : Stage tree1 (((pool1).drop 1344).take 48) ((end1.drop 440).take 13) := checkedCached 0x33000030335555503005533333355335335335533033 (by decide +kernel)
theorem block1_1392 : Stage tree1 (((pool1).drop 1392).take 48) ((end1.drop 453).take 16) := checkedCached 0x444433333303333333300600600666005503635033300000 (by decide +kernel)
end DFlat.Flat
