import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_384 : Stage tree1 (((pool1).drop 384).take 48) ((end1.drop 157).take 6) := checkedCached 0x555333333555333300030333333333333336666777066607 (by decide +kernel)
theorem block1_432 : Stage tree1 (((pool1).drop 432).take 48) ((end1.drop 163).take 2) := checkedCached 0x333333333555555500333333333333333333333333355555 (by decide +kernel)
end DFlat.Flat
