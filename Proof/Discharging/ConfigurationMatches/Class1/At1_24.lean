import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_2304 : Stage tree1 ((pool1).drop 2304) (end1.drop 730) := checkedCached 0x770033388807 (by decide +kernel)
end DFlat.Flat
