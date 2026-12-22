import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_0 : Stage tree1 (((pool1).drop 0).take 48) ((end1.drop 0).take 18) := checkedCached 0x556655065556600655505555650066550000000000007777 (by decide +kernel)
theorem block1_48 : Stage tree1 (((pool1).drop 48).take 48) ((end1.drop 18).take 36) := checkedCached 0x44404000000000000000000000000000777075577 (by decide +kernel)
end DFlat.Flat
