import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_768 : Stage tree1 (((pool1).drop 768).take 48) ((end1.drop 219).take 7) := checkedCached 0x660066770066666666667777777733333333333333333 (by decide +kernel)
theorem block1_816 : Stage tree1 (((pool1).drop 816).take 48) ((end1.drop 226).take 20) := checkedCached 0x677776000706067707777777000766677777700000000000 (by decide +kernel)
end DFlat.Flat
