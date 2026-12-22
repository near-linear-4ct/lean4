import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_480 : Stage tree1 (((pool1).drop 480).take 48) ((end1.drop 165).take 14) := checkedCached 0x7700700777770030030707335553530307337733333333 (by decide +kernel)
theorem block1_528 : Stage tree1 (((pool1).drop 528).take 48) ((end1.drop 179).take 2) := checkedCached 0x333333355033775553333333353033333333555555355355 (by decide +kernel)
end DFlat.Flat
