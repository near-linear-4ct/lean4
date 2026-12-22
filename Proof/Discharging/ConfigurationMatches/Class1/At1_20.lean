import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1920 : Stage tree1 (((pool1).drop 1920).take 48) ((end1.drop 609).take 24) := checkedCached 0x262020225440000000005000002224444700070702027006 (by decide +kernel)
theorem block1_1968 : Stage tree1 (((pool1).drop 1968).take 48) ((end1.drop 633).take 18) := checkedCached 0x424243333333022302032020202020002020202520020200 (by decide +kernel)
end DFlat.Flat
