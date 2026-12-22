import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_288 : Stage tree1 (((pool1).drop 288).take 48) ((end1.drop 125).take 7) := checkedCached 0x444445444444444444005505545555444444444444440000 (by decide +kernel)
theorem block1_336 : Stage tree1 (((pool1).drop 336).take 48) ((end1.drop 132).take 25) := checkedCached 0x666000000777070006660606633006666000006600044 (by decide +kernel)
end DFlat.Flat
