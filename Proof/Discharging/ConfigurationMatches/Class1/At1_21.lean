import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_2016 : Stage tree1 (((pool1).drop 2016).take 48) ((end1.drop 651).take 15) := checkedCached 0x444000650220222022200222000340334323002222223402 (by decide +kernel)
theorem block1_2064 : Stage tree1 (((pool1).drop 2064).take 48) ((end1.drop 666).take 20) := checkedCached 0x777007088888800888055556606666006070000044400000 (by decide +kernel)
end DFlat.Flat
