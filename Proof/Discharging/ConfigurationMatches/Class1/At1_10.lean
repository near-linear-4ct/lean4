import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_960 : Stage tree1 (((pool1).drop 960).take 48) ((end1.drop 267).take 16) := checkedCached 0x404544445000404044404444444000444444444400000044 (by decide +kernel)
theorem block1_1008 : Stage tree1 (((pool1).drop 1008).take 48) ((end1.drop 283).take 13) := checkedCached 0x555004660054066444054440406550604444505400455744 (by decide +kernel)
end DFlat.Flat
