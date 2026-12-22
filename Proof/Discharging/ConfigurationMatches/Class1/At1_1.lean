import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_96 : Stage tree1 (((pool1).drop 96).take 48) ((end1.drop 54).take 20) := checkedCached 0x666677777744444444444544444400000000000000000000 (by decide +kernel)
theorem block1_144 : Stage tree1 (((pool1).drop 144).take 48) ((end1.drop 74).take 24) := checkedCached 0x66600066006606066666600000000066066006666660000 (by decide +kernel)
end DFlat.Flat
