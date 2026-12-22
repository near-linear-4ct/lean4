import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1632 : Stage tree1 (((pool1).drop 1632).take 48) ((end1.drop 537).take 11) := checkedCached 0x66642277666600662224444700747072770000044777724 (by decide +kernel)
theorem block1_1680 : Stage tree1 (((pool1).drop 1680).take 48) ((end1.drop 548).take 15) := checkedCached 0x544445255002244444666402646000040647040000044404 (by decide +kernel)
end DFlat.Flat
