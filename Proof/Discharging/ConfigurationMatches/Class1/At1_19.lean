import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1824 : Stage tree1 (((pool1).drop 1824).take 48) ((end1.drop 589).take 10) := checkedCached 0x440600442525044406070074447444474460065464466546 (by decide +kernel)
theorem block1_1872 : Stage tree1 (((pool1).drop 1872).take 48) ((end1.drop 599).take 10) := checkedCached 0x626260000464744440047220044466424600226666644444 (by decide +kernel)
end DFlat.Flat
