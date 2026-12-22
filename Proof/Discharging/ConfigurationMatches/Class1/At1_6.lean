import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_576 : Stage tree1 (((pool1).drop 576).take 48) ((end1.drop 181).take 2) := checkedCached 0x6666353555663333377335533333333333333333333333 (by decide +kernel)
theorem block1_624 : Stage tree1 (((pool1).drop 624).take 48) ((end1.drop 183).take 13) := checkedCached 0x666666666666005505370000000000333333333355553733 (by decide +kernel)
end DFlat.Flat
