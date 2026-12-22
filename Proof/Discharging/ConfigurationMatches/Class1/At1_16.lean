import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1536 : Stage tree1 (((pool1).drop 1536).take 48) ((end1.drop 512).take 14) := checkedCached 0x444440000337007300660330633333603633344404445003 (by decide +kernel)
theorem block1_1584 : Stage tree1 (((pool1).drop 1584).take 48) ((end1.drop 526).take 11) := checkedCached 0x4622620402642472040644762262620402020203344444 (by decide +kernel)
end DFlat.Flat
