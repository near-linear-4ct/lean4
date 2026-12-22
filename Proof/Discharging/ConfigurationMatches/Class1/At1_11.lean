import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1056 : Stage tree1 (((pool1).drop 1056).take 48) ((end1.drop 296).take 22) := checkedCached 0x60606666555050666677707066500044444 (by decide +kernel)
theorem block1_1104 : Stage tree1 (((pool1).drop 1104).take 48) ((end1.drop 318).take 26) := checkedCached 0x575666666607670706707000600600060000000600060000 (by decide +kernel)
end DFlat.Flat
