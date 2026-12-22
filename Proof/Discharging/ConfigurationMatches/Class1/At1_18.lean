import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1728 : Stage tree1 (((pool1).drop 1728).take 48) ((end1.drop 563).take 11) := checkedCached 0x444422444455005522247440444040020544777700442200 (by decide +kernel)
theorem block1_1776 : Stage tree1 (((pool1).drop 1776).take 48) ((end1.drop 574).take 15) := checkedCached 0x555544555504444404444024440070705540700000774070 (by decide +kernel)
end DFlat.Flat
