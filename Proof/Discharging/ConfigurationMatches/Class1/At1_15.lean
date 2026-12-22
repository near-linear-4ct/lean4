import PassOne
import StageCache
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block1_1440 : Stage tree1 (((pool1).drop 1440).take 48) ((end1.drop 469).take 24) := checkedCached 0x633404600300300030000000300030000046444444446604 (by decide +kernel)
theorem block1_1488 : Stage tree1 (((pool1).drop 1488).take 48) ((end1.drop 493).take 19) := checkedCached 0x344040000440033607076660636666660030030033300440 (by decide +kernel)
end DFlat.Flat
