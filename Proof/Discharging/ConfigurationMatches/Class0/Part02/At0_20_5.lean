import Exposure20
import RimLabels12
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_20_480 : Stage tree0 (((expand statesGroup20).drop 480).take 48) ((out20.drop 3).take 1) := checkedIndexed [labelChart5767758, labelChart5767766] 0x22222422222222222222444222225222222222224522222 (by decide +kernel)
theorem block0_20_528 : Stage tree0 (((expand statesGroup20).drop 528).take 48) ((out20.drop 4).take 4) := checkedIndexed [labelChart5767766] 0x4522222222525222424222525202242424424255252502 (by decide +kernel)
end DFlat.Flat
