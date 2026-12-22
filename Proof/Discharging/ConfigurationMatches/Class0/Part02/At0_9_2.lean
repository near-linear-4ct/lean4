import Exposure9
import RimLabels28
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_9_192 : Stage tree0 (((expand statesGroup9).drop 192).take 48) ((out9.drop 3).take 8) := checkedIndexed [labelChart5588676, labelChart5588677, labelChart5588757, labelChart5656567, labelChart5656568] 0x777777777777777777770000777777777777000077443333 (by decide +kernel)
theorem block0_9_240 : Stage tree0 (((expand statesGroup9).drop 240).take 48) ((out9.drop 11).take 11) := checkedIndexed [labelChart5656568, labelChart5656576, labelChart5656577] 0x660776776707707777776666000066666666666600006677 (by decide +kernel)
end DFlat.Flat
