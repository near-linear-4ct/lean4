import Exposure0
import RimLabels0
namespace DFlat.Flat
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
theorem block0_0_384 : Stage tree0 (((expand statesGroup0).drop 384).take 48) ((out0.drop 16).take 13) := checkedIndexed [labelChart5556776] 0x555555555550500060666556605050000556655005555555 (by decide +kernel)
theorem block0_0_432 : Stage tree0 (((expand statesGroup0).drop 432).take 48) ((out0.drop 29).take 13) := checkedIndexed [labelChart5556776, labelChart5556777] 0x555555565656555550600060666556605000055665550005 (by decide +kernel)
end DFlat.Flat
