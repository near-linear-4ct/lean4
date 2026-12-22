import FlatTree0
import DFlat.Flat.SingleStates
import DFlat.Flat.Batch

set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
namespace DFlat.Flat
noncomputable def out31 : List State := [
  ]
private theorem block0_31_0 : Stage tree0 ((expand statesGroup31).drop 0) (out31.drop 0) := checked 0x5244333334356567756677447744444 (by decide +kernel)

theorem test0_31 : Stage tree0 (expand statesGroup31) out31 := block0_31_0
end DFlat.Flat
