import SingleRequests
import DFlat.Flat.SingleSuite
import DFlat.Flat.SingleStates
import NineSafe

namespace DFlat.Flat
open Cartwheel Tree Single
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def items8_1195 : Items := [
  ]

theorem solved8_1195 : Checked items8_1195 :=
  Single.stop
end DFlat.Flat
