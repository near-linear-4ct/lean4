import FinalLookup

namespace DFlat.Flat
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem kills0 :
    ((((pool3.zip eliminate3).drop 0).take 32).all (checkOne pool3)) = true := by
  rw [← sameMasks]
  decide +kernel
end DFlat.Flat
