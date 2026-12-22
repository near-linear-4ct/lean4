import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok3072 : All part3072 rows3072 := sound (by decide +kernel)
theorem ok3104 : All part3104 rows3104 := sound (by decide +kernel)
theorem ok3136 : All part3136 rows3136 := sound (by decide +kernel)
theorem ok3168 : All part3168 rows3168 := sound (by decide +kernel)
theorem ok3200 : All part3200 rows3200 := sound (by decide +kernel)
theorem ok3232 : All part3232 rows3232 := sound (by decide +kernel)
theorem ok3264 : All part3264 rows3264 := sound (by decide +kernel)
theorem ok3296 : All part3296 rows3296 := sound (by decide +kernel)
theorem ok3328 : All part3328 rows3328 := sound (by decide +kernel)
theorem ok3360 : All part3360 rows3360 := sound (by decide +kernel)
theorem ok3392 : All part3392 rows3392 := sound (by decide +kernel)
theorem ok3424 : All part3424 rows3424 := sound (by decide +kernel)
theorem ok3456 : All part3456 rows3456 := sound (by decide +kernel)
theorem ok3488 : All part3488 rows3488 := sound (by decide +kernel)
theorem ok3520 : All part3520 rows3520 := sound (by decide +kernel)
theorem ok3552 : All part3552 rows3552 := sound (by decide +kernel)
end DFlat.CutVertex
