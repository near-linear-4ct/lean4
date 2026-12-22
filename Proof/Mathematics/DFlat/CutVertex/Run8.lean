import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok4096 : All part4096 rows4096 := sound (by decide +kernel)
theorem ok4128 : All part4128 rows4128 := sound (by decide +kernel)
theorem ok4160 : All part4160 rows4160 := sound (by decide +kernel)
theorem ok4192 : All part4192 rows4192 := sound (by decide +kernel)
theorem ok4224 : All part4224 rows4224 := sound (by decide +kernel)
theorem ok4256 : All part4256 rows4256 := sound (by decide +kernel)
theorem ok4288 : All part4288 rows4288 := sound (by decide +kernel)
theorem ok4320 : All part4320 rows4320 := sound (by decide +kernel)
theorem ok4352 : All part4352 rows4352 := sound (by decide +kernel)
theorem ok4384 : All part4384 rows4384 := sound (by decide +kernel)
theorem ok4416 : All part4416 rows4416 := sound (by decide +kernel)
theorem ok4448 : All part4448 rows4448 := sound (by decide +kernel)
theorem ok4480 : All part4480 rows4480 := sound (by decide +kernel)
theorem ok4512 : All part4512 rows4512 := sound (by decide +kernel)
theorem ok4544 : All part4544 rows4544 := sound (by decide +kernel)
theorem ok4576 : All part4576 rows4576 := sound (by decide +kernel)
end DFlat.CutVertex
