import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok4608 : All part4608 rows4608 := sound (by decide +kernel)
theorem ok4640 : All part4640 rows4640 := sound (by decide +kernel)
theorem ok4672 : All part4672 rows4672 := sound (by decide +kernel)
theorem ok4704 : All part4704 rows4704 := sound (by decide +kernel)
theorem ok4736 : All part4736 rows4736 := sound (by decide +kernel)
theorem ok4768 : All part4768 rows4768 := sound (by decide +kernel)
theorem ok4800 : All part4800 rows4800 := sound (by decide +kernel)
theorem ok4832 : All part4832 rows4832 := sound (by decide +kernel)
theorem ok4864 : All part4864 rows4864 := sound (by decide +kernel)
theorem ok4896 : All part4896 rows4896 := sound (by decide +kernel)
theorem ok4928 : All part4928 rows4928 := sound (by decide +kernel)
theorem ok4960 : All part4960 rows4960 := sound (by decide +kernel)
theorem ok4992 : All part4992 rows4992 := sound (by decide +kernel)
theorem ok5024 : All part5024 rows5024 := sound (by decide +kernel)
theorem ok5056 : All part5056 rows5056 := sound (by decide +kernel)
theorem ok5088 : All part5088 rows5088 := sound (by decide +kernel)
end DFlat.CutVertex
