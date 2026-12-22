import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok0 : All part0 rows0 := sound (by decide +kernel)
theorem ok32 : All part32 rows32 := sound (by decide +kernel)
theorem ok64 : All part64 rows64 := sound (by decide +kernel)
theorem ok96 : All part96 rows96 := sound (by decide +kernel)
theorem ok128 : All part128 rows128 := sound (by decide +kernel)
theorem ok160 : All part160 rows160 := sound (by decide +kernel)
theorem ok192 : All part192 rows192 := sound (by decide +kernel)
theorem ok224 : All part224 rows224 := sound (by decide +kernel)
theorem ok256 : All part256 rows256 := sound (by decide +kernel)
theorem ok288 : All part288 rows288 := sound (by decide +kernel)
theorem ok320 : All part320 rows320 := sound (by decide +kernel)
theorem ok352 : All part352 rows352 := sound (by decide +kernel)
theorem ok384 : All part384 rows384 := sound (by decide +kernel)
theorem ok416 : All part416 rows416 := sound (by decide +kernel)
theorem ok448 : All part448 rows448 := sound (by decide +kernel)
theorem ok480 : All part480 rows480 := sound (by decide +kernel)
end DFlat.CutVertex
