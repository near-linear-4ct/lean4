import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok1024 : All part1024 rows1024 := sound (by decide +kernel)
theorem ok1056 : All part1056 rows1056 := sound (by decide +kernel)
theorem ok1088 : All part1088 rows1088 := sound (by decide +kernel)
theorem ok1120 : All part1120 rows1120 := sound (by decide +kernel)
theorem ok1152 : All part1152 rows1152 := sound (by decide +kernel)
theorem ok1184 : All part1184 rows1184 := sound (by decide +kernel)
theorem ok1216 : All part1216 rows1216 := sound (by decide +kernel)
theorem ok1248 : All part1248 rows1248 := sound (by decide +kernel)
theorem ok1280 : All part1280 rows1280 := sound (by decide +kernel)
theorem ok1312 : All part1312 rows1312 := sound (by decide +kernel)
theorem ok1344 : All part1344 rows1344 := sound (by decide +kernel)
theorem ok1376 : All part1376 rows1376 := sound (by decide +kernel)
theorem ok1408 : All part1408 rows1408 := sound (by decide +kernel)
theorem ok1440 : All part1440 rows1440 := sound (by decide +kernel)
theorem ok1472 : All part1472 rows1472 := sound (by decide +kernel)
theorem ok1504 : All part1504 rows1504 := sound (by decide +kernel)
end DFlat.CutVertex
