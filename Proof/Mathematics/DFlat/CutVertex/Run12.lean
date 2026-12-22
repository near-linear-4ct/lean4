import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok6144 : All part6144 rows6144 := sound (by decide +kernel)
theorem ok6176 : All part6176 rows6176 := sound (by decide +kernel)
theorem ok6208 : All part6208 rows6208 := sound (by decide +kernel)
theorem ok6240 : All part6240 rows6240 := sound (by decide +kernel)
theorem ok6272 : All part6272 rows6272 := sound (by decide +kernel)
theorem ok6304 : All part6304 rows6304 := sound (by decide +kernel)
theorem ok6336 : All part6336 rows6336 := sound (by decide +kernel)
theorem ok6368 : All part6368 rows6368 := sound (by decide +kernel)
theorem ok6400 : All part6400 rows6400 := sound (by decide +kernel)
theorem ok6432 : All part6432 rows6432 := sound (by decide +kernel)
theorem ok6464 : All part6464 rows6464 := sound (by decide +kernel)
theorem ok6496 : All part6496 rows6496 := sound (by decide +kernel)
theorem ok6528 : All part6528 rows6528 := sound (by decide +kernel)
theorem ok6560 : All part6560 rows6560 := sound (by decide +kernel)
theorem ok6592 : All part6592 rows6592 := sound (by decide +kernel)
theorem ok6624 : All part6624 rows6624 := sound (by decide +kernel)
end DFlat.CutVertex
