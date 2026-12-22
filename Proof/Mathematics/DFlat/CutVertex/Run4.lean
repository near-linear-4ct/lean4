import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok2048 : All part2048 rows2048 := sound (by decide +kernel)
theorem ok2080 : All part2080 rows2080 := sound (by decide +kernel)
theorem ok2112 : All part2112 rows2112 := sound (by decide +kernel)
theorem ok2144 : All part2144 rows2144 := sound (by decide +kernel)
theorem ok2176 : All part2176 rows2176 := sound (by decide +kernel)
theorem ok2208 : All part2208 rows2208 := sound (by decide +kernel)
theorem ok2240 : All part2240 rows2240 := sound (by decide +kernel)
theorem ok2272 : All part2272 rows2272 := sound (by decide +kernel)
theorem ok2304 : All part2304 rows2304 := sound (by decide +kernel)
theorem ok2336 : All part2336 rows2336 := sound (by decide +kernel)
theorem ok2368 : All part2368 rows2368 := sound (by decide +kernel)
theorem ok2400 : All part2400 rows2400 := sound (by decide +kernel)
theorem ok2432 : All part2432 rows2432 := sound (by decide +kernel)
theorem ok2464 : All part2464 rows2464 := sound (by decide +kernel)
theorem ok2496 : All part2496 rows2496 := sound (by decide +kernel)
theorem ok2528 : All part2528 rows2528 := sound (by decide +kernel)
end DFlat.CutVertex
