import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok2560 : All part2560 rows2560 := sound (by decide +kernel)
theorem ok2592 : All part2592 rows2592 := sound (by decide +kernel)
theorem ok2624 : All part2624 rows2624 := sound (by decide +kernel)
theorem ok2656 : All part2656 rows2656 := sound (by decide +kernel)
theorem ok2688 : All part2688 rows2688 := sound (by decide +kernel)
theorem ok2720 : All part2720 rows2720 := sound (by decide +kernel)
theorem ok2752 : All part2752 rows2752 := sound (by decide +kernel)
theorem ok2784 : All part2784 rows2784 := sound (by decide +kernel)
theorem ok2816 : All part2816 rows2816 := sound (by decide +kernel)
theorem ok2848 : All part2848 rows2848 := sound (by decide +kernel)
theorem ok2880 : All part2880 rows2880 := sound (by decide +kernel)
theorem ok2912 : All part2912 rows2912 := sound (by decide +kernel)
theorem ok2944 : All part2944 rows2944 := sound (by decide +kernel)
theorem ok2976 : All part2976 rows2976 := sound (by decide +kernel)
theorem ok3008 : All part3008 rows3008 := sound (by decide +kernel)
theorem ok3040 : All part3040 rows3040 := sound (by decide +kernel)
end DFlat.CutVertex
