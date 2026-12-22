import DFlat.CutVertex.Check
import DFlat.Orientation.Data
import AllD

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem ok512 : All part512 rows512 := sound (by decide +kernel)
theorem ok544 : All part544 rows544 := sound (by decide +kernel)
theorem ok576 : All part576 rows576 := sound (by decide +kernel)
theorem ok608 : All part608 rows608 := sound (by decide +kernel)
theorem ok640 : All part640 rows640 := sound (by decide +kernel)
theorem ok672 : All part672 rows672 := sound (by decide +kernel)
theorem ok704 : All part704 rows704 := sound (by decide +kernel)
theorem ok736 : All part736 rows736 := sound (by decide +kernel)
theorem ok768 : All part768 rows768 := sound (by decide +kernel)
theorem ok800 : All part800 rows800 := sound (by decide +kernel)
theorem ok832 : All part832 rows832 := sound (by decide +kernel)
theorem ok864 : All part864 rows864 := sound (by decide +kernel)
theorem ok896 : All part896 rows896 := sound (by decide +kernel)
theorem ok928 : All part928 rows928 := sound (by decide +kernel)
theorem ok960 : All part960 rows960 := sound (by decide +kernel)
theorem ok992 : All part992 rows992 := sound (by decide +kernel)
end DFlat.CutVertex
