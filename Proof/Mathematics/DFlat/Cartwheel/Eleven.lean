import DFlat.Cartwheel.Words

namespace DFlat.Cartwheel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Number before rotation equivalence. -/
theorem count_eleven : (words 11 5).length = 419 := by decide +kernel

end DFlat.Cartwheel
