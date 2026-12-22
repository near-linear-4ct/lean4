import FastChartRows

namespace DFlat.Cartwheel.Cover

def chartPairs : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits % 64, (bits >>> 6) % 64) :: chartPairs n (bits >>> 12)

end DFlat.Cartwheel.Cover
