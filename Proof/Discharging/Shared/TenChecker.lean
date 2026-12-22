import DFlat.Cartwheel.TenPieces

namespace DFlat.Cartwheel.Tree

theorem cachedPasses {w : List Nat} {cs : Clauses} {code : Nat} {rows : Table}
    (cached : table w = rows)
    (check : (run rows (w.length*10-60) cs 64 0 code).isSome = true) :
    passes w cs code = true := by
  simpa only [passes, cached] using check

theorem firstCheck {xs : List Entry} {code : Nat}
    (h : passes (xs.headD default).1 (xs.headD default).2 code = true) :
    checks xs [code] = true := by
  cases xs with
  | nil => simp [checks]
  | cons _ _ => simpa [checks] using h

end DFlat.Cartwheel.Tree
