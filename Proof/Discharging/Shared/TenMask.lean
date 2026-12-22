import TenChecker

namespace DFlat.Cartwheel.Tree

/-- Each set bit permits checking only the cap of that row. -/
def maskedTotal (s : Nat) : Table → Nat → Nat
  | [], _ => 0
  | row :: tail, m =>
    (if m % 2 = 1 then row.1 else min row.1 (sum s row.2)) + maskedTotal s tail (m / 2)

theorem upper_le_masked (s : Nat) (rows : Table) (m : Nat) :
    upperTotal s rows ≤ maskedTotal s rows m := by
  induction rows generalizing m with
  | nil => exact Nat.le_refl _
  | cons row tail ih =>
    simp only [upperTotal, maskedTotal]
    refine Nat.add_le_add ?_ (ih _)
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

/-- One mask is consumed at each charge leaf, in preorder. -/
def runMasked (bound : Nat → Nat → Nat) (goal : Nat) (cs : Clauses) :
    Nat → Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | fuel+1, s, code, masks =>
    let tag := code % 256
    let tail := code / 256
    if tag = 0 then
      match masks with
      | [] => none
      | mask :: rest =>
        if bound s mask < goal then some (tail, rest) else none
    else if tag ≤ 200 then
      let id := tag - 1
      let j := id / 4
      let k := id % 4 + 5
      match runMasked bound goal cs fuel (s ||| 2^(20*j+2*k)) tail masks with
      | none => none
      | some (t, more) => runMasked bound goal cs fuel (s ||| 2^(20*j+2*k+1)) t more
    else
      if killed cs s (if tag = 255 then tail % 256 else tag - 201)
      then some ((if tag = 255 then tail / 256 else tail), masks)
      else none

theorem runMasked_sound {rows goal cs fuel s code masks stop more} {bound : Nat → Nat → Nat}
    (bounds : ∀ s m, upperTotal s rows ≤ bound s m)
    (ok : runMasked bound goal cs fuel s code masks = some (stop, more)) :
    run rows goal cs fuel s code = some stop := by
  induction fuel generalizing s code masks stop more with
  | zero => contradiction
  | succ fuel ih =>
    rw [runMasked.eq_def] at ok
    rw [run]
    dsimp only at *
    by_cases tagzero : code % 256 = 0
    · simp only [tagzero, ↓reduceIte] at ok ⊢
      cases masks with
      | nil => simp at ok
      | cons mask rest =>
        change (if bound s mask < goal then some (code/256, rest) else none) =
          some (stop, more) at ok
        by_cases lt : bound s mask < goal
        · have pass := Nat.lt_of_le_of_lt (bounds s mask) lt
          simp only [lt, pass, ↓reduceIte] at ok ⊢
          exact congrArg (fun it : Option (Nat × List Nat) => it.map Prod.fst) ok
        · simp [lt] at ok
    · simp only [tagzero, ↓reduceIte] at ok ⊢
      by_cases branch : code % 256 ≤ 200
      · simp only [branch, ↓reduceIte] at ok ⊢
        split at ok
        · contradiction
        · rename_i t masks' eq
          rw [ih eq]
          exact ih ok
      · simp only [branch, ↓reduceIte] at ok ⊢
        by_cases ext : code % 256 = 255 <;> simp only [ext, ↓reduceIte] at ok ⊢
        all_goals
          split <;> rename_i h
          · simp only [h, ↓reduceIte] at ok
            exact congrArg (fun it : Option (Nat × List Nat) => it.map Prod.fst) ok
          · simp [h] at ok

def maskedPasses (w : List Nat) (cs : Clauses) (code : Nat) (masks : List Nat) :=
  (runMasked (fun s m => maskedTotal s (table w) m) (w.length * 10 - 60) cs 64 0 code masks).isSome

theorem maskedPasses_sound {w : List Nat} {cs : Clauses} {code : Nat} {masks : List Nat}
    (ok : maskedPasses w cs code masks = true) : passes w cs code = true := by
  simp only [maskedPasses] at ok
  generalize h : runMasked (fun s m => maskedTotal s (table w) m) (w.length * 10 - 60) cs 64 0 code masks = result at ok
  cases result with
  | none => contradiction
  | some pair =>
    obtain ⟨stop,more⟩ := pair
    simp [passes, runMasked_sound (fun s m => upper_le_masked s (table w) m) h]

end DFlat.Cartwheel.Tree
