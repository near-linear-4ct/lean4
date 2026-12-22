import DFlat.Orientation.Check
import DFlat.Structure.BeltCheck

namespace DFlat.Orientation
open Structure Trace

/-- Each move uses four six-bit labels. A zero code ends the forest.
The decoder is used only to propose moves. -/
def moves : Nat → Nat → List Move
  | 0,_ => []
  | k+1,z =>
    if z == 0 then []
    else (z%64,z/64%64,z/4096%64,z/262144%64)::moves k (z/16777216)

def batch : List Patch → List Rows → List Schedule → List Nat → Bool
  | [],[],[],[] => true
  | g::gs,r::rs,s::ss,x::xs => check g r s.1 s.2 (moves 64 x) && batch gs rs ss xs
  | _,_,_,_ => false

structure Valid (gs : List Patch) (rs : List Rows) (ss : List Schedule) : Prop where
  len : gs.length = rs.length
  belts : gs.length = ss.length
  proof : ∀ (i : Nat) (a : i < gs.length) (b : i < rs.length) (c : i < ss.length),
    Checked gs[i] rs[i] ss[i].1 ss[i].2

theorem batch_sound {gs : List Patch} {rs : List Rows} {ss : List Schedule}
    (xs : List Nat) (ok : batch gs rs ss xs = true) : Valid gs rs ss := by
  induction gs generalizing rs ss xs with
  | nil =>
    cases rs <;> cases ss <;> cases xs <;> try contradiction
    exact ⟨rfl,rfl,by simp⟩
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    have rest := ih xs t
    refine ⟨by simp [rest.len],by simp [rest.belts],?_⟩
    intro i a b c
    cases i with
    | zero => exact sound _ h
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact rest.proof j _ _ _

theorem combine {gs hs : List Patch} {rs ts : List Rows} {ss us : List Schedule}
    (a : Valid gs rs ss) (b : Valid hs ts us) : Valid (gs++hs) (rs++ts) (ss++us) := by
  refine ⟨by simp [a.len,b.len],by simp [a.belts,b.belts],?_⟩
  intro i h j k
  by_cases lt : i < gs.length
  · rw [List.getElem_append_left lt,List.getElem_append_left (show i < rs.length by rw [← a.len];exact lt),
        List.getElem_append_left (show i < ss.length by rw [← a.belts];exact lt)]
    exact a.proof i _ _ _
  · rw [List.getElem_append_right (Nat.le_of_not_lt lt),
        List.getElem_append_right (show rs.length ≤ i by rw [← a.len];omega),
        List.getElem_append_right (show ss.length ≤ i by rw [← a.belts];omega)]
    simp only [← a.len,← a.belts]
    exact b.proof _ _ _ _

end DFlat.Orientation
