import DFlat.Half

open Probe
namespace DFlat

/-- Each pending interval is written as (highest endpoint, number of
pairs). Pair its highest endpoint with the (2t+1)-st lower endpoint.
The two remaining intervals must be matched separately. -/
def next (i k t : Nat) (tail : Work) : Work :=
  let j := i-(2*t+1)
  push (i-1) t (push (j-1) (k-1-t) tail)

def Fits : Nat → Work → Prop
  | _, [] => True
  | d, (i,k)::tail => 0 < k ∧ 2*k ≤ i+1 ∧ i ≤ d ∧ Fits (i-2*k) tail

theorem Fits.mono {d e : Nat} {w : Work} (h : Fits d w) (he : d ≤ e) :
    Fits e w := by
  cases w with
  | nil => trivial
  | cons v tl => cases v; simp only [Fits] at *; grind

theorem Fits.next {i k t d : Nat} {tail : Work}
    (h : Fits d ((i,k)::tail)) (ht : t < k) : Fits (i-1) (DFlat.next i k t tail) := by
  rw [Fits] at h
  unfold DFlat.next push
  simp only [beq_iff_eq]
  split <;> split
  all_goals
    try simp only [Fits]
    repeat' first | apply And.intro | exact h.2.2.2.mono (by omega) | omega

/-- Uncompressed mathematical specification. For each possible mate we
retain both exchange choices, without dropping a row or looking at a mask. -/
def covers : Nat → Work → (Row → Prop) → Row → Prop
  | 0, _, X, s => X s
  | _+1, [], X, s => X s
  | f+1, (i,k)::tail, X, s =>
    ∀ t, t < k → covers f (next i k t tail) (allow i (i-(2*t+1)) X) s

variable {f d : Nat} {w : Work} {X Y : Row → Prop}

theorem covers_of_mem (f : Nat) (w : Work) (s : Row) (h : X s) :
    covers f w X s := by
  induction f generalizing w X with
  | zero => exact h
  | succ f ih =>
    cases w with
    | nil => exact h
    | cons v tl =>
      cases v
      rw [covers]
      intro t ht
      exact ih _ (Or.inl h)

/-- A change of representation is harmless if it preserves lookup and
commutes with the flips still allowed by the pending intervals. -/
theorem covers_map (hw : Fits d w) (p : Row → Row)
    (h : ∀ s, X (p s) ↔ Y s)
    (hc : ∀ j, j ≤ d → ∀ s, p (toggle j s) = toggle j (p s))
    (s : Row) : covers f w X (p s) ↔ covers f w Y s := by
  induction f generalizing d w X Y with
  | zero => exact h s
  | succ f ih =>
    cases w with
    | nil => exact h s
    | cons v tail =>
      obtain ⟨i,k⟩ := v
      have hi := hw
      rw [Fits] at hi
      rw [covers, covers]
      refine forall_congr' fun t => forall_congr' fun ht => ?_
      refine ih (hw.next ht) (fun a => ?_) (fun j hj => hc j (by omega))
      unfold allow
      rw [← hc i hi.2.2.1, ← hc _ (by omega), h, h]

/-- Lists of chords, chosen by splitting a linearly ordered interval.
The empty work list ends the construction, and fuel can request a prefix. -/
inductive Matching : Nat → Work → List (Nat × Nat) → Prop
  | stop (w : Work) : Matching 0 w []
  | done (f : Nat) : Matching (f+1) [] []
  | pair {i k t f : Nat} {tail m : Work} (ht : t < k)
      (sub : Matching f (next i k t tail) m) :
      Matching (f+1) ((i,k)::tail) ((i,i-(2*t+1))::m)

/-- Independently switch or leave each chosen pair. -/
def switches : Work → Row → Row → Prop
  | [], s, z => z = s
  | (i,j)::tail, s, z =>
      ∃ a, switches tail s a ∧ (z = a ∨ z = toggle j (toggle i a))

theorem covers_iff (f : Nat) (w : Work) (X : Row → Prop) (s : Row) :
    covers f w X s ↔ ∀ m, Matching f w m → ∃ z, switches m s z ∧ X z := by
  induction f generalizing w X with
  | zero =>
    constructor
    · intro h m hm; cases hm; exact ⟨s,rfl,h⟩
    · intro h; obtain ⟨z,hz,hx⟩ := h [] (.stop w); exact (show z = s from hz) ▸ hx
  | succ f ih =>
    cases w with
    | nil =>
      constructor
      · intro h m hm; cases hm; exact ⟨s,rfl,h⟩
      · intro h; obtain ⟨z,hz,hx⟩ := h [] (.done f); exact (show z = s from hz) ▸ hx
    | cons v tail =>
      obtain ⟨i,k⟩ := v
      rw [covers]
      constructor
      · intro h m hm
        cases hm with
        | @pair _ _ t _ _ rest ht sub =>
          obtain ⟨a,ha,hx⟩ := (ih _ _).mp (h t ht) rest sub
          rcases hx with h0|h1
          · exact ⟨a,⟨a,ha,Or.inl rfl⟩,h0⟩
          · exact ⟨_,⟨a,ha,Or.inr rfl⟩,h1⟩
      · intro h t ht
        apply (ih _ _).mpr
        intro m hm
        obtain ⟨z,hz,hx⟩ := h _ (.pair ht hm)
        rw [switches] at hz
        obtain ⟨a,ha,hz⟩ := hz
        refine ⟨a,ha,?_⟩
        rcases hz with rfl|rfl
        · exact Or.inl hx
        · exact Or.inr hx

end DFlat
