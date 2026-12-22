import DFlat.Flat.Single
import DFlat.Cartwheel.TenLedger

/-! A branch of the degree search proves that the net contribution is
too small, that an actual catalogue witness applies, or that one of the
published residual intervals contains this branch. -/
namespace DFlat.Flat.Single
open Cartwheel Tree
variable {s : Nat} {f : Nat → Nat} {d bits j : Nat}

def constraints (s i b : Nat) :=
  let lo := 5 + b%4
  let hi := 5 + (b >>> 2)%4
  ((lo == 5) || s.testBit (20*i + 2*(lo-1) + 1)) &&
  ((hi == 8) || s.testBit (20*i + 2*hi))

def covers (s d b : Nat) : Nat → Bool
  | 0 => true
  | j+1 => constraints s (d+1+j) (b >>> (4*j)) && covers s d b j

def Holds (d b : Nat) (f : Nat → Nat) :=
  ∀ i, d < i → i ≤ 5*d →
    5 + (b >>> (4*(i-(d+1)))) % 4 ≤ f i ∧ f i ≤ 5 + (b >>> (4*(i-(d+1))+2)) % 4

theorem covers_sound (lo : ∀ i, 5 ≤ f i) (hi : ∀ i, f i ≤ 8)
    (ok : obey f s) (hit : covers s d bits (4*d) = true) : Holds d bits f := by
  have part (n j : Nat) (lt : j < n) (h : covers s d bits n = true) :
      constraints s (d+1+j) (bits >>> (4*j)) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [covers,Bool.and_eq_true] at h
      by_cases e : n = j
      · exact e ▸ h.1
      exact ih (by omega) h.2
  intro i l r
  have p := part _ (i-(d+1)) (by omega) hit
  rw [show d+1+(i-(d+1))=i by omega] at p
  simp only [constraints,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at p
  rw [Nat.shiftRight_add bits (4*(i-(d+1))) 2]
  constructor
  · rcases p.1 with e|h
    · rw [e]; exact lo _
    have := (Tree.no (f:=f) (i:=i) (show 5 + (bits >>> (4*(i-(d+1)))) % 4 - 1 < 10 by omega)).mp (ok _ h)
    omega
  · rcases p.2 with e|h
    · rw [e]; exact hi _
    exact (Tree.yes (f:=f) (i:=i) (by omega)).mp (ok _ h)

/-- The bit at threshold 8 is initially set at all slots of this
bounded-radius chart, including the unused positions. -/
def seed (k : Nat) : Nat :=
  ((List.range k).map fun i => below i 8).foldr (· ||| ·) 0

theorem seed_ok (hi : ∀ i, f i ≤ 8) (k) : obey f (seed k) := by
  suffices ∀ l : List Nat, obey f ((l.map fun i => below i 8).foldr (· ||| ·) 0) from this _
  intro l
  induction l with
  | nil => simp [obey]
  | cons a l ih =>
    rw [List.map_cons,List.foldr_cons,Nat.or_comm]
    exact below_sound ih (hi _)

/-- 255 is followed by a 16-bit local index for a residual box. -/
def run (rows : Ledger) (d : Nat) (cs : Clauses) (boxes : List Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, s, code =>
    let tag := code%256
    let tail := code/256
    if tag=0 then
      if net s rows < (10*d : Nat) - (60 : Int) then some tail else none
    else if tag ≤ 164 then
      match run rows d cs boxes fuel (left s (tag-1)) tail with
      | none => none
      | some t => run rows d cs boxes fuel (right s (tag-1)) t
    else if tag < 252 then
      if killed cs s (tag-165) then some tail else none
    else if tag < 255 then
      if killed cs s ((tag-252)*256+tail%256) then some (tail/256) else none
    else
      match boxes[tail%65536]? with
      | none => none
      | some b => if covers s d b (4*d) then some (tail/65536) else none

variable {rows : Ledger} {cs : Clauses} {boxes : List Nat}

def Valid (rows : Ledger) (d : Nat) (cs : Clauses) (boxes : List Nat) (s : Nat) :=
  ∀ f, (∀ i, 5 ≤ f i) → (∀ i, f i ≤ 8) → obey f s → Conclusions f cs →
    (∃ b, obey f b ∧ net b rows < (10*d : Nat) - (60 : Int)) ∨
    ∃ bits ∈ boxes, Holds d bits f

theorem join (k : Nat) (l : Valid rows d cs boxes (left s k))
    (r : Valid rows d cs boxes (right s k)) : Valid rows d cs boxes s := by
  intro f lo hi ok alive
  by_cases h : f (k/4) ≤ k%4+5
  · exact l f lo hi (below_sound ok h) alive
  exact r f lo hi (above_sound ok (Nat.lt_of_not_ge h)) alive

private theorem blocked (q : Nat) (hit : killed cs s q = true) : Valid rows d cs boxes s := by
  intro f lo hi ok alive
  unfold killed at hit
  split at hit
  · contradiction
  · next xs m =>
    exact False.elim (alive xs (List.mem_of_getElem? m)
      (fun x hx => has_sound lo (fun i => Nat.le_trans (hi i) (by decide)) ok
        (List.all_eq_true.mp hit _ hx)))

theorem sound {fuel code stop : Nat}
    (h : run rows d cs boxes fuel s code = some stop) : Valid rows d cs boxes s := by
  induction fuel generalizing s code stop with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at h
    dsimp only at h
    split at h
    · split at h
      · next pos => exact fun _ _ _ op _ => .inl ⟨s,op,pos⟩
      · contradiction
    split at h
    · split at h
      · contradiction
      · next m before => exact join _ (ih before) (ih h)
    split at h
    · split at h
      · exact blocked _ (by assumption)
      · contradiction
    split at h
    · split at h
      · exact blocked _ (by assumption)
      · contradiction
    split at h
    · contradiction
    next b hb =>
      split at h
      · next hit =>
        exact fun f lo hi op _ => .inr ⟨b,List.mem_of_getElem? hb,covers_sound lo hi op hit⟩
      · contradiction

theorem tree (code : Nat) (ok : (run rows d cs boxes 64 s code).isSome = true) :
    Valid rows d cs boxes s := by
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp ok
  exact sound h

end DFlat.Flat.Single
