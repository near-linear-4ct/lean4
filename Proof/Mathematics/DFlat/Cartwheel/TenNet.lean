import DFlat.Cartwheel.TenPay

namespace DFlat.Cartwheel.Tree

def left (s id : Nat) := s ||| below (id/4) (id%4+5)
def right (s id : Nat) := s ||| above (id/4) (id%4+5)

/-- 0 tests net charge. 1..164 split a slot. 165..252 test a clause.
253..255 address longer clause lists using a second byte. -/
def readNet (rows : Ledger) (goal : Int) (cs : Clauses) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, s, code =>
    let tag := code%256
    let tail := code/256
    if tag = 0 then
      if net s rows < goal then some tail else none
    else if tag ≤ 164 then
      match readNet rows goal cs fuel (left s (tag-1)) tail with
      | none => none
      | some t => readNet rows goal cs fuel (right s (tag-1)) t
    else if tag < 253 then
      if killed cs s (tag-165) then some tail else none
    else
      if killed cs s ((tag-253)*256+tail%256) then some (tail/256) else none

variable {rows : Ledger} {goal : Int} {cs : Clauses} {s k : Nat}

def Valid (rows : Ledger) (goal : Int) (cs : Clauses) (s : Nat) :=
  ∀ f, (∀ i, 5 ≤ f i) → (∀ i, f i ≤ 9) → obey f s → Conclusions f cs →
    ∃ b, obey f b ∧ net b rows < goal

theorem join (k : Nat)
    (l : Valid rows goal cs (left s k)) (r : Valid rows goal cs (right s k)) :
    Valid rows goal cs s := by
  intro f lo hi ok alive
  by_cases h : f (k/4) ≤ k%4+5
  · exact l f lo hi (below_sound ok h) alive
  · exact r f lo hi (above_sound ok (Nat.lt_of_not_ge h)) alive

private theorem blocked (q : Nat) (hit : killed cs s q = true) : Valid rows goal cs s := by
  intro f lo hi ok alive
  unfold killed at hit
  split at hit
  · contradiction
  · next xs m =>
    exact False.elim (alive xs (List.mem_of_getElem? m)
      (fun x hx => has_sound lo hi ok (List.all_eq_true.mp hit _ hx)))

theorem net_sound {fuel code stop : Nat}
    (ok : readNet rows goal cs fuel s code = some stop) :
    Valid rows goal cs s := by
  induction fuel generalizing s code stop with
  | zero => simp [readNet] at ok
  | succ fuel ih =>
    rw [readNet] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · next h => exact fun _ _ _ p _ => ⟨s,p,h⟩
      · contradiction
    split at ok
    · split at ok
      · contradiction
      · next t r => exact join _ (ih r) (ih ok)
    split at ok <;> split at ok <;> try contradiction
    all_goals apply blocked _ (by assumption)

theorem tree (code : Nat) (ok : (readNet rows goal cs 64 s code).isSome = true) :
    Valid rows goal cs s := by
  obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp ok
  exact net_sound e

end DFlat.Cartwheel.Tree
