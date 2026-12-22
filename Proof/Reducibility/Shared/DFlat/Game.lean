import DFlat.Trace
namespace DFlat.Trace
open Probe
variable {gs : List Feasible.Shape} {m : Nat} {pos : Row → Nat}

theorem slot_valid (hg : Good gs) (hp : Slot gs m pos) (s : Row) :
    (validMask gs).testBit (pos s) = true := by
  induction hp with
  | here hl =>
    rw [Good] at hg
    rw [validMask, Nat.testBit_or, active_read hl hg.2.1]
    rfl
  | later _ ih =>
    rw [Good] at hg
    simp [validMask, ih hg.2.2.2]

theorem game_of_decoder {g : Patch} {net : List Layer} {seed v k : Nat} {f : Nat → Word}
    (hg : Good gs)
    (lane : ∀ {m pos}, Slot gs m pos →
      ∃ pat, pat.length = g.ring ∧ arity pat = m ∧ ∀ s, f (pos s) = word pat s)
    (wires : ∀ p, (validMask gs).testBit p = true →
      (rotates (f p) (f (source net p)) = true ∧
       rotates (f p) (f (source net.reverse p)) = true) ∧
      (seed.testBit p = true → ∃ extra, proper g (f p) extra = true))
    (hv : (validMask gs).testBit v = true) (hw : BoundaryWins gs net seed k v) :
    Game g k (f v) := by
  induction k generalizing v
  case zero => exact (wires v hv).2 hw
  case succ k ih =>
    have he := wires v hv
    rw [BoundaryWins] at hw
    obtain ⟨m,q,a,hq,link,steps⟩ := hw
    obtain ⟨pat,hpat,hm,hdec⟩ := lane hq
    rw [Game]
    refine ⟨pat,a,hpat,?_,?_⟩
    · rw [← hdec]
      rcases link with e|e|e
      · rw [e]; simp [rotates]
      · rw [← e]; exact he.1.1
      · rw [← e]; exact he.1.2
    · rw [hm]
      intro owner ho
      obtain ⟨z,hz,hnext⟩ := steps owner ho
      refine ⟨z,hz,?_⟩
      rw [← hdec]
      exact ih (slot_valid hg hq z) hnext

end DFlat.Trace
