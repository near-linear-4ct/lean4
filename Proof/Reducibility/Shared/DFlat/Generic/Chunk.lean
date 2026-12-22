import DFlat.Step
namespace DFlat

/-- Only the initial and final tables are required as inputs. All internal
tables are recomputed by kernel reduction, including their padding tests. -/
def checkChunk (gs : List Probe.Feasible.Shape) (net : List Probe.Layer)
    (target : Nat) : Nat → Nat → Bool
  | 0,x => x == target
  | n+1,x =>
    let y := Probe.Feasible.step gs net x
    decide (clean gs y) && checkChunk gs net target n y

theorem chunk_verified {gs net seed s n x y}
    (hg : Good gs) (hn : disjoint net = true)
    (before : Verified gs net seed s x) (ok : checkChunk gs net y n x = true) :
    Verified gs net seed (s+n) y := by
  induction n generalizing s x with
  | zero =>
    rw [checkChunk,beq_iff_eq] at ok
    exact ok ▸ before
  | succ n ih =>
    rw [checkChunk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [show s+(n+1) = (s+1)+n by omega]
    exact ih (advance_verified hg hn before rfl ok.1) ok.2

end DFlat
