import RamPrimaryBuckets
import DFlat.Plane.BoardSlots

/-! Input tables for completing a cell. Face identifiers are mathematical
labels. The RAM accesses a face by reading its first boundary dart. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f w : Nat} {G : Rotation n e f} {B : Tile.Board G}

structure PiecePacked (s : State) (G : Rotation n e f) : Prop where
  order : s.regs 650 = n+1
  edges : s.regs 651 = e
  ends : ∀ d, (s.arrs (if d.2 then 637 else 636))[d.1.val]? = some (G.tail d).val
  steps : ∀ d, (s.arrs 639)[idx d]? = some (idx (G.step d))

structure FaceRows (s : State) (o : B.Ordering) (drop : J f → Nat) : Prop where
  count : s.regs 700 = o.rings.length
  kind : ∀ i : Fin o.rings.length, (s.arrs 700)[3*i.val]? = some (B.kind (o.rings.get i)).val
  first : ∀ i : Fin o.rings.length,
    (s.arrs 700)[3*i.val+1]? = some (idx ((B.poly (o.rings.get i)).dart 0))
  dropAt : ∀ i : Fin o.rings.length, (s.arrs 700)[3*i.val+2]? = some (drop (o.rings.get i))
  dropValid : ∀ j, drop j = 0 ∨
    (hub (B.kind j) = false ∧ 3 ≤ drop j ∧ drop j < rim (B.kind j))

def WordFit (w n e k : Nat) : Prop := n+1+12*(e+k)+100 < 2^w

def recordWord (offset : Nat) : Expr :=
  .read 700 (.op .add (.op .mul (.const 3) (.reg 705)) (.const offset))

theorem record_eval {s : State} {o : B.Ordering} {i : Fin o.rings.length}
    (width : WordFit w n e o.rings.length) (atRow : s.regs 705 = i.val)
    {offset z : Nat} (few : offset ≤ 2) (fit : z < 2^w)
    (record : (s.arrs 700)[3*i.val+offset]? = some z) :
    (recordWord offset).eval w s = some z := by
  unfold WordFit at width
  have h := i.isLt
  have atI : (Expr.reg 705).eval w s = some i.val := by
    simp [atRow,show i.val < 2^w by omega]
  have base := (eval_op (eval_const (s:=s) (show 3 < 2^w by omega)) atI).trans
    (binop_mul (show 3*i.val < 2^w by omega))
  have off := (eval_op base (eval_const (show offset < 2^w by omega))).trans
    (binop_add (show 3*i.val+offset < 2^w by omega))
  exact eval_read off record fit

end DFlat.Ram.Board
