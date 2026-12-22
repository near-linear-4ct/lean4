import RamPieceMap
import GraphMinor.Compute.PlanarityRamSolveList

/-! The common read-only layout for vertex and edge lookups in a piece.
Only the parent ring, whose darts are already stored in original numbering,
can contribute entries after the owner bucket. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane

inductive LookupKind where
  | vertex
  | edge

def LookupKind.counts : LookupKind → Arr | .vertex => 620 | .edge => 631
def LookupKind.starts : LookupKind → Arr | .vertex => 621 | .edge => 632
def LookupKind.items : LookupKind → Arr | .vertex => 622 | .edge => 633
def LookupKind.inverse : LookupKind → Arr | .vertex => 623 | .edge => 634

def LookupKind.project {n e f : ℕ} (kind : LookupKind) (G : Rotation n e f) (a : Plane.Dart e) : ℕ :=
  match kind with
  | .vertex => (G.tail a).val
  | .edge => a.1.val

variable {n e f : ℕ} {G : Rotation n e f} {kind : LookupKind}

structure LookupView (kind : LookupKind) (G : Rotation n e f) where
  s : State
  w : ℕ
  component : Fin (n+1)
  start : ℕ
  bucket : List ℕ
  parentCode : ℕ
  boundary : List (Plane.Dart e)
  fit : n+1+2*e+5*parentCode+start+bucket.length+100 < 2^w
  endpoint : Endpoints s G
  bucketFit : ∀ x ∈ bucket, x < 2^w
  short : boundary.length ≤ 5
  count : (s.arrs kind.counts)[component.val]? = some bucket.length
  beginAt : (s.arrs kind.starts)[component.val]? = some start
  item : ∀ j (hj : j < bucket.length), (s.arrs kind.items)[start+j]? = some bucket[j]
  incoming : (s.arrs 628)[component.val]? = some parentCode
  ringSize : parentCode ≠ 0 → (s.arrs 600)[parentCode-1]? = some boundary.length
  ringDart : ∀ j (hj : j < boundary.length),
    (s.arrs 601)[5*(parentCode-1)+j]? = some (idx boundary[j])
  boundaryLive : 0 < boundary.length → parentCode ≠ 0

def LookupView.items (v : LookupView kind G) : List ℕ :=
  v.bucket ++ v.boundary.map (kind.project G)

namespace LookupEval

variable {w : ℕ} {s : State} {x y r a : ℕ} {p q : Expr}

theorem reg (h : s.regs r = x) (fit : x < 2^w) : (Expr.reg r).eval w s = some x :=
  by simp [h,fit]

theorem add (a : p.eval w s = some x) (b : q.eval w s = some y) (fit : x+y < 2^w) :
    (Expr.op .add p q).eval w s = some (x+y) :=
  (eval_op a b).trans (binop_add fit)

theorem sub (a : p.eval w s = some x) (b : q.eval w s = some y) :
    (Expr.op .sub p q).eval w s = some (x-y) :=
  (eval_op a b).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt (Expr.eval_lt a)))

theorem mul (a : p.eval w s = some x) (b : q.eval w s = some y) (fit : x*y < 2^w) :
    (Expr.op .mul p q).eval w s = some (x*y) :=
  (eval_op a b).trans (checkWord_of_lt fit)

end LookupEval

private def ambientSlot : Expr := .op .add (.op .mul (.const 5) (.reg 645)) (.reg 646)
private def ambientEdge : Expr := .op .div (.reg 647) (.const 2)
private def ambientBit : Expr := .op .mod (.reg 647) (.const 2)

/-- Read one parent-ring dart. Register 645 contains the parent ring ID
and register 646 the position on the ring. Register 649 receives the
global vertex or edge number. -/
def readBoundary (kind : LookupKind) : Cmd :=
  .seq (.assign 647 (.read 601 ambientSlot)) (match kind with
    | .edge => .assign 649 ambientEdge
    | .vertex => .ite ambientBit (.assign 649 (.read 37 ambientEdge))
        (.assign 649 (.read 36 ambientEdge)))

theorem read_boundary (v : LookupView kind G) {u : State} (same : u.arrs = v.s.arrs)
    (id : u.regs 645 = v.parentCode-1) (pos : ℕ) (atPos : u.regs 646 = pos)
    (inRing : pos < v.boundary.length) :
    ∃ t k, Exec v.w (readBoundary kind) u t k ∧ k ≤ 18 ∧
      t.regs 649 = kind.project G v.boundary[pos] ∧ t.arrs = u.arrs ∧
      ∀ r, r ≠ 647 → r ≠ 649 → t.regs r = u.regs r := by
  let a := v.boundary[pos]
  let z := u.setReg 647 (idx a)
  have wide := v.fit
  have short := v.short
  have idBound : v.parentCode-1 ≤ v.parentCode := Nat.sub_le _ _
  have five := eval_const (s := u) (show 5 < 2^v.w by omega)
  have rID := LookupEval.reg id (show v.parentCode-1 < 2^v.w by omega)
  have rPos := LookupEval.reg atPos (show pos < 2^v.w by omega)
  have base := LookupEval.mul five rID (show 5*(v.parentCode-1) < 2^v.w by omega)
  have address := LookupEval.add base rPos (show 5*(v.parentCode-1)+pos < 2^v.w by omega)
  have dartFit : idx a < 2^v.w := (Add.bound a).trans (by omega)
  have fetch : Exec v.w (.assign 647 (.read 601 ambientSlot)) u z 7 :=
    .assign (eval_read address (by rw [same]; exact v.ringDart pos inRing) dartFit)
  have dartWord : (Expr.reg 647).eval v.w z = some (idx a) := LookupEval.reg rfl dartFit
  have two := eval_const (s := z) (show 2 < 2^v.w by omega)
  have edge : ambientEdge.eval v.w z = some a.1.val := by
    rw [ambientEdge,eval_op dartWord two]
    simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^v.w by omega]
  have bit : ambientBit.eval v.w z = some a.2.toNat := by
    rw [ambientBit,eval_op dartWord two]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,(Bool.toNat_le _).trans_lt (show 1 < 2^v.w by omega)]
  have tail (b : Bool) (flag : a.2 = b) :
      (Expr.read (if b then 37 else 36) ambientEdge).eval v.w z = some (G.tail a).val :=
    eval_read edge (by simpa [z,same,flag] using v.endpoint.2 a) ((G.tail a).isLt.trans (by omega))
  have finish : ∃ k, Exec v.w (match kind with
      | .edge => .assign 649 ambientEdge
      | .vertex => .ite ambientBit (.assign 649 (.read 37 ambientEdge))
          (.assign 649 (.read 36 ambientEdge))) z (z.setReg 649 (kind.project G a)) k ∧ k ≤ 10 := by
    cases kind
    · cases flag : a.2 with
      | false =>
        rw [flag] at bit
        exact ⟨8,Exec.ite_false bit (.assign (tail false flag)),by decide⟩
      | true =>
        rw [flag] at bit
        exact ⟨8,Exec.ite_true bit (by decide) (.assign (tail true flag)),by decide⟩
    · exact ⟨4,.assign edge,by decide⟩
  obtain ⟨k,run,tm⟩ := finish
  exact ⟨_,_,fetch.seq run,by omega,by simp [a],rfl,fun r n647 n649 => by simp [z,n647,n649]⟩

end DFlat.Ram.Peel
