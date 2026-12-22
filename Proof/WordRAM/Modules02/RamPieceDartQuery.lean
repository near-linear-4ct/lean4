import RamPieceNames
import RamPiecePacked

/-! Read, translate and seek darts without modifying the parent or piece arrays. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

def dartHalf (r : Reg) : Expr := .op .div (.reg r) (.const 2)
def dartBit (r : Reg) : Expr := .op .mod (.reg r) (.const 2)
def dartJoin (edge flag : Reg) : Expr := .op .add (.op .mul (.const 2) (.reg edge)) (dartBit flag)

variable {w m k l n e f : ℕ} {u v t s : State} {H : Rotation m k l} {G : Rotation n e f}

theorem eval_dart_half {r : Reg} {a : Plane.Dart e} (word : 2*e+3 < 2^w)
    (atR : u.regs r = idx a) : (dartHalf r).eval w u = some a.1.val := by
  have raw := Add.bound a
  have edge := a.1.isLt
  rw [dartHalf,eval_op (LookupEval.reg atR (by omega)) (eval_const (by omega))]
  simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^w by omega]

theorem eval_dart_bit {r : Reg} {a : Plane.Dart e} (word : 2*e+3 < 2^w)
    (atR : u.regs r = idx a) : (dartBit r).eval w u = some a.2.toNat := by
  have raw := Add.bound a
  have bit := Bool.toNat_le a.2
  rw [dartBit,eval_op (LookupEval.reg atR (by omega)) (eval_const (by omega))]
  simp [BinOp.eval,BinOp.raw,Add.tailBit,show a.2.toNat < 2^w by omega]

theorem eval_dart_join {x y : Reg} {a : Plane.Dart e} {b : Plane.Dart k}
    (word : 2*e+3 < 2^w) (wordB : 2*k+3 < 2^w) (atX : u.regs x = a.1.val) (atY : u.regs y = idx b)
    (bit : b.2 = a.2) : (dartJoin x y).eval w u = some (idx a) := by
  have edge := a.1.isLt
  have code := Add.bound a
  have flag := Bool.toNat_le a.2
  have atBit := eval_dart_bit wordB atY
  rw [bit] at atBit
  exact LookupEval.add (LookupEval.mul (eval_const (by omega)) (LookupEval.reg atX (by omega)) (by omega))
    atBit (by omega)

/-- Registers shared by the piece builder, plus the arrays read by its lookups. -/
def DartQueryFrame (u t : State) : Prop :=
  t.arrs = u.arrs ∧ ∀ j : ℕ, j < 641 ∨ (649 < j ∧ j < 654) ∨ 656 < j → t.regs j = u.regs j

theorem DartQueryFrame.trans (a : DartQueryFrame u v) (b : DartQueryFrame v t) :
    DartQueryFrame u t :=
  ⟨b.1.trans a.1,fun j h => (b.2 j h).trans (a.2 j h)⟩

theorem DartQueryFrame.setReg {r x : ℕ} (scratch : (641 ≤ r ∧ r ≤ 649) ∨ (654 ≤ r ∧ r ≤ 656)) :
    DartQueryFrame u (u.setReg r x) :=
  ⟨rfl,fun j h => State.setReg_regs_ne _ _ (show j ≠ r by omega)⟩

theorem DartQueryFrame.lookup (arrs : t.arrs = u.arrs)
    (regs : ∀ j : ℕ, j < 642 ∨ 649 < j → t.regs j = u.regs j) : DartQueryFrame u t :=
  ⟨arrs,fun j h => regs j (by omega)⟩

def readTailAt (low high : Arr) (src dst : Reg) : Cmd :=
  .ite (dartBit src) (.assign dst (.read high (dartHalf src))) (.assign dst (.read low (dartHalf src)))

theorem read_tail_at {a : Plane.Dart e} {src dst : Reg} {low high : Arr}
    (word : n+1+2*e+3 < 2^w) (atR : u.regs src = idx a)
    (stored : (u.arrs (if a.2 then high else low))[a.1.val]? = some (G.tail a).val) :
    Exec w (readTailAt low high src dst) u (u.setReg dst (G.tail a).val) 8 := by
  have bit := eval_dart_bit (by omega : 2*e+3 < 2^w) atR
  have edge := eval_dart_half (by omega : 2*e+3 < 2^w) atR
  have tail := eval_read edge stored ((G.tail a).isLt.trans (by omega))
  cases flag : a.2 <;> simp only [flag, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false,
    ite_true] at bit tail
  · exact .ite_false bit (.assign tail)
  · exact .ite_true bit (by decide) (.assign tail)

variable {ds : List (List (Plane.Dart e))} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)} {r : G.Restriction H vertex (G.inducedEdges vertex)}

def pieceLift : Cmd :=
  .seq (.assign 641 (dartHalf 657)) (.seq (lookupForward .edge) (.assign 655 (dartJoin 642 657)))

theorem ram_piece_lift {p : PieceLookup o w} (names : PieceNames p r) {a : Plane.Dart k}
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val) (cursor : u.regs 657 = idx a) :
    ∃ t cost, Exec w pieceLift u t cost ∧ cost ≤ 60 ∧ DartQueryFrame u t ∧
      t.regs 655 = idx (r.lift a) ∧ t.regs 653 = u.regs 653 := by
  have fit := p.fit
  have small := (piece_sizes r).2
  let q := u.setReg 641 a.1.val
  have set : Exec w (.assign 641 (dartHalf 657)) u q 4 :=
    .assign (eval_dart_half (by omega : 2*k+3 < 2^w) cursor)
  let view := (p.view .edge).rebase q (parent.lookup .edge) (parent.2 37 (by decide))
  obtain ⟨j,jval,jword⟩ := names.edge_forward a.1
  have query : q.regs 641 = j.val := by simp [q,jval]
  obtain ⟨v,cost,lookup,timing,raw,kept,regs⟩ :=
    lookup_forward view j (by change q.regs 640 = p.component.val; simpa [q] using key) query
  have edge : v.regs 642 = (r.lift a).1.val := raw.trans jword
  have flag : v.regs 657 = idx a := (regs 657 (by decide)).trans cursor
  have join : (dartJoin 642 657).eval w v = some (idx (r.lift a)) :=
    eval_dart_join (by omega) (by omega) edge flag rfl
  let t := v.setReg 655 (idx (r.lift a))
  refine ⟨t,4+(cost+8),set.seq (lookup.seq (.assign join)),by omega,?_,by simp [t],?_⟩
  · exact (DartQueryFrame.setReg (r := 641) (by decide)).trans
      ((DartQueryFrame.lookup kept regs).trans (DartQueryFrame.setReg (r := 655) (by decide)))
  · have h : v.regs 653 = q.regs 653 := regs 653 (by decide)
    simpa [t,q] using h

def pieceTail : Cmd :=
  .seq (readTailAt 36 37 655 641) (.seq (lookupInverse .vertex) (.assign 654 (.reg 642)))

theorem ram_piece_tail {p : PieceLookup o w} (names : PieceNames p r) {a : Plane.Dart k}
    (nodup : (pieceVertices o p.cell p.representative).Nodup)
    (parent : PieceParentFrame s u) (key : u.regs 640 = p.component.val) (cursor : u.regs 655 = idx (r.lift a)) :
    ∃ t cost, Exec w pieceTail u t cost ∧ cost ≤ 230 ∧ DartQueryFrame u t ∧
      t.regs 654 = (H.tail a).val ∧ t.regs 655 = u.regs 655 ∧ t.regs 653 = u.regs 653 := by
  have fit := p.fit
  have small := (piece_sizes r).1
  let q := u.setReg 641 (G.tail (r.lift a)).val
  have stored : (u.arrs (if (r.lift a).2 then 37 else 36))[(r.lift a).1.val]? =
      some (G.tail (r.lift a)).val := by
    rw [parent.1 _ (by cases (r.lift a).2 <;> decide)]
    exact p.endpoints.2 _
  have load := read_tail_at (G := G) (w := w) (dst := 641) (by omega) cursor stored
  let view := (p.view .vertex).rebase q (parent.lookup .vertex) (parent.2 37 (by decide))
  obtain ⟨pos,atPos,pfit,loc⟩ := names.vertex_query (H.tail a)
  have read : (q.arrs 623)[(vertex (H.tail a)).val]? = some pos := by rw [State.setReg_arrs,parent.1 623 (by decide)]; exact atPos
  have query : q.regs 641 = (vertex (H.tail a)).val := by simp [q,r.tail a]
  have word : (vertex (H.tail a)).val < 2^w := (vertex _).isLt.trans (by omega)
  obtain ⟨v,cost,lookup,timing,raw,kept,regs⟩ :=
    lookup_inverse view (by change q.regs 640 = p.component.val; simpa [q] using key) query word
      read pfit loc (PieceNames.vertex_suffix_nodup (p:=p) nodup)
  let t := v.setReg 654 (H.tail a).val
  have save : Exec w (.assign 654 (.reg 642)) v t 2 :=
    .assign (LookupEval.reg raw ((H.tail a).isLt.trans (by omega)))
  refine ⟨t,8+(cost+2),load.seq (lookup.seq save),by omega,?_,by simp [t],?_,?_⟩
  · exact (DartQueryFrame.setReg (r := 641) (by decide)).trans
      ((DartQueryFrame.lookup kept regs).trans (DartQueryFrame.setReg (r := 654) (by decide)))
  · have h : v.regs 655 = q.regs 655 := regs 655 (by decide)
    simpa [t,q] using h
  · have h : v.regs 653 = q.regs 653 := regs 653 (by decide)
    simpa [t,q] using h

end DFlat.Ram.Peel
