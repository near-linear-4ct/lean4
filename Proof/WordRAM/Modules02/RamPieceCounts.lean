import RamPieceDartQuery

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

private def incomingCode : Expr := .read 628 (.reg 640)
private def parentSize : Cmd :=
  .ite incomingCode (.assign 652 (.read 600 (.op .sub incomingCode (.const 1)))) (.assign 652 (.const 0))
private def countExpr (kind : LookupKind) : Expr :=
  .op .add (.read kind.counts (.reg 640)) (.reg 652)

def pieceCounts : Cmd :=
  .seq parentSize (.seq (.assign 650 (countExpr .vertex))
    (.seq (.assign 651 (countExpr .edge)) (.assign 653 (.reg 651))))

variable {n e f w m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s : State} {o : Ordered G ds s}
    {vertex : Fin (m+1) → Fin (n+1)} {r : G.Restriction H vertex (G.inducedEdges vertex)}

theorem ram_piece_counts {p : PieceLookup o w} (names : PieceNames p r) {u : State}
    (parent : PieceParentFrame s u) (component : u.regs 640 = p.component.val) :
    ∃ t time, Exec w pieceCounts u t time ∧ time ≤ 30 ∧ t.arrs = u.arrs ∧
      t.regs 640 = p.component.val ∧ t.regs 650 = m+1 ∧ t.regs 651 = k ∧ t.regs 653 = k ∧
      ∀ j : ℕ, j < 650 ∨ 653 < j → t.regs j = u.regs j := by
  let v := (p.view .vertex).rebase u (parent.lookup .vertex) (parent.2 37 (by decide))
  let a := u.setReg 652 p.boundary.length
  have fit := p.fit
  have vf := v.fit
  have small := piece_sizes r
  have componentFit := p.component.isLt.trans (show n+1 < 2^w by omega)
  have incoming : incomingCode.eval w u = some v.parentCode :=
    eval_read (LookupEval.reg component componentFit) v.incoming (by
      change n+1+2*e+5*v.parentCode+v.start+v.bucket.length+100 < 2^w at vf
      omega)
  have ring : p.boundary.length ≤ 5 := v.short
  have atA : ∃ time ≤ 10, Exec w parentSize u a time := by
    by_cases zero : v.parentCode = 0
    · have empty : p.boundary.length = 0 := Nat.eq_zero_of_not_pos fun h => v.boundaryLive h zero
      rw [zero] at incoming
      have assign : Exec w (.assign 652 (.const 0)) u a 2 := by
        have put := exec_setc (s:=u) (dst:=652) (show 0 < 2^w by omega)
        simpa [a,empty] using put
      exact ⟨4,by decide,.ite_false incoming assign⟩
    ·
      have val := eval_read (LookupEval.sub incoming (eval_const (show 1 < 2^w by omega))) (v.ringSize zero)
        (show p.boundary.length < 2^w by omega)
      exact ⟨8,by decide,.ite_true incoming zero (.assign val)⟩
  have nverts : (p.view .vertex).items.length = m+1 := by rw [p.vertex_items,List.length_map,names.vertices]
  have nedges : (p.view .edge).items.length = k := by rw [p.edge_items,List.length_map,names.edges]
  have evalCount (kind : LookupKind) (b : State)
      (arrs : b.arrs = u.arrs) (key : b.regs 640 = p.component.val) (len : b.regs 652 = p.boundary.length) :
      (countExpr kind).eval w b = some ((p.view kind).items.length) := by
    let d := p.view kind
    have total : d.items.length = d.bucket.length+p.boundary.length := by simp [LookupView.items,d,PieceLookup.view]
    have fits : d.items.length < 2^w := by
      cases kind
      · change (p.view .vertex).items.length < 2^w
        rw [nverts]; omega
      · change (p.view .edge).items.length < 2^w
        rw [nedges]; omega
    rw [countExpr, ← show d.items.length = (p.view kind).items.length from rfl,total]
    exact LookupEval.add (eval_read (LookupEval.reg key componentFit) (by
      rw [arrs,parent.1 kind.counts (by cases kind <;> decide)]; exact d.count)
      (by omega)) (LookupEval.reg len (by omega)) (by omega)
  let b := a.setReg 650 (m+1)
  let c := b.setReg 651 k
  let t := c.setReg 653 k
  have putV : Exec w (.assign 650 (countExpr .vertex)) a b 5 := .assign
    (nverts ▸ evalCount .vertex a rfl component (by simp [a]))
  have putE : Exec w (.assign 651 (countExpr .edge)) b c 5 := .assign
    (nedges ▸ evalCount .edge b rfl component (by simp [b,a]))
  have sentinel : Exec w (.assign 653 (.reg 651)) c t 2 := .assign (LookupEval.reg (by simp [c]) (by omega))
  obtain ⟨q,bound,loaded⟩ := atA
  refine ⟨t,q+(5+(5+2)),loaded.seq (putV.seq (putE.seq sentinel)),by omega,rfl,component,
    by simp [t,c,b],by simp [t,c],by simp [t],?_⟩
  intro j out
  have ne (v : ℕ) (lo : 650 ≤ v) (hi : v ≤ 653) : j ≠ v := by omega
  simp [t,c,b,a,ne 650 le_rfl (by decide),ne 651 (by decide) (by decide),
    ne 652 (by decide) (by decide),ne 653 (by decide) le_rfl]

end DFlat.Ram.Peel
