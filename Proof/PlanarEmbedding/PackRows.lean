module

public import Addresses

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {v : Fin n} {w : ℕ} {a : State}

theorem Layout.set (h : Layout G r R a) {i j : ℕ} (ok : i < 91 ∨ 93 < i) :
    Layout G r R (a.setReg i j) := by
  refine h.change (fun _ _ => rfl) ?_ rfl rfl
  intro k l m
  simp [show k ≠ i by omega]

theorem Layout.write (h : Layout G r R a) {i j : ℕ} :
    Layout G r R (a.writeArr 311 i j) := by
  refine h.change ?_ (fun _ _ _ => rfl) (by simp) (by simp)
  exact fun k hk => State.writeArr_arrs_ne _ _ _ (Nat.ne_of_lt (Nat.lt_trans hk (by decide : 310 < 311)))

theorem Layout.reverseWrite (h : Layout G r R a) {i j : ℕ} :
    Layout G r R (a.writeArr 310 i j) := by
  refine h.change ?_ (fun _ _ _ => rfl) (by simp) (by simp)
  exact fun k hk => State.writeArr_arrs_ne _ _ _ (Nat.ne_of_lt hk)

private theorem header_spec (room : Room w r) (h : Layout G r R a) (cur : a.regs 90 = v.val) :
    ∃ u cost, Exec w writeHeader a u cost ∧ cost ≤ 70 ∧ Layout G r R u ∧
      u.regs 90 = v.val ∧ Preserves (inverse R) (a.arrs 310) (u.arrs 310) ∧
      Preserves (packed R r) (a.arrs 311) (u.arrs 311) ∧
      Matches (inverse R) (u.arrs 310) (position R v) ∧ Headers R r v (u.arrs 311) := by
  have := room.large
  let b := R v
  have lim := degree_bound R r n (R v)
  obtain ⟨h0,h1,h2,h3⟩ := header_cells R r v
  obtain ⟨le,old,iv⟩ := put h.vi (inverse_at R v)
  have addr := (vertexCells room h cur).1
  have ex := Exec.write (a := 310) addr (show (Expr.reg 90).eval w a = some v.val by
    simp [cur,show v.val < 2^w by omega]) le
  let z := a.writeArr 310 (position R v) v.val
  have layout : Layout G r R z := h.reverseWrite
  obtain ⟨l0,o0,m0⟩ := put layout.payload h0
  have e0 := vertexCells room layout cur
  have w0 := Exec.write (a := 311) e0.2.1 e0.2.2.1 l0
  let s₁ := z.writeArr 311 (shift R r b 0) (size R b)
  have p1 : Layout G r R s₁ := layout.write
  obtain ⟨l1,o1,m1⟩ := put p1.payload h1
  have e1 := vertexCells room p1 cur
  have idx1 := (eval_op (bop := .add) e1.2.1 (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (address_fits room h1))
  have val1 : (Expr.op .div vol (.const 2)).eval w s₁ = some (degreeSum R r n b/2) := by
    rw [eval_op e1.2.2.2.1 (eval_const (show 2 < 2^w by omega))]
    simp [b,BinOp.raw,BinOp.eval,show degreeSum R r n (R v) / 2 < 2^w by omega]
  have w1 := Exec.write (a := 311) idx1 val1 l1
  let s₂ := s₁.writeArr 311 (shift R r b 1) (degreeSum R r n b/2)
  have p2 : Layout G r R s₂ := p1.write
  obtain ⟨l2,o2,m2⟩ := put p2.payload h2
  obtain ⟨_,_,_,_,off,sz,_⟩ := vertexCells room p2 cur
  have w2 := Exec.write (a := 311) off sz l2
  let s₃ := s₂.writeArr 311 (shift R r b (index R v+2)) (localOffset R r v)
  have p3 : Layout G r R s₃ := p2.write
  obtain ⟨l3,o3,m3⟩ := put p3.payload h3
  obtain ⟨_,_,_,vol,_,_,last⟩ := vertexCells room p3 cur
  have w3 := Exec.write (a := 311) last vol l3
  refine ⟨_,_,ex.seq (w0.seq (w1.seq (w2.seq w3))),by decide,p3.write,cur,old,
    o0.trans (o1.trans (o2.trans o3)),iv,?_,?_,?_,m3⟩
  · exact o3 _ (o2 _ (o1 _ m0))
  · exact o3 _ (o2 _ m1)
  · exact o3 _ m2

theorem vertex_spec (room : Room w r) (h : Layout G r R a) (adj : IsAdjListFamily G r)
    (cur : a.regs 90 = v.val) :
    ∃ u cost, Exec w writeVertex a u cost ∧ cost ≤ 80*(r v).length+90 ∧ Layout G r R u ∧
      u.regs 90 = v.val ∧ Preserves (inverse R) (a.arrs 310) (u.arrs 310) ∧
      Preserves (packed R r) (a.arrs 311) (u.arrs 311) ∧ Written R r v u := by
  have := room.large
  obtain ⟨s,k,run,tm,d,atV,inv,hold,invCell,heads⟩ := header_spec room h cur
  let I := fun i (u : State) => Layout G r R u ∧ u.regs 90 = v.val ∧ u.regs 94 = i ∧
    u.arrs 310 = s.arrs 310 ∧ Preserves (packed R r) (s.arrs 311) (u.arrs 311) ∧
    ∀ j < i, Matches (packed R r) (u.arrs 311) (address R r v j)
  have step : ∀ j < (r v).length,
      ⦃I j⦄[w] writeEntry ⦃fun u => I (j+1) (u.setReg 94 (j+1)) ∧ u.regs 94 = j⦄ ≤
        fun _ => 60 := by
    rintro j hj t ⟨layout,reg,index,eq,keep,written⟩
    obtain ⟨ia,ib⟩ := entry_eval room layout adj reg hj index
    obtain ⟨lt,p,cell⟩ := put layout.payload (entry_cell R r v hj)
    refine ⟨_,_,Exec.write (a := 311) ia ib lt,by change adjIndex.cost+readEntry.cost+1 ≤ 60;decide,
        ⟨layout.write.set (by decide),?_,rfl,?_,keep.trans p,?_⟩,index⟩
    · simp [reg]
    · simp [eq]
    · intro l hl
      by_cases same : l=j
      · subst l;exact cell
      · exact p _ (written _ (by omega))
  have bound := offset_le R r v
  have lim := degree_bound R r n (R v)
  have init : I 0 (s.setReg 94 0) := ⟨d.set (by decide),atV,rfl,rfl,fun _ p => p,by simp⟩
  have loop := Triple.forUp_const I (r v).length 60 (hi := degree) (show 1 < 2^w by omega)
    (by omega) (fun _ _ _ p => ⟨p.2.2.1,degree_eval room p.1 p.2.1⟩) step
  obtain ⟨u,t,go,time,p,reg,_,eq,pres,all⟩ := loop _ init
  refine ⟨_,_,run.seq ((exec_setc (by omega)).seq go),?_,p,reg,?_,hold.trans pres,
    ⟨?_,pres.headers heads,all⟩⟩
  · change t ≤ 9+2+(r v).length*(9+6+60) at time
    omega
  · rw [eq];exact inv
  · rw [eq];exact invCell

end DFlat.Ram.Parts
