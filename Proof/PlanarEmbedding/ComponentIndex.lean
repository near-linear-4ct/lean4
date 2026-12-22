module

public import Packed

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def reset : Cmd :=
  .seq (.assign 90 (.const 0)) (.seq (.assign 91 (.const 0))
    (.seq (.assign 92 (.const 0)) (.assign 93 (.const 0))))

def increment := Expr.op .add (.const 3)
    (.op .add (.read 301 (.reg 90)) (.read 302 (.reg 90)))

def catalogBody : Cmd :=
  .ite (.read 301 (.reg 90))
    (.seq (.write 305 (.reg 91) (.reg 90))
    (.seq (.write 306 (.reg 90) (.reg 91))
    (.seq (.write 307 (.reg 90) (.reg 92))
    (.seq (.write 308 (.reg 90) (.reg 93))
    (.seq (.write 309 (.reg 91) (.reg 93))
    (.seq (.assign 91 (.op .add (.reg 91) (.const 1)))
    (.seq (.assign 92 (.op .add (.reg 92) (.read 301 (.reg 90))))
          (.assign 93 (.op .add (.reg 93) increment))))))))) .skip

def catalogProgram : Cmd :=
  .seq (.alloc 305 header) (.seq (.alloc 306 header) (.seq (.alloc 307 header)
    (.seq (.alloc 308 header) (.seq (.alloc 309 header)
    (.seq reset (forUp 90 header catalogBody))))))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Rows n} {R : Fin n → Fin n}
  {u a t : State} {w : ℕ} {k : ℕ}

structure Catalog (R : Fin n → Fin n) (r : Rows n) (k : ℕ) (a : State) : Prop where
  num : a.regs 91 = idOf R k
  pos : a.regs 92 = base R k
  dest : a.regs 93 = start R r k
  sizes : ∀ j : ℕ, 305 ≤ j → j ≤ 309 → (a.arrs j).length = n
  atKey : ∀ b : Fin n, b.val < k → size R b ≠ 0 →
    (a.arrs 305)[idOf R b.val]? = some b.val ∧
    (a.arrs 306)[b.val]? = some (idOf R b.val) ∧
    (a.arrs 307)[b.val]? = some (base R b.val) ∧
    (a.arrs 308)[b.val]? = some (start R r b.val) ∧
    (a.arrs 309)[idOf R b.val]? = some (start R r b.val)

def sameRows (u v : State) := ∀ i : ℕ, i < 305 → u.arrs i = v.arrs i

theorem RowsState.equal (p : RowsState G r R n a) (same : sameRows u a) :
    RowsState G r R n u := by
  have inp := same inArr (by decide)
  have l := same 300 (by decide)
  have c := same 301 (by decide)
  have v := same 302 (by decide)
  have i := same 303 (by decide)
  have o := same 304 (by decide)
  refine ⟨inp.trans p.input,⟨by rw [l];exact p.label.atLabel,p.label.fixed,p.label.component⟩,
    by rw [c];exact p.cSize,by rw [v];exact p.vSize,by rw [i];exact p.iSize,
    by rw [o];exact p.oSize,?_,?_,?_,?_⟩
  · rw [c];exact p.countAt
  · rw [v];exact p.volAt
  · rw [i];exact p.localId
  · rw [o];exact p.localStart

theorem catalog_step (room : Room w r) (rows : RowsState G r R n a)
    (v : Fin n) (cat : Catalog R r v.val a) (pos : a.regs 90 = v.val) :
    ∃ u t, Exec w catalogBody a u t ∧ t ≤ 38 ∧ sameRows u a ∧
      u.regs 90 = v.val ∧ Catalog R r (v.val+1) (u.setReg 90 (v.val+1)) := by
  have hw := room.large
  have small := count_bound R n v
  change size R v ≤ n at small
  have current : (Expr.reg 90).eval w a = some v.val := by simp [pos,show v.val < 2^w by omega]
  have q : (Expr.read 301 (.reg 90)).eval w a = some (size R v) :=
    eval_read current (rows.countAt v) (by omega)
  have a1 : base R (v.val+1) = base R v.val + size R v := prefix_step _ _
  have a2 : idOf R (v.val+1) = idOf R v.val + bits R v := prefix_step _ _
  have a3 : start R r (v.val+1) = start R r v.val + (block R r v).length := prefix_step _ _
  by_cases empty : size R v = 0
  · rw [empty] at q
    rw [empty,Nat.add_zero] at a1
    simp [bits,empty] at a2
    simp [block,empty] at a3
    refine ⟨_,_,Exec.ite_false q (.skip _),by decide,fun _ _ => rfl,pos,
      by simp [cat.num,a2],by simp [cat.pos,a1],by simp [cat.dest,a3],cat.sizes,?_⟩
    intro b h ne
    exact cat.atKey b (by
      have diff : b.val ≠ v.val := fun e => ne (by rw [Fin.ext e,empty])
      omega) ne
  have ix := Nat.lt_of_lt_of_le (id_lt R v empty) (id_bound R (Nat.le_refl _))
  simp [bits,empty] at a2
  have lim : base R (v.val+1) ≤ n := Nat.le_trans (mono _ v.isLt) (base_total _).le
  have endLim : start R r (v.val+1) ≤ 4*n+(entries r).length := start_bound _ _ v.isLt
  have se := block_length R r empty
  rw [se] at a3
  let i := idOf R v.val
  let j := base R v.val
  let first := start R r v.val
  have ci : (Expr.reg 91).eval w a = some i := by simp [cat.num,i,show idOf R v.val < 2^w by omega]
  have cj : (Expr.reg 92).eval w a = some j := by simp [cat.pos,j,show base R v.val < 2^w by omega]
  have cf : (Expr.reg 93).eval w a = some first := by simp [cat.dest,first,show start R r v.val < 2^w by omega]
  let s₁ := a.writeArr 305 i v.val
  let s₂ := s₁.writeArr 306 v.val i
  let s₃ := s₂.writeArr 307 v.val j
  let s₄ := s₃.writeArr 308 v.val first
  let s₅ := s₄.writeArr 309 i first
  have atI (s : State) (h : s.regs = a.regs) : (Expr.reg 91).eval w s = some i := by
    rw [Expr.eval,h];exact ci
  have atV (s : State) (h : s.regs = a.regs) : (Expr.reg 90).eval w s = some v.val := by
    rw [Expr.eval,h];exact current
  have w1 := Exec.write (a := 305) ci current (by rw [cat.sizes _ (by decide) (by decide)]; exact ix)
  have w2 := Exec.write (a := 306) (atV s₁ rfl) (atI s₁ rfl)
    (by change v.val < (a.arrs 306).length;rw [cat.sizes _ (by decide) (by decide)];exact v.isLt)
  have w3 := Exec.write (a := 307) (atV s₂ rfl) (show (Expr.reg 92).eval w s₂ = some j from cj)
    (by change v.val < (a.arrs 307).length;rw [cat.sizes _ (by decide) (by decide)];exact v.isLt)
  have w4 := Exec.write (a := 308) (atV s₃ rfl) (show (Expr.reg 93).eval w s₃ = some first from cf)
    (by change v.val < (a.arrs 308).length;rw [cat.sizes _ (by decide) (by decide)];exact v.isLt)
  have w5 := Exec.write (a := 309) (atI s₄ rfl) (show (Expr.reg 93).eval w s₄ = some first from cf)
    (by change i < (a.arrs 309).length;rw [cat.sizes _ (by decide) (by decide)];exact ix)
  let s₆ := s₅.setReg 91 (i+1)
  let s₇ := s₆.setReg 92 (j+size R v)
  let s₈ := s₇.setReg 93 (first + (3 + (size R v + degreeSum R r n v)))
  have w6 := Exec.assign (r := 91) ((eval_op (atI s₅ rfl) (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (by unfold i;omega)))
  have w7 := Exec.assign (r := 92) ((eval_op
    (show (Expr.reg 92).eval w s₆ = some j from cj)
    (show (Expr.read 301 (.reg 90)).eval w s₆ = some (size R v) from q)).trans
    (binop_add (by unfold j;omega)))
  have e : (Expr.read 302 (.reg 90)).eval w s₇ = some (degreeSum R r n v) :=
    eval_read (show (Expr.reg 90).eval w s₇ = some v.val from current) (rows.volAt v) (by omega)
  have inc : increment.eval w s₇ = some (3+(size R v+degreeSum R r n v)) :=
    (eval_op (eval_const (show 3 < 2^w by omega))
      ((eval_op (show (Expr.read 301 (.reg 90)).eval w s₇ = some (size R v) from q) e).trans
        (binop_add (by omega)))).trans (binop_add (by omega))
  have w8 := Exec.assign (r := 93) ((eval_op (show (Expr.reg 93).eval w s₇ = some first from cf) inc).trans
    (binop_add (by unfold first;omega)))
  have ex : Exec w catalogBody a s₈ 36 := Exec.ite_true q empty
    (w1.seq (w2.seq (w3.seq (w4.seq (w5.seq (w6.seq (w7.seq w8)))))))
  refine ⟨s₈,_,ex,by decide,?_,pos,?_,?_,?_,?_,?_⟩
  · intro k hk
    apply ex.arrs_eq_of_not_mem_writtenArrs
    have sub : catalogBody.writtenArrs ⊆ {305,306,307,308,309} := by decide
    intro m
    have := sub m
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl|rfl|rfl|rfl|rfl <;> contradiction
  · exact a2.symm
  · exact a1.symm
  · change first + _ = _
    unfold first
    omega
  · intro k lo hi
    have r (k) : (s₈.arrs k).length = (a.arrs k).length := by
      simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,State.writeArr,State.setArr,Function.update_apply]
      split_ifs <;> simp_all only [List.length_set]
    exact (r k).trans (cat.sizes k lo hi)
  · intro b hb non
    by_cases eq : b = v
    · subst b
      simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,i,j,first,ix,cat.sizes 305 (by decide) (by decide),
        cat.sizes 306 (by decide) (by decide),cat.sizes 307 (by decide) (by decide),
        cat.sizes 308 (by decide) (by decide),cat.sizes 309 (by decide) (by decide)]
    · have diff : v.val ≠ b.val := fun e => eq (Fin.ext e.symm)
      have distinct : i ≠ idOf R b.val := fun e => eq (id_inj R empty non e).symm
      simp only [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,State.setReg_arrs]
      simpa [List.getElem?_set_ne diff,List.getElem?_set_ne distinct] using
        cat.atKey b (by omega) non

theorem catalog_spec (room : Room w r) (state : RowsState G r R n a) :
    ∃ t k, Exec w catalogProgram a t k ∧ k ≤ 51*n+22 ∧ RowsState G r R n t ∧ Catalog R r n t := by
  have := room.large
  let I := fun i (u : State) => RowsState G r R n u ∧ Catalog R r i u ∧ u.regs 90 = i
  have step : ∀ i < n,
      ⦃I i⦄[w] catalogBody ⦃fun s => I (i+1) (s.setReg 90 (i+1)) ∧ s.regs 90 = i⦄ ≤ fun _ => 38 := by
    rintro i hi s ⟨st,cat,atV⟩
    obtain ⟨u,k,ex,tm,mem,reg,p⟩ := catalog_step room st ⟨i,hi⟩ cat atV
    exact ⟨_,_,ex,tm,⟨st.equal mem,p,rfl⟩,reg⟩
  have loop := Triple.forUp_const I n 38 (hi := header) (by omega : 1 < 2^w)
    (by omega) (fun _ _ _ p => ⟨p.2.2,readN room p.1.input⟩) step
  let zeros := List.replicate n 0
  let b := a.setArr 305 zeros
  let c := b.setArr 306 zeros
  let d := c.setArr 307 zeros
  let e := d.setArr 308 zeros
  let f := e.setArr 309 zeros
  let t := (((f.setReg 90 0).setReg 91 0).setReg 92 0).setReg 93 0
  have x1 := Exec.alloc (a := 305) (readN room state.input)
  have x2 := Exec.alloc (a := 306) (readN (a := b) room state.input)
  have x3 := Exec.alloc (a := 307) (readN (a := c) room state.input)
  have x4 := Exec.alloc (a := 308) (readN (a := d) room state.input)
  have x5 := Exec.alloc (a := 309) (readN (a := e) room state.input)
  have x6 : Exec w reset f t 8 := (exec_setc (by omega)).seq
      ((exec_setc (by omega)).seq ((exec_setc (by omega)).seq (exec_setc (by omega))))
  have initRun := x1.seq (x2.seq (x3.seq (x4.seq (x5.seq x6))))
  have same : sameRows t a := by
    intro j hj
    apply initRun.arrs_eq_of_not_mem_writtenArrs
    intro h
    simp only [Cmd.writtenArrs,reset,Finset.mem_union,Finset.mem_singleton,
      Finset.notMem_empty,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> contradiction
  have init : I 0 t := by
    refine ⟨state.equal same,⟨rfl,rfl,rfl,?_,by simp⟩,rfl⟩
    intro j lo hi
    have cases : j = 305 ∨ j = 306 ∨ j = 307 ∨ j = 308 ∨ j = 309 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [t,f,e,d,c,b,zeros]
  obtain ⟨u,k,ex,tm,p,cat,_⟩ := loop _ init
  change k ≤ 2+2+n*(2+6+38) at tm
  exact ⟨_,_,x1.seq (x2.seq (x3.seq (x4.seq (x5.seq (x6.seq ex))))),
    by rw [show header.cost = 2 from rfl];omega,p,cat⟩

end DFlat.Ram.Parts
