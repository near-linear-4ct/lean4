import RamPaletteSelect
import RamRingStart

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Physical

private def boundaryAddress : Expr := .op .add (.op .mul (.const 5) (.reg 689)) (.reg 673)
private def boundaryWord (out : Arr) : Cmd :=
  .seq (.assign 662 (.read 601 boundaryAddress))
    (.seq (readTailAt 36 37 662 665) (.write 693 (.reg 673) (.read out (.reg 665))))

def readBoundaryColors (out : Arr) : Cmd :=
  .seq (.assign 676 (.read 600 (.reg 689))) (.seq (.alloc 693 (.reg 676))
    (.seq (.assign 673 (.const 0)) (forUp 673 (.reg 676) (boundaryWord out))))

variable {n e f w M : ℕ} {G : Rotation n e f} {s : State} {out : Arr}

private theorem ram_boundary_word (ring : List (Plane.Dart e)) (i : Fin M) (j : Fin ring.length)
    (ends : Endpoints s G) (ringAt : s.regs 689 = i.val) (cursor : s.regs 673 = j.val)
    (read : (s.arrs 601)[5*i.val+j.val]? = some (idx (ring.get j)))
    (capacity : (s.arrs 693).length = ring.length) (paint : Fin (n+1) → Fin 4)
    (colorAt : (s.arrs out)[(G.tail (ring.get j)).val]? = some (paint (G.tail (ring.get j))).val)
    (fit : n+1+2*e+5*M+ring.length+30 < 2^w) :
    ∃ t time, Exec w (boundaryWord out) s t time ∧ time ≤ 22 ∧
      t.arrs 693 = (s.arrs 693).set j.val (paint (G.tail (ring.get j))).val ∧
      (∀ a : Arr, a ≠ 693 → t.arrs a = s.arrs a) ∧
      ∀ k : ℕ, k ≠ 662 → k ≠ 665 → t.regs k = s.regs k := by
  let a := ring.get j
  let u := s.setReg 662 (idx a)
  let v := u.setReg 665 (G.tail a).val
  let t := v.writeArr 693 j.val (paint (G.tail a)).val
  have addr : boundaryAddress.eval w s = some (5*i.val+j.val) := LookupEval.add
    (LookupEval.mul (eval_const (by omega)) (LookupEval.reg ringAt (i.isLt.trans (by omega)))
      (by have := i.isLt; omega)) (LookupEval.reg cursor (j.isLt.trans (by omega)))
    (by have := i.isLt; have := j.isLt; omega)
  have fetch : Exec w (.assign 662 (.read 601 boundaryAddress)) s u 7 := .assign
    (eval_read addr read ((Add.bound a).trans (by omega)))
  have tail := read_tail_at (w:=w) (src:=662) (dst:=665) (by omega) (show u.regs 662 = idx a by simp [u])
    (ends.2 a)
  have paintFit := (paint (G.tail a)).isLt.trans (show 4 < 2^w by omega)
  have write : Exec w (.write 693 (.reg 673) (.read out (.reg 665))) v t 4 := .write
    (LookupEval.reg cursor (j.isLt.trans (by omega)))
    (eval_read (LookupEval.reg (show v.regs 665 = (G.tail a).val by simp [v])
      ((G.tail a).isLt.trans (by omega))) colorAt paintFit)
    (capacity.symm ▸ j.isLt)
  exact ⟨t,19,fetch.seq (tail.seq write),by decide,by simp [t,v,u,a],fun a h => by simp [t,v,u,h],
    fun j n662 n665 => by simp [t,v,u,n662,n665]⟩

theorem ram_read_boundary_colors (ring : List (Plane.Dart e)) (i : Fin M)
    (ends : Endpoints s G) (ringAt : s.regs 689 = i.val) (lengthAt : (s.arrs 600)[i.val]? = some ring.length)
    (dartAt : ∀ j : Fin ring.length, (s.arrs 601)[5*i.val+j.val]? = some (idx (ring.get j)))
    (paint : Fin (n+1) → Fin 4)
    (colorAt : ∀ j : Fin ring.length, (s.arrs out)[(G.tail (ring.get j)).val]? = some (paint (G.tail (ring.get j))).val)
    (fresh : out ≠ 693) (short : ring.length ≤ 5) (fit : n+1+2*e+5*M+40 < 2^w) :
    ∃ t time, Exec w (readBoundaryColors out) s t time ∧ time ≤ 165 ∧ t.regs 676 = ring.length ∧
      (∀ j : Fin ring.length, (t.arrs 693)[j.val]? = some (paint (G.tail (ring.get j))).val) ∧
      (∀ a : Arr, a ≠ 693 → t.arrs a = s.arrs a) ∧
      ∀ j : ℕ, j ≠ 662 → j ≠ 665 → j ≠ 673 → j ≠ 676 → t.regs j = s.regs j := by
  let a := s.setReg 676 ring.length
  let b := a.setArr 693 (List.replicate ring.length 0)
  let c := b.setReg 673 0
  let I (p : ℕ) (u : State) :=
    u.regs 673 = p ∧ u.regs 676 = ring.length ∧ u.regs 689 = i.val ∧ Endpoints u G ∧
    (u.arrs 693).length = ring.length ∧ (∀ a : Arr, a ≠ 693 → u.arrs a = s.arrs a) ∧
    ∀ j : Fin ring.length, j.val < p → (u.arrs 693)[j.val]? = some (paint (G.tail (ring.get j))).val
  have start : I 0 c := by
    refine ⟨by simp [c],by simp [c,b,a],by simpa [c,b,a] using ringAt,⟨?_,?_⟩,by simp [c,b],?_,?_⟩
    · simpa [c,b,a] using ends.1
    · intro d
      cases sign : d.2 <;> simpa [c,b,a,sign] using ends.2 d
    · intro j ne; simp [c,b,a,ne]
    · intro j h; omega
  have word : ring.length < 2^w := by omega
  have check (p : ℕ) (_ : p ≤ ring.length) (u : State) (h : I p u) :
      u.regs 673 = p ∧ (Expr.reg 676).eval w u = some ring.length :=
    ⟨h.1,LookupEval.reg h.2.1 word⟩
  have step : ∀ p < ring.length, ⦃I p⦄[w] (boundaryWord out)
      ⦃fun t => I (p+1) (t.setReg 673 (p+1)) ∧ t.regs 673 = p⦄ ≤ fun _ => 22 := by
    rintro p hp u ⟨pos,len,id,endsU,cap,old,done⟩
    let j : Fin ring.length := ⟨p,hp⟩
    obtain ⟨t,time,run,tm,put,arrs,regs⟩ := ram_boundary_word (w:=w) ring i j endsU id pos
      (by rw [old 601 (by decide)]; exact dartAt j) cap paint
      (by rw [old out fresh]; exact colorAt j) (by omega)
    refine ⟨t,time,run,tm,⟨by simp,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩,(regs 673 (by decide) (by decide)).trans pos⟩
    · simpa using (regs 676 (by decide) (by decide)).trans len
    · simpa using (regs 689 (by decide) (by decide)).trans id
    · simpa using (regs 37 (by decide) (by decide)).trans endsU.1
    · intro d
      rw [State.setReg_arrs,arrs _ (by cases d.2 <;> decide)]
      exact endsU.2 d
    · rw [State.setReg_arrs,put,List.length_set,cap]
    · intro j h; exact (arrs j h).trans (old j h)
    · intro j hj
      rw [State.setReg_arrs,put]
      by_cases older : j.val < p
      · rw [List.getElem?_set_ne (Nat.ne_of_gt older)]
        exact done j older
      · have equal : j.val = p := by omega
        have eq : j = (⟨p,hp⟩ : Fin ring.length) := Fin.ext equal
        subst j
        exact List.getElem?_set_self (cap.symm ▸ hp)
  obtain ⟨t,time,loop,tm,_,len,_,_,_,arrs,done⟩ := Triple.forUp_const I ring.length 22 (by omega) word check step _ start
  have prep : Exec w (.assign 676 (.read 600 (.reg 689))) s a 3 :=
    .assign (eval_read (LookupEval.reg ringAt (i.isLt.trans (by omega))) lengthAt word)
  have alloc : Exec w (.alloc 693 (.reg 676)) a b (1+ring.length) :=
    .alloc (LookupEval.reg (by simp [a]) word)
  have seed : Exec w (.assign 673 (.const 0)) b c 2 := exec_setc (by omega)
  have run : Exec w (readBoundaryColors out) s t (3+((1+ring.length)+(2+time))) :=
    prep.seq (alloc.seq (seed.seq loop))
  change time ≤ 3+ring.length*29 at tm
  refine ⟨t,_,run,by omega,len,fun j => done j j.isLt,arrs,?_⟩
  intro j n662 n665 n673 n676
  apply run.regs_eq_of_not_mem_writtenRegs
  simp [readBoundaryColors,boundaryWord,readTailAt,forUp,n662,n665,n673,n676]

end DFlat.Ram.Peel
