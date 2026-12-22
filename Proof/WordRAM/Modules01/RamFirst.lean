import RamDegrees

/-! Construct a representative outgoing dart for each vertex from the
two endpoint arrays. Vertices are indexed by their original numbers. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation

namespace First

variable {n m f w : ℕ} {s : State} {R : Rotation n m f}

/-- Each entry in array 224 is the code of a dart with the indicated tail. -/
def Stored (s : State) (R : Rotation n m f) : Prop :=
  ∀ x, ∃ d : Plane.Dart m, R.tail d = x ∧ (s.arrs 224)[x.val]? = some (idx d)

def writeDart (b : Bool) : Cmd :=
  .write 224 (.read (if b then 37 else 36) (.reg 131))
    (.op .add (.op .mul (.const 2) (.reg 131)) (.const b.toNat))

def scanEdge : Cmd := .seq (writeDart false) (writeDart true)

def init : Cmd :=
  .seq (.alloc 224 (.reg 30))
    (.seq (.assign 131 (.const 0)) (forUp 131 (.reg 37) scanEdge))

/-- After scanning the first k dart codes, every encountered tail has a
representative among those darts. -/
private def Prefix (R : Rotation n m f) (k : ℕ) (s : State) : Prop :=
  ∀ x, (∃ d : Plane.Dart m, idx d < k ∧ R.tail d = x) →
    ∃ d : Plane.Dart m, idx d < k ∧ R.tail d = x ∧ (s.arrs 224)[x.val]? = some (idx d)

private theorem write_spec (d : Plane.Dart m)
    (cursor : s.regs 131 = d.1.val) (ends : Endpoints s R)
    (len : (s.arrs 224).length = n+1) (seen : Prefix R (idx d) s)
    (vn : n+1 < 2^w) (fit : 2*m < 2^w) :
    ∃ t, Exec w (writeDart d.2) s t 8 ∧ Prefix R (idx d+1) t ∧
      Endpoints t R ∧ t.regs 131 = d.1.val ∧ (t.arrs 224).length = n+1 := by
  have addr := Add.bound d
  have bit := Bool.toNat_le d.2
  have index : (Expr.reg 131).eval w s = some d.1.val := by
    simp [cursor,show d.1.val < 2^w by have := d.1.isLt; omega]
  have tail := eval_read index (ends.2 d) ((R.tail d).isLt.trans vn)
  have twice : (Expr.op .mul (.const 2) (.reg 131)).eval w s = some (2*d.1.val) := by
    rw [eval_op (eval_const (show 2 < 2^w by have := d.1.isLt; omega)) index]
    simp [BinOp.eval,BinOp.raw,checkWord_of_lt (show 2*d.1.val < 2^w by
      have h : 2*d.1.val ≤ idx d := by unfold idx; omega
      omega)]
  have code : (Expr.op .add (.op .mul (.const 2) (.reg 131)) (.const d.2.toNat)).eval w s =
      some (idx d) :=
    (eval_op twice (eval_const (show d.2.toNat < 2^w by have := d.1.isLt; omega))).trans
      (binop_add (show 2*d.1.val+d.2.toNat < 2^w by exact addr.trans fit))
  have room : (R.tail d).val < (s.arrs 224).length := by rw [len]; exact (R.tail d).isLt
  let t := s.writeArr 224 (R.tail d).val (idx d)
  refine ⟨t,Exec.write tail code room,?_,⟨ends.1,?_⟩,cursor,by simpa [t]⟩
  · rintro x ⟨a,lt,atX⟩
    by_cases eq : R.tail d = x
    · refine ⟨d,by omega,eq,?_⟩
      rw [← eq,show t.arrs 224 = (s.arrs 224).set (R.tail d).val (idx d) from
        State.writeArr_arrs_self _ _ _ _,List.getElem?_set_self room]
    · have lt' : idx a < idx d := by
        apply Nat.lt_of_le_of_ne (by omega)
        intro h
        exact eq ((congrArg R.tail (Add.code_injective h)).symm.trans atX)
      obtain ⟨u,hu,atU,stored⟩ := seen x ⟨a,lt',atX⟩
      refine ⟨u,by omega,atU,?_⟩
      rw [show t.arrs 224 = (s.arrs 224).set (R.tail d).val (idx d) from
        State.writeArr_arrs_self _ _ _ _,List.getElem?_set_ne (fun e => eq (Fin.ext e))]
      exact stored
  · intro a
    rw [show t.arrs (if a.2 then 37 else 36) = s.arrs (if a.2 then 37 else 36) from
      State.writeArr_arrs_ne _ _ _ (by split <;> decide)]
    exact ends.2 a

private theorem scan_spec (i : Fin m) (vn : n+1 < 2^w) (fit : 2*m < 2^w)
    (cursor : s.regs 131 = i.val) (ends : Endpoints s R)
    (len : (s.arrs 224).length = n+1) (seen : Prefix R (2*i.val) s) :
    ∃ t, Exec w scanEdge s t 16 ∧ Prefix R (2*(i.val+1)) t ∧
      Endpoints t R ∧ t.regs 131 = i.val ∧ (t.arrs 224).length = n+1 := by
  obtain ⟨u,run,p,en,atI,l⟩ := write_spec (i,false) cursor ends len
    (by simpa [idx] using seen) vn fit
  obtain ⟨t,run',q,en',atI',l'⟩ := write_spec (i,true) atI en l
    (by simpa [idx] using p) vn fit
  have codes : idx (i,true) + 1 = 2*(i.val+1) := by simp [idx]; omega
  exact ⟨t,run.seq run',codes ▸ q,en',atI',l'⟩

private theorem run (size : s.regs 30 = n+1) (ends : Endpoints s R)
    (vn : n+1 < 2^w) (fit : 2*m < 2^w) :
    ∃ t k, Exec w init s t k ∧ k ≤ n+1+23*m+6 ∧
      (t.arrs 224).length = n+1 ∧ Prefix R (2*m) t := by
  have sizeEv : (Expr.reg 30).eval w s = some (n+1) := by simp [size,vn]
  let u := s.setArr 224 (List.replicate (n+1) 0)
  have alloc := Exec.alloc (a := 224) sizeEv
  have boot := exec_setc (s := u) (dst := 131) (show 0 < 2^w by omega)
  let I := fun i (t : State) => t.regs 131 = i ∧ Endpoints t R ∧
    (t.arrs 224).length = n+1 ∧ Prefix R (2*i) t
  have zero : I 0 (u.setReg 131 0) := by
    refine ⟨rfl,⟨ends.1,?_⟩,by simp [u],?_⟩
    · intro d
      rw [State.setReg_arrs,State.setArr_arrs_ne _ _
        (show (if d.2 then 37 else 36 : ℕ) ≠ 224 by split <;> decide)]
      exact ends.2 d
    · rintro x ⟨a,h,_⟩
      omega
  have test (i) (_ : i ≤ m) (t : State) (h : I i t) :
      t.regs 131 = i ∧ (Expr.reg 37).eval w t = some m :=
    ⟨h.1,by simp [h.2.1.1,show m < 2^w by omega]⟩
  have step : ∀ i < m, ⦃I i⦄[w] scanEdge
      ⦃fun t => I (i+1) (t.setReg 131 (i+1)) ∧ t.regs 131 = i⦄ ≤ fun _ => 16 := by
    rintro i hi t ⟨atI,en,len,p⟩
    obtain ⟨z,stepRun,q,ends',atI',len'⟩ := scan_spec ⟨i,hi⟩ vn fit atI en len p
    exact ⟨z,16,stepRun,le_rfl,⟨rfl,⟨ends'.1,ends'.2⟩,len',q⟩,atI'⟩
  obtain ⟨t,k,loop,cost,_,_,len,ok⟩ :=
    Triple.forUp_const I m 16 (by omega) (by omega) test step _ zero
  change k ≤ 3 + m*23 at cost
  exact ⟨t,_,alloc.seq (boot.seq loop),by change 1+(n+1)+(2+k) ≤ _; omega,len,ok⟩

end First

/-- Initialize outgoing-dart representatives from the triangulation solver's
input. The scan runs once over the edges and modifies only array 224 and
scratch register 131. -/
theorem ram_first {n m f w : ℕ} {s : State} {R : Rotation n m f}
    (size : s.regs 30 = n+1) (ends : Endpoints s R) (arr : Arrays s R) (deg : Degrees s R)
    (tri : R.Triangulated) (width : wordSize 2 (n+1) ≤ w) :
    ∃ t k, Exec w First.init s t k ∧ k ≤ 70*(n+1) ∧
      (t.arrs 224).length = n+1 ∧ First.Stored t R ∧
      t.regs 30 = n+1 ∧ Endpoints t R ∧ Arrays t R ∧ Degrees t R ∧
      (∀ j : ℕ, j ≠ 224 → t.arrs j = s.arrs j) ∧
      ∀ j : ℕ, j ≠ 131 → t.regs j = s.regs j := by
  have edges := tri.euler
  rw [tri.handshaking] at edges
  have fit := Reserve.fit width
  obtain ⟨t,k,run,cost,len,seen⟩ := First.run (w := w) size ends (by omega) (by omega)
  have keepArr (j : ℕ) (ne : j ≠ 224) : t.arrs j = s.arrs j := by
    apply run.arrs_eq_of_not_mem_writtenArrs
    rw [show First.init.writtenArrs = {224} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)
  have keepReg (j : ℕ) (ne : j ≠ 131) : t.regs j = s.regs j := by
    apply run.regs_eq_of_not_mem_writtenRegs
    rw [show First.init.writtenRegs = {131} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)
  refine ⟨t,k,run,by omega,len,?_,(keepReg _ (by decide)).trans size,
    ⟨(keepReg _ (by decide)).trans ends.1,?_⟩,?_,?_,keepArr,keepReg⟩
  · intro x
    have degree : 3 ≤ (tri.graph.nb x).length := tri.localTriangles.minDeg x
    obtain ⟨y,mem⟩ := List.exists_mem_of_ne_nil (l := tri.graph.nb x)
      (by intro nil; simp [nil] at degree)
    obtain ⟨d,atX,_⟩ := (tri.adjacency x y).mp mem
    obtain ⟨a,_,tail,stored⟩ := seen x ⟨d,Add.bound d,atX⟩
    exact ⟨a,tail,stored⟩
  · intro d
    rw [keepArr _ (show (if d.2 then 37 else 36 : ℕ) ≠ 224 by split <;> decide)]
    exact ends.2 d
  · unfold Arrays
    rw [keepArr 220 (by decide),keepArr 221 (by decide)]
    exact arr
  · unfold Degrees
    rw [keepArr 223 (by decide)]
    exact deg

#print axioms ram_first

end DFlat.Ram.Physical
