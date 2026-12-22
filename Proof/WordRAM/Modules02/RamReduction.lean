import RamComplete

/-! Reduction of the original coloring problem to a machine taking
only the arrays of a triangulation. The contribution of the wrapper,
including small connected inputs, is bounded separately. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane

/-- Strong remaining obligation. No CSR, abstract graph, or embedding
witness is provided to the solver. Register 30 holds the number of
vertices, register 37 the edge count, and the four types of input tables
are those used by the triangulation program. -/
def TriangulationSolver : Prop :=
  ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧
    ∀ n m f, ∀ R : Rotation n m f, 4 ≤ n+1 → R.Triangulated →
      ∀ w, wordSize c (n+1) ≤ w → ∀ s : State, s.regs 30 = n+1 →
        Endpoints s R → Arrays s R → Degrees s R →
        ∃ t k, Exec w P s t k ∧ k ≤ C * fourColoringTimeScale (n+1) ∧
          ∃ paint : Fin (n+1) → Fin 4,
            t.arrs outArr = List.ofFn (fun i => (paint i).val) ∧
            Outside.Coloring R.H paint

/-- For equivalence, retain the original CSR and require correctness
on its edges. This statement permits any triangular completion of the
same vertex set; no ordering of the added edges is prescribed. -/
def OnAugmented (P : Cmd) (C c : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (x : List ℕ),
    Planar G → G.Connected → CSR G x → 4 ≤ n+1 →
    ∀ m f, ∀ R : Rotation n m f, R.Triangulated →
      (∀ i j, G.Adj i j → R.H i j) →
      ∀ w, wordSize c (n+1) ≤ w → ∀ s : State, s.arrs inArr = x →
        s.regs 30 = n+1 → Endpoints s R → Arrays s R → Degrees s R →
          ∃ t k, Exec w P s t k ∧ k ≤ C * fourColoringTimeScale (n+1) ∧ IsFourColoringOutput G (t.arrs outArr)

def AugmentedSolver : Prop :=
  ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧ OnAugmented P C c

theorem TriangulationSolver.augmented (h : TriangulationSolver) : AugmentedSolver := by
  obtain ⟨P,C,c,l,r,solve⟩ := h
  refine ⟨P,C,c,l,r,?_⟩
  intro n G x _ _ _ big m f R tri edges w width s _ size ends arrays deg
  obtain ⟨t,k,run,tm,paint,shape,proper⟩ := solve n m f R big tri w width s size ends arrays deg
  exact ⟨t,k,run,tm,paint,shape,fun i j e => proper _ _ (edges i j e)⟩

namespace Reduce
variable {n w C c : ℕ} {G : SimpleGraph (Fin n)} {x : List ℕ} {s : State} {P : Cmd}

/-- Distinct vertex labels suffice below order four. -/
def small : Cmd :=
  .seq (.alloc outArr header) (Parts.transfer header (.reg 94) (.reg 94) outArr)

def connectedProgram (P : Cmd) :=
  Cmd.ite (.op .lt (.const 3) header)
    (.seq triangulateProgram (.seq (.assign 30 header) P)) small

theorem small_spec (size : header.eval w s = some n) (le : n ≤ 3)
    (large : 3 < 2^w) :
    ∃ t k, Exec w small s t k ∧ k ≤ 29*n+14 ∧ IsFourColoringOutput G (t.arrs outArr) := by
  let a := s.setArr outArr (List.replicate n 0)
  have exactSize : (a.arrs outArr).length = n := by simp [a]
  have alloc := Exec.alloc (a := outArr) size
  have read (t) (keep : Parts.Frame outArr a t) : header.eval w t = some n := by
    rw [header,Expr.eval,keep.1 inArr (by decide),show a.arrs inArr = s.arrs inArr from rfl]
    exact size
  have both (i : Fin n) (t : State) (_ : Parts.Frame outArr a t) (q : t.regs 94 = i.val) :
      (Expr.reg 94).eval w t = some i.val ∧ (Expr.reg 94).eval w t = some i.val := by
    simp [q,show i.val < 2^w by omega]
  obtain ⟨t,k,run,time,frame,cells,_⟩ := Parts.transfer_spec Fin.val Fin.val
    (show n < 2^w by omega) (show 1 < 2^w by omega)
    (fun i => by rw [exactSize];exact i.isLt) Fin.val_injective
    (by decide) (by decide) read both
  let paint : Fin n → Fin 4 := fun i => ⟨i.val,by omega⟩
  refine ⟨_,_,alloc.seq run,by rw [show header.cost = 2 from rfl];omega,paint,?_,?_⟩
  · apply List.ext_getElem (by rw [frame.2.1,exactSize,List.length_ofFn])
    intro i hi bound
    have m : i < n := by simpa using bound
    rw [List.getElem_ofFn]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (cells ⟨i,m⟩))
  · intro i j adj e
    have z := congrArg Fin.val e
    exact adj.ne (Fin.ext z)

theorem read_header (csr : CSR G x) (input : s.arrs inArr = x) (fit : n < 2^w) :
    header.eval w s = some n :=
  eval_read (eval_const (show 0 < 2^w by omega))
    ((congrArg (fun l => l[0]?) input).trans csr.order) fit

theorem connected (run : OnAugmented P C c) :
    Parts.Solves (connectedProgram P) (34050+C) (42+c) := by
  intro n G x plane conn csr w width s input
  have wide := Nat.le_trans (wordSize_mono_left (show 42 ≤ 42+c by omega) _) width
  have lower := Nat.le_trans (wordSize_mono_left (show c ≤ 42+c by omega) _) width
  have max := Nat.lt_of_lt_of_le (sq_lt_two_pow_wordSize (n := n) (by decide : 2 ≤ 42))
    (Nat.pow_le_pow_right (by decide) wide)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at max
  have fit : n < 2^w := by omega
  have head := read_header csr input fit
  have large : 3 < 2^w := by omega
  have cond := (eval_op (bop := .lt) (eval_const large) head).trans (binop_lt (by omega))
  have base := Parts.budget_ge n
  by_cases big : 3 < n
  · rw [ite_eq_left big] at cond
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,k,exe,tBound,old,m,f,R,tri,_,edges,en,tab,deg⟩ :=
        ram_triangulate csr plane conn big wide input
      have set := Exec.assign (r := 30) (read_header csr old fit)
      let t := u.setReg 30 (n+1)
      have endT : Endpoints t R := ⟨en.1,en.2⟩
      obtain ⟨z,j,color,tm,output⟩ := run n G x plane conn csr big _ _ R tri edges w lower t
        old rfl endT tab deg
      refine ⟨_,_,Exec.ite_true cond (by decide) (exe.seq (set.seq color)),?_,output⟩
      rw [show (Expr.op .lt (.const 3) header).cost = 4 from rfl,
        show header.cost = 2 from rfl,Nat.add_mul]
      omega
  · rw [ite_eq_right big] at cond
    obtain ⟨t,k,ex,tm,out⟩ := small_spec (G := G) head (by omega) large
    refine ⟨_,_,Exec.ite_false cond ex,?_,out⟩
    rw [show (Expr.op .lt (.const 3) header).cost = 4 from rfl,Nat.add_mul]
    omega

end Reduce

/-- Price the entire composition, including component splitting,
the copies of the individual CSR segments, and scatter of the results. -/
theorem augmented_program {P : Cmd} {C c : ℕ} (solve : OnAugmented P C c) :
    ComputesArrRelInTime PlanarCSRInput.vertexCount PlanarCSRInput.csrWords (fun I => IsFourColoringOutput I.graph)
      (Parts.onComponents (Reduce.connectedProgram P)) fourColoringTimeScale := by
  refine ⟨5200+2*(34050+C),42+c+6,by omega,by omega,?_⟩
  rintro ⟨n,G,x,plane,csr⟩ a input
  exact Parts.compose (Reduce.connected solve) plane csr (Nat.le_refl _) input

theorem target_iff_augmented : HasNLogNFourColoringAlgorithm ↔ AugmentedSolver := by
  constructor
  · intro h
    obtain ⟨P,C,c,hC,hc,run⟩ := four_coloring_algorithm_iff_exec.mp h
    refine ⟨P,C,c,hC,hc,?_⟩
    intro n G x plane _ csr _ _ _ _ _ _ w width a input _ _ _ _
    obtain ⟨t,k,exec,time,out⟩ := run _ G x plane csr w width a input
    exact ⟨_,_,exec,by simpa only [fourColoringTimeScale,Nat.mul_assoc] using time,out⟩
  · rintro ⟨P,C,c,_,_,solve⟩
    exact ⟨_,augmented_program solve⟩

/-- Sufficient target requiring only the triangulation and its degrees. -/
theorem target_of_triangulation (solve : TriangulationSolver) : HasNLogNFourColoringAlgorithm :=
  target_iff_augmented.mpr solve.augmented

end DFlat.Ram.Physical
