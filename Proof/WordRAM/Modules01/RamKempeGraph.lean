import RamBridge
import ConnectedLabels
import DFlat.Plane.EdgeBound
import DFlat.Simultaneous.Move

/-! Connected-component tags for the three Kempe partitions. Inactive
vertices stay in the vertex numbering as isolated vertices. -/
namespace DFlat.Ram.Physical.KempeGraph
open GraphMinor.Compute Plane Plane.Rotation

variable {n m f : ℕ}

def activeAdj (G : Rotation n m f) (active : Fin (n+1) → Bool) (x y : Fin (n+1)) : Prop :=
  G.H x y ∧ active x = true ∧ active y = true

private theorem adj_symm {G : Rotation n m f} {x y : Fin (n+1)} (h : G.H x y) : G.H y x := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨Plane.rev a,hy,by simpa only [head,Plane.rev_rev] using hx⟩

def graph (G : Rotation n m f) (tri : G.Triangulated) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (t : Fin 3) : SimpleGraph (Fin (n+1)) where
  Adj x y := activeAdj G active x y ∧ Simultaneous.swap t (paint x) = paint y
  symm := ⟨fun x y ⟨⟨a,hx,hy⟩,sw⟩ =>
    ⟨⟨adj_symm a,hy,hx⟩,by rw [← sw,Simultaneous.involution]⟩⟩
  loopless := ⟨fun _ ⟨⟨⟨a,hx,hy⟩,_,_⟩,_⟩ => tri.noLoop a (hx.trans hy.symm)⟩

@[simp] theorem graph_adj {G : Rotation n m f} {tri : G.Triangulated}
    {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Outside.Color} {t : Fin 3}
    {x y : Fin (n+1)} :
    (graph G tri active paint t).Adj x y ↔
      activeAdj G active x y ∧ Simultaneous.swap t (paint x) = paint y :=
  Iff.rfl

theorem reachable_iff {G : Rotation n m f} (tri : G.Triangulated)
    (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Outside.Color) (t : Fin 3)
    (x y : Fin (n+1)) :
    (graph G tri active paint t).Reachable x y ↔
      Outside.Same (activeAdj G active) (Simultaneous.turned paint t) x y := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact .stay
    | cons e _ ih =>
      exact (Outside.Same.edge e.1 ((Simultaneous.turned_delta _ _ _ _).mpr e.2)).trans ih
  · intro p
    induction p with
    | stay => exact SimpleGraph.Reachable.refl _
    | edge e sw => exact (graph_adj.mpr ⟨e,(Simultaneous.turned_delta _ _ _ _).mp sw⟩).reachable
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh

theorem inactive_reachable_iff {G : Rotation n m f} {tri : G.Triangulated}
    {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Outside.Color} {t : Fin 3}
    {x y : Fin (n+1)} (hx : active x = false) :
    (graph G tri active paint t).Reachable x y ↔ x = y := by
  constructor
  · rintro ⟨walk⟩
    cases walk with
    | nil => rfl
    | cons e _ =>
      have h := e.1.2.1
      simp [hx] at h
  · rintro rfl
    exact SimpleGraph.Reachable.refl _

private def underlying (G : Rotation n m f) (tri : G.Triangulated) : SimpleGraph (Fin (n+1)) where
  Adj := G.H
  symm := ⟨fun _ _ => adj_symm⟩
  loopless := ⟨fun _ ⟨a,hx,hy⟩ => tri.noLoop a (hx.trans hy.symm)⟩

theorem edge_bound (G : Rotation n m f) (tri : G.Triangulated)
    (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Outside.Color) (t : Fin 3) :
    Nat.card (graph G tri active paint t).edgeSet ≤ m := by
  let A := underlying G tri
  have sub : graph G tri active paint t ≤ A := fun _ _ h => h.1.1
  have inject : Nat.card (graph G tri active paint t).edgeSet ≤ Nat.card A.edgeSet :=
    Nat.card_le_card_of_injective (Set.inclusion (SimpleGraph.edgeSet_mono sub))
      (fun _ _ h => Subtype.ext (congrArg (fun v : A.edgeSet => v.val) h))
  let edge (i : Fin m) : A.edgeSet :=
    ⟨s(G.tail (i,false),G.head (i,false)), A.mem_edgeSet.mpr ⟨(i,false),rfl,rfl⟩⟩
  have onto : Function.Surjective edge := by
    rintro ⟨a,ha⟩
    revert ha
    refine Sym2.inductionOn a ?_
    intro x y h
    obtain ⟨⟨i,b⟩,hx,hy⟩ := A.mem_edgeSet.mp h
    refine ⟨i,Subtype.ext ?_⟩
    cases b
    · exact congrArg₂ (fun u v => s(u,v)) hx hy
    · exact (congrArg₂ (fun u v => s(u,v)) hy hx).trans Sym2.eq_swap
  exact inject.trans (by simpa using Nat.card_le_card_of_surjective edge onto)

/-! Relocate the component routine's input, output and scratch addresses
with no copying and no extra RAM instructions. -/
private def relocateExpr (reg arr : ℕ ≃ ℕ) : Expr → Expr
  | .const k => .const k
  | .reg r => .reg (reg r)
  | .read a i => .read (arr a) (relocateExpr reg arr i)
  | .readMin a i cap => .readMin (arr a) (relocateExpr reg arr i) (relocateExpr reg arr cap)
  | .len a => .len (arr a)
  | .op op x y => .op op (relocateExpr reg arr x) (relocateExpr reg arr y)

def relocateCmd (reg arr : ℕ ≃ ℕ) : Cmd → Cmd
  | .skip => .skip
  | .assign r e => .assign (reg r) (relocateExpr reg arr e)
  | .write a i v => .write (arr a) (relocateExpr reg arr i) (relocateExpr reg arr v)
  | .alloc a n => .alloc (arr a) (relocateExpr reg arr n)
  | .seq x y => .seq (relocateCmd reg arr x) (relocateCmd reg arr y)
  | .ite c x y => .ite (relocateExpr reg arr c) (relocateCmd reg arr x) (relocateCmd reg arr y)
  | .while c x => .while (relocateExpr reg arr c) (relocateCmd reg arr x)

def relocateState (reg arr : ℕ ≃ ℕ) (s : State) : State :=
  ⟨fun r => s.regs (reg.symm r),fun a => s.arrs (arr.symm a)⟩

private theorem relocate_restore (reg arr : ℕ ≃ ℕ) (s : State) :
    relocateState reg arr (relocateState reg.symm arr.symm s) = s := by
  ext i <;> simp [relocateState]

private theorem relocate_setReg (reg arr : ℕ ≃ ℕ) (s : State) (r v : ℕ) :
    relocateState reg arr (s.setReg r v) = (relocateState reg arr s).setReg (reg r) v := by
  ext i <;> simp [relocateState,State.setReg,Function.update_apply,reg.symm_apply_eq]

private theorem relocate_setArr (reg arr : ℕ ≃ ℕ) (s : State) (a : Arr) (l : List ℕ) :
    relocateState reg arr (s.setArr a l) = (relocateState reg arr s).setArr (arr a) l := by
  ext i <;> simp [relocateState,State.setArr,Function.update_apply,arr.symm_apply_eq]

private theorem relocate_writeArr (reg arr : ℕ ≃ ℕ) (s : State) (a : Arr) (i v : ℕ) :
    relocateState reg arr (s.writeArr a i v) = (relocateState reg arr s).writeArr (arr a) i v := by
  unfold State.writeArr
  rw [relocate_setArr]
  simp [relocateState]

@[simp] private theorem relocate_eval (reg arr : ℕ ≃ ℕ) (w : ℕ) (s : State) (e : Expr) :
    (relocateExpr reg arr e).eval w (relocateState reg arr s) = e.eval w s := by
  induction e <;> simp only [relocateExpr,Expr.eval, *] <;> simp [relocateState]

@[simp] private theorem relocate_cost (reg arr : ℕ ≃ ℕ) (e : Expr) :
    (relocateExpr reg arr e).cost = e.cost := by
  induction e <;> simp [relocateExpr, *]

theorem relocate_exec (reg arr : ℕ ≃ ℕ) {w k : ℕ} {c : Cmd} {s t : State}
    (run : Exec w c s t k) :
    Exec w (relocateCmd reg arr c) (relocateState reg arr s) (relocateState reg arr t) k := by
  induction run with
  | skip => exact Exec.skip _
  | assign read =>
    rw [relocateCmd,relocate_setReg,← relocate_cost reg arr]
    exact Exec.assign (by simpa only [relocate_eval] using read)
  | @write a idx val s i v ri rv fit =>
    rw [relocateCmd,relocate_writeArr,← relocate_cost reg arr idx,← relocate_cost reg arr val]
    exact Exec.write (by simpa only [relocate_eval] using ri) (by simpa only [relocate_eval] using rv)
      (by simpa [relocateState] using fit)
  | alloc read =>
    rw [relocateCmd,relocate_setArr,← relocate_cost reg arr]
    exact Exec.alloc (by simpa only [relocate_eval] using read)
  | seq _ _ first second => exact first.seq second
  | ite_true read yes _ ih =>
    rw [relocateCmd,← relocate_cost reg arr]
    exact Exec.ite_true (by simpa only [relocate_eval] using read) yes ih
  | ite_false read _ ih =>
    rw [relocateCmd,← relocate_cost reg arr]
    exact Exec.ite_false (by simpa only [relocate_eval] using read) ih
  | while_false read =>
    rw [relocateCmd,← relocate_cost reg arr]
    exact Exec.while_false (by simpa only [relocate_eval] using read)
  | while_true read yes _ _ body next =>
    rw [relocateCmd,← relocate_cost reg arr]
    exact Exec.while_true (by simpa only [relocate_eval] using read) yes body next

def csrArray (t : Fin 3) : Arr := 410+t.val
def tagArray (t : Fin 3) : Arr := 413+t.val

private def registers : ℕ ≃ ℕ where
  toFun r := r ^^^ 512
  invFun r := r ^^^ 512
  left_inv r := by change r ^^^ 512 ^^^ 512 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  right_inv r := by change r ^^^ 512 ^^^ 512 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

private def arrays (t : Fin 3) : ℕ ≃ ℕ :=
  (Equiv.swap 36 301).trans
    ((Equiv.swap 37 302).trans ((Equiv.swap inArr (csrArray t)).trans (Equiv.swap 300 (tagArray t))))

private theorem input_array (t : Fin 3) : arrays t inArr = csrArray t := by
  fin_cases t <;> rfl

private theorem output_array (t : Fin 3) : arrays t 300 = tagArray t := by
  fin_cases t <;> rfl

def partition (t : Fin 3) : Cmd := relocateCmd registers (arrays t) Parts.labelComponents

def program : Cmd := .seq (partition 0) (.seq (partition 1) (partition 2))

def scratchArrays : Finset Arr :=
  {30,31,32,33,34,35,38,39,40,41,42,43,44,301,302}

private theorem partition_frame {w k : ℕ} {s u : State} {t : Fin 3} {a : Arr}
    (run : Exec w (partition t) s u k) (scratch : a ∉ scratchArrays) (other : a ≠ tagArray t) :
    u.arrs a = s.arrs a := by
  apply run.arrs_eq_of_not_mem_writtenArrs
  have writes : (partition t).writtenArrs ⊆ insert (tagArray t) scratchArrays := by
    fin_cases t <;> decide
  intro h
  exact (Finset.mem_insert.mp (writes h)).elim other scratch

theorem program_frame {w k : ℕ} {s u : State} (run : Exec w program s u k) {a : Arr}
    (scratch : a ∉ scratchArrays) (other : ∀ t : Fin 3, a ≠ tagArray t) :
    u.arrs a = s.arrs a := by
  unfold program at run
  cases run with
  | seq first rest =>
    cases rest with
    | seq second third =>
      exact (partition_frame third scratch (other 2)).trans
        ((partition_frame second scratch (other 1)).trans (partition_frame first scratch (other 0)))

theorem program_regs {w k : ℕ} {s u : State} (run : Exec w program s u k) {r : Reg}
    (low : r < 512) : u.regs r = s.regs r := by
  apply run.regs_eq_of_not_mem_writtenRegs
  have high : ∀ j ∈ program.writtenRegs, 512 ≤ j := by decide
  exact fun h => (Nat.not_le_of_lt low) (high r h)

private theorem partition_spec {w : ℕ} (G : Rotation n m f) (tri : G.Triangulated)
    (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Outside.Color) (t : Fin 3)
    {s : State} (csr : CSR (graph G tri active paint t) (s.arrs (csrArray t)))
    (width : wordSize 4 (n+1) ≤ w) :
    ∃ u k, Exec w (partition t) s u k ∧ k ≤ 3600*(n+1) ∧
      ∃ root : Fin (n+1) → Fin (n+1),
        (∀ x, (u.arrs (tagArray t))[x.val]? = some (root x).val) ∧
        (∀ x y, root x = root y ↔
          Outside.Same (activeAdj G active) (Simultaneous.turned paint t) x y) := by
  let initial := relocateState registers.symm (arrays t).symm s
  have input : initial.arrs inArr = s.arrs (csrArray t) := by simp [initial,relocateState,input_array]
  obtain ⟨v,k,run,cost,_,root,labels⟩ := Parts.label_components csr width input
  have ex := relocate_exec registers (arrays t) run
  rw [relocate_restore] at ex
  have small := edge_bound G tri active paint t
  have size := tri.size_exact
  refine ⟨_,k,ex,by omega,root,?_,?_⟩
  · intro x
    rw [← output_array t]
    simpa [relocateState] using labels.atLabel x
  · intro x y
    exact (labels.component x y).trans (reachable_iff tri active paint t x y)

/-- Compute all three labels from the corresponding CSR arrays. The
labels are original vertex numbers, including those of isolated vertices. -/
theorem ram_tags {w : ℕ} (G : Rotation n m f) (tri : G.Triangulated)
    (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Outside.Color)
    {s : State} (csr : ∀ t, CSR (graph G tri active paint t) (s.arrs (csrArray t)))
    (width : wordSize 4 (n+1) ≤ w) :
    ∃ u k, Exec w program s u k ∧ k ≤ 10800*(n+1) ∧
      ∃ T : Simultaneous.Tags (activeAdj G active) paint,
        ∀ t x, (u.arrs (tagArray t))[x.val]? = some (T.label t x) ∧ T.label t x < n+1 := by
  obtain ⟨u₀,k₀,run₀,time₀,r₀,data₀,component₀⟩ :=
    partition_spec G tri active paint 0 (csr 0) width
  have first : CSR (graph G tri active paint 1) (u₀.arrs (csrArray 1)) := by
    rw [partition_frame run₀ (by decide) (by decide)]
    exact csr 1
  obtain ⟨u₁,k₁,run₁,time₁,r₁,data₁,component₁⟩ :=
    partition_spec G tri active paint 1 first width
  have second : CSR (graph G tri active paint 2) (u₁.arrs (csrArray 2)) := by
    rw [partition_frame run₁ (by decide) (by decide),partition_frame run₀ (by decide) (by decide)]
    exact csr 2
  obtain ⟨u₂,k₂,run₂,time₂,r₂,data₂,component₂⟩ :=
    partition_spec G tri active paint 2 second width
  let root (t : Fin 3) := if t = 0 then r₀ else if t = 1 then r₁ else r₂
  have component (t : Fin 3) (x y : Fin (n+1)) : root t x = root t y ↔
      Outside.Same (activeAdj G active) (Simultaneous.turned paint t) x y := by
    fin_cases t
    · exact component₀ x y
    · exact component₁ x y
    · exact component₂ x y
  let T : Simultaneous.Tags (activeAdj G active) paint :=
    ⟨fun t x => (root t x).val,fun t x y =>
      (show (root t x).val = (root t y).val ↔ root t x = root t y from
        ⟨Fin.ext,congrArg Fin.val⟩).trans (component t x y)⟩
  refine ⟨u₂,_,run₀.seq (run₁.seq run₂),by omega,T,?_⟩
  intro t x
  refine ⟨?_,(root t x).isLt⟩
  fin_cases t
  · change (u₂.arrs (tagArray 0))[x.val]? = some (r₀ x).val
    rw [partition_frame run₂ (by decide) (by decide),partition_frame run₁ (by decide) (by decide)]
    exact data₀ x
  · change (u₂.arrs (tagArray 1))[x.val]? = some (r₁ x).val
    rw [partition_frame run₂ (by decide) (by decide)]
    exact data₁ x
  · exact data₂ x

end DFlat.Ram.Physical.KempeGraph
