import RamDiskRecolor

/-! Handle all two-color queries, including a seed whose color is outside
the pair and a query where both colors agree. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Physical.KempeGraph
open Outside DFlat.Cycles.Five Classical
variable {n e f w : Nat} {R : Rotation n e f} {s : State}
variable {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Color}

noncomputable def exactOracle {V : Type} (H : V → V → Prop) : Oracle V :=
  fun c A B x y => decide (Joined H c A B x y)

theorem exact_correct {V : Type} (H : V → V → Prop) : Correct H (exactOracle H) :=
  fun _ _ _ _ _ => Iff.of_eq decide_eq_true_eq

theorem query_proper {V : Type} {H : V → V → Prop} {paint : V → Color}
    (proper : Coloring H paint) (A B : Color) (seed : V) :
    Coloring H (recolor paint A B (exactOracle H paint A B seed)) := by
  by_cases ok : pair paint A B seed
  · by_cases ne : A ≠ B
    · exact Single.proper ⟨A,B,seed,ne,ok,(exact_correct H).flip _ _ _ _⟩ proper
    · have eq : A = B := Classical.byContradiction ne
      subst B
      have keep x : exchange A A (paint x) = paint x := by
        unfold exchange
        split <;> simp_all
      have same : recolor paint A A (exactOracle H paint A A seed) = paint :=
        funext fun x => by simp only [recolor,keep,ite_self]
      rw [same]
      exact proper
  · have stay x : exactOracle H paint A B seed x = false :=
      decide_eq_false fun path => ok (DFlat.Cycles.Five.ends path).1
    have same : recolor paint A B (exactOracle H paint A B seed) = paint :=
      funext fun x => by simp only [recolor,stay,Bool.false_eq_true,↓reduceIte]
    rw [same]
    exact proper

def partitionOf (A B : Color) : Fin 3 :=
  if Simultaneous.swap 0 A = B then 0 else if Simultaneous.swap 1 A = B then 1 else 2

theorem partition_correct : ∀ A B : Color, A ≠ B →
    Simultaneous.swap (partitionOf A B) A = B := by decide

def colorTest (A B : Color) : Expr :=
  .op .add (.op .eq (.read 401 (.reg 712)) (.const A.val))
    (.op .eq (.read 401 (.reg 712)) (.const B.val))

def query (A B : Color) : Cmd :=
  .ite (colorTest A B)
    (if A = B then writeArray 30 414 (.op .eq (.reg 94) (.reg 712))
      else component (partitionOf A B))
    (writeArray 30 414 (.const 0))

private theorem equal_joined {V : Type} {H : V → V → Prop} {paint : V → Color}
    (proper : Coloring H paint) {A : Color} {x y : V}
    (inPair : pair paint A A x) : Joined H paint A A x y ↔ x = y := by
  constructor
  · intro path
    clear inPair
    induction path with
    | stay => rfl
    | edge h a b =>
      exact (proper _ _ h ((a.elim id id).trans (b.elim id id).symm)).elim
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  · rintro rfl
    exact .stay inPair

def queryScratch : Finset Arr := {410,413,414,420,421,422,423,424} ∪ scratchArrays

theorem ram_query (A B : Color) (simple : R.Simple) (sparse : e ≤ 3*(n+1))
    (width : wordSize 4 (n+1) ≤ w) (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1)
    (ends : Endpoints s R) (stored : PaintAt s active paint)
    (proper : Coloring (activeAdj R active) paint) (seed : Fin (n+1)) (seedAt : s.regs 712 = seed.val) :
    ∃ t time, Exec w (query A B) s t time ∧ time ≤ 6100*(n+1) ∧
      (∀ x : Fin (n+1),
        (t.arrs 414)[x.val]? = some (exactOracle (activeAdj R active) paint A B seed x).toNat) ∧
      (∀ a, a ∉ queryScratch → t.arrs a = s.arrs a) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧ LayoutRegs s t := by
  have wide : 1 < 2^w := by omega
  have atSeed : (Expr.reg 712).eval w s = some seed.val := by
    simp [seedAt,show seed.val < 2^w by have := seed.isLt; omega]
  have atColor := eval_read atSeed (stored.colors seed)
    (show (paint seed).val < 2^w by have := (paint seed).isLt; omega)
  have ga := (eval_op atColor (eval_const (show A.val < 2^w by have := A.isLt; omega))).trans (binop_eq wide)
  have gb := (eval_op atColor (eval_const (show B.val < 2^w by have := B.isLt; omega))).trans (binop_eq wide)
  let value : Nat := (if (paint seed).val = A.val then 1 else 0) + (if (paint seed).val = B.val then 1 else 0)
  have val : (colorTest A B).eval w s = some value := by
    exact (eval_op ga gb).trans (binop_add (show value < 2^w by unfold value; split <;> split <;> omega))
  have skipMask (expr : Expr) (cost : expr.cost + 2 ≤ 14)
      (ev : ∀ (x : Fin (n+1)) u, u.regs 94 = x.val →
        (∀ j, j ≠ 94 → u.regs j = s.regs j) →
        expr.eval w u = some (exactOracle (activeAdj R active) paint A B seed x).toNat) :
      ∃ t time, Exec w (writeArray 30 414 expr) s t time ∧ time ≤ 30*(n+2) ∧
        (∀ x : Fin (n+1),
          (t.arrs 414)[x.val]? = some (exactOracle (activeAdj R active) paint A B seed x).toNat) ∧
        (∀ a, a ∉ queryScratch → t.arrs a = s.arrs a) ∧
        t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧ LayoutRegs s t := by
    obtain ⟨t,j,go,fee,_,words,kept,regs⟩ := ram_write_array (w:=w) (dst:=414) (count:=30)
      (value:=expr) (fun x => (exactOracle (activeAdj R active) paint A B seed x).toNat) (by decide)
      size (by omega) wide cost (fun x u cur _ => ev x u cur)
    refine ⟨t,j,go,fee,words,fun a no => kept a fun eq => no (eq ▸ (by decide : 414 ∈ queryScratch)),
      regs _ (by decide),regs _ (by decide),?_⟩
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> exact regs _ (by decide)
  by_cases member : pair paint A B seed
  · have nz : value ≠ 0 := by
      rcases member with a|b
      · have eq := congrArg Fin.val a
        unfold value
        rw [ite_eq_left eq]
        omega
      · have eq := congrArg Fin.val b
        unfold value
        rw [ite_eq_left eq]
        omega
    by_cases eq : A = B
    · unfold query
      rw [ite_eq_left eq]
      obtain ⟨t,j,run,cost,out,keep,ord,ed,layout⟩ := skipMask (.op .eq (.reg 94) (.reg 712))
        (by decide) (by
        intro x u cur regs
        have rx : (Expr.reg 94).eval w u = some x.val := by
          simp [cur,show x.val < 2^w by have := x.isLt; omega]
        have ry : (Expr.reg 712).eval w u = some seed.val := by
          simpa only [Expr.eval,regs 712 (by decide)] using atSeed
        rw [eval_op rx ry,binop_eq wide]
        split <;> rename_i h
        · have same := Fin.ext h
          have joined : Joined (activeAdj R active) paint A B seed x :=
            same.symm ▸ Inside.stay member
          rw [exactOracle,decide_eq_true joined]; rfl
        · have no : ¬Joined (activeAdj R active) paint A B seed x := by
            rw [← eq,equal_joined proper (eq.symm ▸ member)]
            exact fun g => h (congrArg Fin.val g.symm)
          rw [exactOracle,decide_eq_false no]; rfl)
      exact ⟨t,_,.ite_true val nz run,by change 9+j ≤ _; omega,
        out,keep,ord,ed,layout⟩
    · unfold query
      rw [ite_eq_right eq]
      obtain ⟨t,j,run,cost,out,keep,ord,ed,layout⟩ :=
        ram_component (partitionOf A B) (partition_correct A B eq) simple sparse width fit size ends
          stored proper seed seedAt member
      exact ⟨t,_,.ite_true val nz run,by change 9+j ≤ _; omega,
        out,fun a h => keep a (fun m => h (Finset.mem_union_left _ m))
          (fun m => h (Finset.mem_union_right _ m)),ord,ed,layout⟩
  · have nA : (paint seed).val ≠ A.val := fun h => member (.inl (Fin.ext h))
    have nB : (paint seed).val ≠ B.val := fun h => member (.inr (Fin.ext h))
    have test : (colorTest A B).eval w s = some 0 := by simpa [value,nA,nB] using val
    obtain ⟨t,j,run,cost,out,keep,ord,ed,layout⟩ := skipMask (.const 0) (by decide) (by
      intro x u _ _
      have no : ¬Joined (activeAdj R active) paint A B seed x :=
        fun path => member (DFlat.Cycles.Five.ends path).1
      rw [exactOracle,decide_eq_false no]
      exact eval_const (by omega))
    exact ⟨t,_,.ite_false test run,by change 9+j ≤ _; omega,
      out,keep,ord,ed,layout⟩

end DFlat.Ram.Disk
