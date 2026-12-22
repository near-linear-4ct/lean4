import RamCycleStream
import RamEmitBlock
import RamAppend

/-! One local candidate generator as a RAM command. The scratch
array is chosen after the finite observation tree is fixed. A separate
array stores the concatenated records from all seeds. -/
namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical GraphMinor.Compute Plane
noncomputable section

abbrev Stream := ∀ {n e f : ℕ} {G : Rotation n e f}, G.Rows → Fin (n+1) → List ℕ

def Observable (F : Stream) := ∀ {P : Site → Prop} {x : Node}, Vertex P x →
  Block model P (fun i => F (row i) (x i))

abbrev inRange (i : Site) := i.s.regs 135 < i.n+1

def seed (i : Site) : V i := if h : inRange i then ⟨i.s.regs 135,h⟩ else 0

theorem canSeed : Vertex inRange seed := by
  refine .leaf (.reg 135) ?_
  intro i h
  have v := i.tab.vn
  change (Expr.reg 135).eval i.w i.s = some (seed i).val
  have u : i.s.regs 135 < 2^i.w := Nat.lt_trans h v
  simp [seed,h,u]

theorem words_fit {ι : Type} {M : Model ι} {P : ι → Prop} {v : ι → List ℕ}
    (p : Block M P v) (i : ι) (hi : P i) : ∀ x ∈ v i, x < 2^(M.w i) := by
  unfold Block at p
  induction p with
  | leaf es ok =>
    have rel := ok i hi
    generalize v i = l at rel ⊢
    clear ok
    induction rel with
    | nil => simp
    | cons h _ ih =>
      intro x m
      rcases List.mem_cons.mp m with rfl|hx
      · exact Expr.eval_lt h
      exact ih _ hx
  | test e u ok _ _ z nz =>
    by_cases h : u i = 0
    · exact z ⟨hi,h⟩
    · exact nz ⟨hi,h⟩

variable {n m f : ℕ} {G : Rotation n m f} {r : G.Rows} {s t : State} {w : ℕ}

structure Frame (w : ℕ) (G : Rotation n m f) (r : G.Rows) (s : State) : Prop where
  tables : Pick.Tables w G s
  rows : ∃ rep : Representatives s G, ramRows rep = r

theorem Frame.keep (p : Frame w G r s) (reg : t.regs 37 = s.regs 37)
    (ar : ∀ i, i ≤ 224 → t.arrs i = s.arrs i) : Frame w G r t := by
  obtain ⟨T,rep,eq⟩ := p
  have rep' : Representatives t G := by
    intro x
    rw [ar 224 le_rfl]
    exact rep x
  refine ⟨⟨T.word,T.vn,⟨reg.trans T.ends.1,?_⟩,?_,?_⟩,rep',?_⟩
  · intro d
    rw [ar _ (by split <;> decide)]
    exact T.ends.2 d
  · intro d
    rw [ar _ (by decide),ar _ (by decide)]
    exact T.table d
  · intro x;rw [ar _ (by decide)];exact T.deg x
  · have same (x) : Classical.choose (rep' x) = Classical.choose (rep x) := by
      have a := (Classical.choose_spec (rep' x)).2
      have e := congrArg (fun l => l[x.val]?) (ar 224 le_rfl)
      exact Add.code_injective (Option.some.inj (a.symm.trans (e.trans (Classical.choose_spec (rep x)).2)))
    have ext : ∀ a b : G.Rows, a.incident = b.incident → a = b := by
      rintro ⟨a,_,_⟩ ⟨b,_,_⟩ e;cases e;rfl
    rw [← eq]
    apply ext
    funext x
    change RowTraversal.darts G (Classical.choose (rep' x)) _ =
      RowTraversal.darts G (Classical.choose (rep x)) _
    rw [same]

def perSeed (F : Stream) (L C : ℕ) (a : Arr) (cmd : Cmd) :=
  ∀ {n m f} {G : Rotation n m f} {r : G.Rows} {s : State} {w : ℕ},
    G.Triangulated → Frame w G r s → 13 < 2^w → L < 2^w →
    ∀ x, s.regs 135 = (x : Fin (n+1)).val →
    ∃ t k, Exec w cmd s t k ∧ k ≤ C ∧ t.arrs a = F r x ∧
      (F r x).length ≤ L ∧ (∀ v ∈ F r x, v < 2^w) ∧ t.regs = s.regs ∧
      ∀ j, j ≠ a → t.arrs j = s.arrs j

theorem local_command {F : Stream} (h : Observable F) :
    ∃ A L C, ∀ a, A ≤ a → ∃ cmd, perSeed F L C a cmd := by
  have p := h canSeed
  obtain ⟨A,L,C,out⟩ := p.emit
  refine ⟨A,L,C,?_⟩
  intro a ha
  obtain ⟨cmd,run⟩ := out a ha
  refine ⟨cmd,?_⟩
  intro n m f G r s w t base big fit x start
  obtain ⟨tab,rep,eq⟩ := base
  let i : Site := ⟨n,m,f,G,t,w,s,tab,big,rep⟩
  have ok : inRange i := by change s.regs 135 < n+1;rw [start];exact x.isLt
  have ss : seed i = x := by
    apply Fin.ext
    rw [seed,dite_eq_left ok]
    exact start
  have rr : row i = r := eq
  obtain ⟨u,k,ex,tm,mem,len,reg,arr⟩ := run i ok fit
  have values := words_fit p i ok
  change ∀ v ∈ F (row i) (seed i), v < 2^w at values
  rw [rr,ss] at mem len values
  exact ⟨_,_,ex,tm,mem,len,values,reg,arr⟩

#print axioms local_command
end
end DFlat.Ram.Local
