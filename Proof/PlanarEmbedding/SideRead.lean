module

public import Targets

/-! Evaluate the sign of one outgoing edge by its search-record id.
Every read is a word RAM instruction, with the expression index passed
as a parameter for use in linked-list loops. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m : State} {sign : Arc n → Color}

structure Prepared (M : ℕ) (s : Search) (sign : Arc n → Color) (m : State) : Prop where
  search : SearchAt n M m s
  out : OutgoingAt n m (bucketOrder n s.edges)
  bounded : SearchBounded n s
  size : (m.arrs outArr).length = M+1
  read : Represented m s sign

/-- On entering this command, register 81 is an untagged record index.
The result goes into register 80. -/
def readSide : Cmd :=
  .ite (.read Field.tree.array (.reg 81))
    (.assign 80 (.read outArr (.read 203 (.read Field.head.array (.reg 81)))))
    (.assign 80 (.read outArr (.reg 81)))

def lowMem (a b : State) : Prop := ∀ i : ℕ, i < 210 → a.arrs i = b.arrs i

theorem readSide_spec (h : Prepared M s sign m) (hw : n+M+1 < 2^w)
    {i : ℕ} (hi : i < s.edges.size)
    (u : State) (same : lowMem u m) (reg : u.regs 81 = i) :
    ∃ k, Exec w readSide u (u.setReg 80 (bit (sign (arcOfIdx n s i)))) k ∧ k ≤ 7 := by
  have max : s.edges.size ≤ M := by simpa using h.search.2.2.2.2.2.2.2.2.1.2.1
  obtain ⟨j,loc,cell⟩ := h.read i hi
  have small : j < 2^w := by
    have t := (List.getElem?_eq_some_iff.mp cell).choose
    rw [h.size] at t
    omega
  have idx : (Expr.reg 81).eval w u = some i := by simp [reg,show i < 2^w by omega]
  have tree : (u.arrs Field.tree.array)[i]? = some (s.edges[i]!).tree.toNat := by
    rw [same _ (by decide),h.search.2.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
    simp [getElem!_pos s.edges i hi]
  have head : (u.arrs Field.head.array)[i]? = some (s.edges[i]!).target := by
    rw [same _ (by decide),h.search.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
    simp [getElem!_pos s.edges i hi]
  have yes : (u.arrs outArr)[j]? = some (bit (sign (arcOfIdx n s i))) := by
    rw [same _ (by decide)];exact cell
  have bitFits := Nat.lt_of_le_of_lt (bit_le (sign (arcOfIdx n s i))) (show 1 < 2^w by omega)
  cases tr : (s.edges[i]!).tree with
  | false =>
    simp [tr] at tree loc
    subst j
    exact ⟨_,Exec.ite_false (eval_read idx tree (by omega))
      (Exec.assign (eval_read idx yes bitFits)),by decide⟩
  | true =>
    simp [tr] at tree loc
    have t := (h.bounded.2.2.2.2.2.2 i hi).2.1
    have toId := eval_read idx head (show (s.edges[i]!).target < 2^w by omega)
    rw [← same 203 (by decide)] at loc
    have code := eval_read toId loc small
    exact ⟨_,Exec.ite_true (eval_read idx tree (by omega)) (by decide)
      (Exec.assign (eval_read code yes bitFits)),by decide⟩

theorem prepared {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) (plane : Planar G)
    (w : ℕ) (hw : wordSize 42 n ≤ w) (a : State) (input : a.arrs inArr = x) :
    ∃ t steps, Exec w recoverProgram a t steps ∧ steps ≤ 14000*(n+1) ∧
      ∃ (search : Search) (color sign : Coloring n),
        depthFirstSearch (List.ofFn (rowView n x)).toArray = some search ∧
        Signed G (search.forest n) color ∧
        MaxSigns (search.forest n) G color sign ∧
        Prepared (2*Nat.card G.edgeSet) search sign t ∧
        Buckets (search.forest n) G (outgoingRows n search) := by
  obtain ⟨t,steps,ex,tm,s,color,eq,rep,out,bound,sz,hints,blank,valid,cells⟩ :=
    recoverWithHints_spec h plane w hw a input
  obtain ⟨sigma,max,loc⟩ := read_signs h eq hints blank cells
  exact ⟨t,steps,ex,tm,s,color,sigma,eq,valid,max,⟨rep,out,bound,sz,loc⟩,actual_buckets h eq⟩

end DFlat.Ram.Flex
