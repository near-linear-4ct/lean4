module

public import Incidences

/-! Stream the rotation rows into two arrays. Token (i,false) means
the forward orientation of edge i. Its reverse has id 2*i+1.
The two dummy cells after the last directed edge are scratch space for
linking the last incidence back to the start of each row. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

namespace Token
theorem rev_rev (a : Token) : rev (rev a) = a := by simp [rev]
theorem rev_inj {a b : Token} (h : rev a = rev b) : a = b :=
  by rw [← rev_rev a,h,rev_rev]
theorem id_inj {a b : Token} (h : id a = id b) : a = b := by
  obtain ⟨i,_|_⟩ := a
  all_goals obtain ⟨j,_|_⟩ := b <;> simp [id] at h ⊢ <;> omega
theorem id_lt {a : Token} {M : ℕ} (h : a.1 ≤ M) : id a < 2*M+2 := by
  have := Bool.toNat_le a.2
  unfold id
  omega
end Token

abbrev Links := Token → ℕ

def dummy (M : ℕ) : Token := (M,false)

def assign (o : Links) (i : Token) (v : ℕ) : Links :=
  fun j => if j = i then v else o j

def pair (o : Links) (i : Token) (l : List Token) : Links :=
  match l with
  | [] => o
  | j::t => pair (assign o i (Token.id j)) j t

def last (i : Token) : List Token → Token
  | [] => i
  | j :: l => last j l

theorem pair_append (o : Links) (i : Token) (l t : List Token) :
    pair o i (l++t) = pair (pair o i l) (last i l) t := by
  induction l generalizing o i <;> simp [pair,last, *]

theorem last_append (i : Token) (l t : List Token) :
    last i (l++t) = last (last i l) t := by induction l generalizing i <;> simp [last, *]

theorem last_le {M : ℕ} {i : Token} {l : List Token} (le : i.1 ≤ M)
    (bound : ∀ j ∈ l, j.1 ≤ M) : (last i l).1 ≤ M := by
  induction l generalizing i with
  | nil => exact le
  | cons j l ih => exact ih (bound j (.head _)) (fun _ h => bound _ (.tail _ h))

def linkBoth (e : Expr) := Cmd.seq (.write 220 (.reg 90) e) (.write 221 (.reg 91) e)

def tokenExpr (r : ℕ) (b : Bool) : Expr :=
  .op .add (.op .mul (.const 2) (.op .sub (.reg r) (.const 1))) (.const b.toNat)

def emitDart (r : ℕ) (b : Bool) :=
  Cmd.seq (linkBoth (tokenExpr r b))
    (.seq (.assign 90 (tokenExpr r b)) (.assign 91 (tokenExpr r (!b))))

structure Stores (M : ℕ) (o : Links) (u : State) : Prop where
  rot : (u.arrs 220).length = 2*M+2
  face : (u.arrs 221).length = 2*M+2
  cells : ∀ i : Token, i.1 ≤ M →
    (u.arrs 220)[Token.id i]? = some (o i) ∧
    (u.arrs 221)[Token.id (Token.rev i)]? = some (o i)

structure Stream (M : ℕ) (o : Links) (prev : Token) (u : State) : Prop extends Stores M o u where
  size : prev.1 ≤ M
  pred : u.regs 90 = Token.id prev
  opposite : u.regs 91 = Token.id (Token.rev prev)

def sameData (u v : State) := ∀ j : ℕ, j < 220 → u.arrs j = v.arrs j

variable {w M : ℕ} {o : Links} {prev : Token} {u v : State}

theorem link_spec (hw : 2*M+2 < 2^w) (st : Stream M o prev u)
    {e : Expr} {x : ℕ} (eval : e.eval w u = some x)
    (same : e.eval w (u.writeArr 220 (Token.id prev) x) = some x) :
    ∃ z cost, Exec w (linkBoth e) u z cost ∧ cost = 2*e.cost+4 ∧
      sameData z u ∧ z.regs = u.regs ∧ Stores M (assign o prev x) z := by
  have i := Token.id_lt st.size
  have j := Token.id_lt (show (Token.rev prev).1 ≤ M from st.size)
  have w₁ := Exec.write (a := 220)
    (show (Expr.reg 90).eval w u = some (Token.id prev) by
      simp [st.pred,Nat.lt_trans i hw]) eval (by rw [st.rot];exact i)
  let a := u.writeArr 220 (Token.id prev) x
  have eval' : e.eval w a = some x := same
  have w₂ := Exec.write (a := 221)
    (show (Expr.reg 91).eval w a = some (Token.id (Token.rev prev)) by
      simp [a,st.opposite,Nat.lt_trans j hw]) eval' (by simp [a,st.face,j])
  refine ⟨_,_,w₁.seq w₂,by simp;omega,?_,rfl,?_,?_,?_⟩
  · intro k h
    have n : k ≠ 220 := Nat.ne_of_lt h
    have m : k ≠ 221 := Nat.ne_of_lt (Nat.lt_trans h (by decide : 220 < 221))
    simp [a,n,m]
  · simp [a,st.rot]
  · simp [a,st.face]
  · intro b hb
    simp only [a,State.writeArr_arrs_self,State.writeArr_arrs_ne _ _ _ (show 220 ≠ 221 by decide),
      State.writeArr_arrs_ne _ _ _ (show 221 ≠ 220 by decide)]
    by_cases eq : b = prev
    · subst b
      rw [List.getElem?_set_self (by rw [st.rot];exact i),
        List.getElem?_set_self (by rw [st.face];exact j)]
      simp [assign]
    · have d : Token.id prev ≠ Token.id b := fun p => eq (Token.id_inj p.symm)
      have r : Token.id (Token.rev prev) ≠ Token.id (Token.rev b) :=
        fun p => eq (Token.rev_inj (Token.id_inj p.symm))
      rw [List.getElem?_set_ne d,List.getElem?_set_ne r,assign,ite_eq_right eq]
      exact st.cells _ hb

theorem token_eval {r i : ℕ} (hw : 2*M+2 < 2^w) (p : u.regs r = i+1) (hi : i ≤ M)
    (b : Bool) : (tokenExpr r b).eval w u = some (Token.id (i,b)) := by
  have := Bool.toNat_le b
  simp [tokenExpr,Expr.eval,checkWord,p,show i+1 < 2^w by omega,show 1 < 2^w by omega,
    show 2 < 2^w by omega,show b.toNat < 2^w by omega,BinOp.eval,BinOp.raw,
    show 2*i < 2^w by omega,show i < 2^w by omega,
    Token.id,show 2*i+b.toNat < 2^w by omega]

theorem emit_spec {r i : ℕ} (hw : 2*M+2 < 2^w) (st : Stream M o prev u)
    (addr : u.regs r = i+1) (ne : r ≠ 90) (hi : i ≤ M) (b : Bool) :
    ∃ z, Exec w (emitDart r b) u z 34 ∧
      Stream M (assign o prev (Token.id (i,b))) (i,b) z ∧
      sameData z u ∧ ∀ j : ℕ, j ≠ 90 → j ≠ 91 → z.regs j = u.regs j := by
  obtain ⟨t,k,run,tm,mem,regs,cells⟩ := link_spec hw st (token_eval hw addr hi b)
    (token_eval hw (r := r) (by simp [addr]) hi b)
  have t₁ := Exec.assign (r := 90) (token_eval hw (r := r) (u := t)
    (by rw [regs];exact addr) hi b)
  have t₂ := Exec.assign (r := 91) (token_eval hw (r := r)
    (u := t.setReg 90 (Token.id (i,b))) (by simp [ne,regs,addr]) hi (!b))
  have cost : k = 18 := by rw [tm];rfl
  subst k
  refine ⟨_,run.seq (t₁.seq t₂),⟨?_,hi,by simp,by simp [Token.rev]⟩,mem,?_⟩
  · exact ⟨cells.rot,cells.face,cells.cells⟩
  · intro j x y
    simp [x,y,regs]

end DFlat.Ram.Flex
