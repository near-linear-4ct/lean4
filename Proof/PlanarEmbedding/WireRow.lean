module

public import Emit

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

def closeRow (M : ℕ) (o : Links) (l : List Token) : Links :=
  let table := pair o (dummy M) l
  assign table (last (dummy M) l) (table (dummy M))

def Fits (M : ℕ) (o : Links) := ∀ a, o a < 2*M+2

theorem Fits.pair {M : ℕ} {o : Links} (fit : Fits M o) (prev : Token) {l : List Token}
    (bound : ∀ a ∈ l, a.1 ≤ M) : Fits M (Flex.pair o prev l) := by
  induction l generalizing prev o with
  | nil => exact fit
  | cons a t ih =>
    rw [Flex.pair]
    refine ih ?_ _ (fun u m => bound u (.tail _ m))
    intro i
    unfold assign
    split
    · exact Token.id_lt (bound _ (.head _))
    · exact fit _

theorem Fits.close {M : ℕ} {o : Links} (fit : Fits M o) {l : List Token}
    (bound : ∀ a ∈ l, a.1 ≤ M) : Fits M (closeRow M o l) := by
  intro i
  unfold closeRow assign
  split <;> exact fit.pair _ bound _

def spare : Expr := .op .mul (.const 2) sizeM
def startRow := Cmd.seq (.assign 90 spare) (.assign 91 (.op .add spare (.const 1)))
def finishRow := linkBoth (.read 220 spare)
def makeRow := Cmd.seq startRow (.seq sendParent
  (.seq (.assign 82 (.read 212 (.reg 84))) (.seq outgoingLoop finishRow)))

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {r : Fin n} {a u : State} {o : Links} {prev : Token}

theorem evalSpare (E : Engine w M G s sign r a) (mem : sameData u a) :
    spare.eval w u = some (2*M) := by
  obtain ⟨m,ctx,data⟩ := E.source
  have hw := E.word
  have e : sizeM.eval w u = some M := by
    rw [sizeM,Expr.eval,mem _ (by decide),data.mem _ (by decide),ctx.data.Msize]
    exact checkWord_of_lt (by omega)
  rw [spare,eval_op (eval_const (show 2 < 2^w by omega)) e]
  exact checkWord_of_lt (by omega)

theorem start_spec (E : Engine w M G s sign r a) (mem : sameData u a) (st : Stores M o u) :
    ∃ t, Exec w startRow u t 10 ∧ Stream M o (dummy M) t ∧
      sameData t a ∧ t.regs 84 = u.regs 84 := by
  have hw := E.word
  let b := u.setReg 90 (2*M)
  have x := Exec.assign (r := 90) (evalSpare E mem)
  have y := Exec.assign (r := 91) ((eval_op (bop := .add)
    (evalSpare (u := b) E mem) (eval_const (show 1 < 2^w by omega))).trans
      (binop_add (by omega)))
  exact ⟨_,x.seq y,⟨⟨st.rot,st.face,st.cells⟩,Nat.le_refl _,by simp [b,Token.id,dummy],
    by simp [Token.id,Token.rev,dummy]⟩,mem,rfl⟩

theorem finish_spec (E : Engine w M G s sign r a) (mem : sameData u a)
    (st : Stream M o prev u) (fit : Fits M o) :
    ∃ t, Exec w finishRow u t 12 ∧ Stores M (assign o prev (o (dummy M))) t ∧
      sameData t a ∧ t.regs 84 = u.regs 84 := by
  have hw := E.word
  have first : (u.arrs 220)[2*M]? = some (o (dummy M)) := (st.cells (dummy M) (Nat.le_refl _)).1
  have get := eval_read (evalSpare E mem) first (Nat.lt_trans (fit _) hw)
  let b := u.writeArr 220 (Token.id prev) (o (dummy M))
  have bm : sameData b a := fun j h =>
    (State.writeArr_arrs_ne _ _ _ (Nat.ne_of_lt h)).trans (mem j h)
  have same : (b.arrs 220)[2*M]? = some (o (dummy M)) := by
    rw [State.writeArr_arrs_self,List.getElem?_set]
    split
    · rw [ite_eq_left (by rw [st.rot];exact Token.id_lt st.size)]
    · exact first
  obtain ⟨z,k,run,tm,low,reg,store⟩ := link_spec hw st get
    (eval_read (evalSpare E bm) same (Nat.lt_trans (fit _) hw))
  have h : k = 12 := tm
  exact ⟨z,h ▸ run,store,low.trans mem,by rw [reg]⟩

theorem makeRow_spec [Routing n] {color : Arc n → Color}
    (E : Engine w M G s sign r a) (d : TreeData G s sign color r) (v : Fin n)
    (mem : sameData u a) (st : Stores M o u) (fit : Fits M o) (root : u.regs 84 = v.val) :
    ∃ t k, Exec w makeRow u t k ∧
      k ≤ 64*(row s sign r v).length + 6*(RowsAt s sign v).length + 64 ∧
      Stores M (closeRow M o (row s sign r v)) t ∧ Fits M (closeRow M o (row s sign r v)) ∧
      sameData t a ∧ t.regs 84 = v.val := by
  have hw := E.high
  have cap := E.limit
  have safe : ∀ i ∈ RowsAt s sign v, i < s.edges.size :=
    fun i m => (((d.facts.row sign v).2 i).mp m).1
  have range : ∀ i ∈ row s sign r v, i.1 ≤ M := fun i m =>
    Nat.le_trans ((row_spec d v).1 i m).1.le cap
  obtain ⟨b,init,pb,mb,rb⟩ := start_spec E mem st
  obtain ⟨c,k,parent,tm,pc,mc,rc⟩ := sendParent_spec E v mb (rb.trans root) pb
  have atV : c.regs 84 = v.val := rc.trans (rb.trans root)
  have ptrAt : (c.arrs 212)[v.val]? = some (ptr (RowsAt s sign v)) := by
    rw [mc _ (by decide)]
    exact (E.signRow v).1
  have read := Exec.assign (r := 82)
    (eval_read (show (Expr.reg 84).eval w c = some v.val by simp [atV,show v.val < 2^w by omega])
      ptrAt (Nat.lt_of_le_of_lt (ptr_bound safe) (by omega)))
  let y := c.setReg 82 (ptr (RowsAt s sign v))
  obtain ⟨z,j,run,time,pz,mz,rz⟩ := outgoingLoop_spec E (RowsAt s sign v) (E.signRow v).2
    safe (u := y) mc rfl (streamSet pc (by decide) (by decide))
  have endRow : Stream M (pair o (dummy M) (row s sign r v))
      (last (dummy M) (row s sign r v)) z := by
    rw [row,pair_append,last_append]
    exact pz
  obtain ⟨t,finish,write,low,reg⟩ := finish_spec E mz endRow (fit.pair _ range)
  exact ⟨_,_,init.seq (parent.seq (read.seq (run.seq finish))),by
    rw [row,List.length_append,Expr.cost_read,Expr.cost_reg];omega,write,fit.close range,low,
    reg.trans (rz.trans atV)⟩

end DFlat.Ram.Flex
