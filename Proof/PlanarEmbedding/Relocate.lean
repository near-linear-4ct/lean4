module

public import ComponentsRam

/-! Relocate a fixed program away from the caller's arrays and registers.
Only literal register/array identifiers change. The word argument and
exact cost of each execution are preserved. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute

def upExpr (base : ℕ) : Expr → Expr
  | .const n => .const n
  | .reg r => .reg (base+r)
  | .read a i => .read (base+a) (upExpr base i)
  | .readMin a i c => .readMin (base+a) (upExpr base i) (upExpr base c)
  | .len a => .len (base+a)
  | .op op a b => .op op (upExpr base a) (upExpr base b)

def call (base : ℕ) : Cmd → Cmd
  | .skip => .skip
  | .assign r e => .assign (base+r) (upExpr base e)
  | .write a i v => .write (base+a) (upExpr base i) (upExpr base v)
  | .alloc a e => .alloc (base+a) (upExpr base e)
  | .seq P Q => .seq (call base P) (call base Q)
  | .ite e P Q => .ite (upExpr base e) (call base P) (call base Q)
  | .while e P => .while (upExpr base e) (call base P)

def view (base : ℕ) (s : State) : State :=
  ⟨fun i => s.regs (base+i),fun i => s.arrs (base+i)⟩

theorem upExpr_cost (b : ℕ) (e : Expr) : (upExpr b e).cost = e.cost := by
  induction e <;> simp [upExpr,Expr.cost, *]

theorem upExpr_eval (b w : ℕ) (s : State) (e : Expr) :
    (upExpr b e).eval w s = e.eval w (view b s) := by
  induction e <;> simp only [upExpr,Expr.eval, *] <;> rfl

private theorem view_reg (b : ℕ) (s : State) (r v : ℕ) :
    view b (s.setReg (b+r) v) = (view b s).setReg r v := by
  ext <;> simp [view,State.setReg,Function.update_apply]

private theorem view_arr (b : ℕ) (s : State) (a : ℕ) (l : List ℕ) :
    view b (s.setArr (b+a) l) = (view b s).setArr a l := by
  ext <;> simp [view,State.setArr,Function.update_apply]

theorem call_exec {w k : ℕ} {P : Cmd} {s t : State} (run : Exec w P s t k)
    (b : ℕ) (a : State) (eq : view b a = s) :
    ∃ z, Exec w (call b P) a z k ∧ view b z = t := by
  induction run generalizing a with
  | skip => exact ⟨_,Exec.skip _,eq⟩
  | @assign r e s v h =>
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.assign (r := b+r) ((upExpr_eval b w a e).trans h),view_reg b a r v⟩
  | @write j i v s m u h q room =>
    subst s
    rw [← upExpr_cost b i,← upExpr_cost b v]
    exact ⟨_,Exec.write (a := b+j) ((upExpr_eval b w a i).trans h) ((upExpr_eval b w a v).trans q)
      room,view_arr b a j _⟩
  | @alloc j e s m h =>
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.alloc (a := b+j) ((upExpr_eval b w a e).trans h),view_arr b a j _⟩
  | seq _ _ ih jh =>
    obtain ⟨u,e,x⟩ := ih a eq
    obtain ⟨z,f,y⟩ := jh u x
    exact ⟨_,e.seq f,y⟩
  | @ite_true e _ _ s _ _ _ h nz _ ih =>
    obtain ⟨u,p,q⟩ := ih a eq
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.ite_true ((upExpr_eval b w a e).trans h) nz p,q⟩
  | @ite_false e _ _ s _ _ h _ ih =>
    obtain ⟨u,p,q⟩ := ih a eq
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.ite_false ((upExpr_eval b w a e).trans h) p,q⟩
  | @while_false e _ s h =>
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.while_false ((upExpr_eval b w a e).trans h),rfl⟩
  | @while_true e _ s _ _ _ _ _ h nz _ _ ih jh =>
    obtain ⟨u,p,x⟩ := ih a eq
    obtain ⟨z,f,y⟩ := jh u x
    subst s
    rw [← upExpr_cost b e]
    exact ⟨_,Exec.while_true ((upExpr_eval b w a e).trans h) nz p f,y⟩

theorem call_keep {w k b : ℕ} {P : Cmd} {s t : State} (run : Exec w (call b P) s t k)
    (i : ℕ) (low : i < b) : t.regs i = s.regs i ∧ t.arrs i = s.arrs i := by
  have fact : i ∉ (call b P).writtenRegs ∧ i ∉ (call b P).writtenArrs := by
    clear run
    induction P <;> simp only [call,Cmd.writtenRegs,Cmd.writtenArrs,Finset.mem_union,
      Finset.notMem_empty,Finset.mem_singleton,not_or] <;> grind
  exact ⟨run.regs_eq_of_not_mem_writtenRegs fact.1,run.arrs_eq_of_not_mem_writtenArrs fact.2⟩

end DFlat.Ram.Parts
