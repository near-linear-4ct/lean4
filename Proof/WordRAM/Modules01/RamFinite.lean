import RamBoolProbe
import RamListProbe

/-! Reading uniformly bounded scalar data makes arbitrary fixed
lookups available by finite case distinction. No computation rule
for the lookup is trusted. -/
namespace DFlat.Ram.Probe
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
variable {ι α β γ : Type} {M : Model ι} {P Q : ι → Prop} {x : ι → α} {y : ι → β}

def Fixed (M : Model ι) (P : ι → Prop) (x : ι → α) :=
  Plan M (fun i a => x i = a) P

theorem Fixed.const (a : α) : Fixed M P (fun _ => a) := .leaf a (fun _ _ => rfl)

theorem Fixed.mono (p : Fixed M P x) (sub : ∀ i, Q i → P i) : Fixed M Q x :=
  Plan.restrict p sub

theorem Fixed.map (p : Fixed M P x) (f : α → β) : Fixed M P (fun i => f (x i)) :=
  Plan.map p f fun _ _ _ e => congrArg f e

theorem Fixed.op (p : Fixed M P x) (q : Fixed M P y) (f : α → β → γ) :
    Fixed M P (fun i => f (x i) (y i)) := by
  apply Plan.bind p
  intro a
  exact Plan.map (q.mono fun _ h => h.1) (f a) (fun i b h e => congrArg₂ f h.2 e)

theorem Fixed.congr {z : ι → α} (p : Fixed M P x) (eq : ∀ i, P i → x i = z i) : Fixed M P z :=
  Plan.map p id fun i _ h e => (eq i h).symm.trans e

theorem Fixed.list (l : List α) {f : ι → α → β}
    (all : ∀ a ∈ l, Fixed M P (fun i => f i a)) :
    Fixed M P (fun i => l.map (f i)) := by
  induction l with
  | nil => exact .const []
  | cons a l ih =>
    exact (all a List.mem_cons_self).op (ih fun b m => all b (.tail _ m)) List.cons

theorem Fixed.vector {k : ℕ} {f : ι → Fin k → α}
    (all : ∀ j, Fixed M P (fun i => f i j)) : Fixed M P f := by
  induction k with
  | zero =>
    refine .leaf (fun j => Fin.elim0 j) ?_
    intro i _
    funext j
    exact Fin.elim0 j
  | succ k ih =>
    have tail := ih (f:=fun i j => f i j.succ) (fun j => all j.succ)
    apply ((all 0).op tail (fun a t => Fin.cons a t)).congr
    intro i _
    funext j
    cases j using Fin.cases <;> simp

theorem Word.finite {v : ι → ℕ} (read : Word M P v) {k : ℕ}
    (bound : ∀ i, P i → v i ≤ k) (size : ∀ i, P i → k < 2^(M.w i)) :
    Fixed M P v := by
  induction k generalizing P with
  | zero => exact .leaf 0 fun i h => Nat.eq_zero_of_le_zero (bound i h)
  | succ k ih =>
    apply (read.eq (Word.const (k+1) size)).branch
    · exact .leaf (k+1) (fun i h => of_decide_eq_true h.2)
    · exact ih (read.mono fun _ h => h.1) (fun i h => by
        have := bound i h.1
        have := of_decide_eq_false h.2
        omega) (fun i h => by have := size i h.1;omega)

theorem Fixed.word {v : ι → ℕ} (p : Fixed M P v) (fits : ∀ i, P i → v i < 2^(M.w i)) :
    Word M P v := by
  apply Plan.map p Expr.const
  intro i a h e
  rw [← e]
  exact eval_const (fits i h)

theorem Word.plus {v u : ι → ℕ} (p : Word M P v) (q : Word M P u)
    (fits : ∀ i, P i → v i + u i < 2^(M.w i)) : Word M P fun i => v i + u i := by
  refine Plan.bind p fun a => Plan.map (q.mono fun _ h => h.1) (Expr.op .add a) ?_
  intro i b h u
  exact (eval_op h.2 u).trans (binop_add (fits i h.1))

theorem Word.addConst {v : ι → ℕ} (p : Word M P v) (k : ℕ)
    (fits : ∀ i, P i → v i + k < 2^(M.w i)) : Word M P fun i => v i + k :=
  p.plus (Word.const k fun i h => Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (fits i h)) fits

theorem Word.bit {b : ι → Bool} (p : Word M P (fun i => (b i).toNat)) : Fixed M P b :=
  (p.eq (Word.const 1 fun _ _ => M.wide _)).congr fun i _ => by cases b i <;> rfl

theorem Fixed.block {xs : ι → List ℕ} (p : Fixed M P xs)
    (fits : ∀ i, P i → ∀ x ∈ xs i, x < 2^(M.w i)) : Block M P xs := by
  apply Plan.map p (List.map Expr.const)
  intro i l h eq
  rw [← eq]
  have fit := fits i h
  generalize xs i = a at fit ⊢
  clear eq
  induction a with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (eval_const (fit _ List.mem_cons_self))
      (ih fun x m => fit x (.tail _ m))

#print axioms Word.finite
#print axioms Fixed.block
end DFlat.Ram.Probe
