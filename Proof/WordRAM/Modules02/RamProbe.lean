import RamChooser

/-! Finite branching on word-RAM expressions. The index type ranges over
all problem instances and states. The syntax tree and its running-time
constant are fixed before the instance, including the word size, is chosen.
Leaves may deliver symbolic data such as lists of vertex expressions. -/
namespace DFlat.Ram.Probe
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

structure Model (ι : Type) where
  s : ι → State
  w : ι → ℕ
  wide : ∀ i, 1 < 2^(w i)

variable {ι α β : Type} {P Q : ι → Prop} {M : Model ι}
    {R : ι → α → Prop} {S : ι → β → Prop}

def Has (M : Model ι) (i : ι) (e : Expr) (v : ℕ) := e.eval (M.w i) (M.s i) = some v

inductive Plan (M : Model ι) (R : ι → α → Prop) : (ι → Prop) → Prop
  | leaf {P : ι → Prop} (a : α) (ok : ∀ i, P i → R i a) : Plan M R P
  | test {P : ι → Prop} (e : Expr) (u : ι → ℕ) (ok : ∀ i, P i → Has M i e (u i))
      (zero : Plan M R (fun i => P i ∧ u i = 0))
      (nonzero : Plan M R (fun i => P i ∧ u i ≠ 0)) : Plan M R P

def Realizes (M : Model ι) (P : ι → Prop) (post : ι → State → Prop) :=
  ∃ program : Cmd, ∃ bound : ℕ, ∀ i, P i →
    ∃ t k, Exec (M.w i) program (M.s i) t k ∧ k ≤ bound ∧ post i t

theorem Plan.restrict (p : Plan M R P) (sub : ∀ i, Q i → P i) : Plan M R Q := by
  induction p generalizing Q with
  | leaf a ok => exact .leaf a (fun i h => ok i (sub i h))
  | test e u ok _ _ left right =>
    exact .test e u (fun i h => ok i (sub i h))
      (left fun i h => ⟨sub i h.1,h.2⟩) (right fun i h => ⟨sub i h.1,h.2⟩)

theorem Plan.bind (p : Plan M R P)
    (k : ∀ a, Plan M S (fun i => P i ∧ R i a)) : Plan M S P := by
  induction p with
  | leaf a ok => exact (k a).restrict fun i h => ⟨h,ok i h⟩
  | test e u ok _ _ left right =>
    exact .test e u ok
      (left fun a => (k a).restrict fun _ h => ⟨h.1.1,h.2⟩)
      (right fun a => (k a).restrict fun _ h => ⟨h.1.1,h.2⟩)

theorem Plan.map (p : Plan M R P) (f : α → β)
    (k : ∀ i a, P i → R i a → S i (f a)) : Plan M S P :=
  p.bind fun a => .leaf (f a) fun i h => k i a h.1 h.2

theorem Plan.compile (p : Plan M R P) {post : ι → State → Prop}
    (leaf : ∀ a, Realizes M (fun i => P i ∧ R i a) post) :
    Realizes M P post := by
  induction p with
  | leaf a ok =>
    obtain ⟨c,b,h⟩ := leaf a
    exact ⟨c,b,fun i hp => h i ⟨hp,ok i hp⟩⟩
  | test e u ok _ _ left right =>
    obtain ⟨c,b,h⟩ := left (by
      intro a
      obtain ⟨c,b,r⟩ := leaf a
      exact ⟨c,b,fun i p => r i ⟨p.1.1,p.2⟩⟩)
    obtain ⟨d,f,g⟩ := right (by
      intro a
      obtain ⟨c,b,r⟩ := leaf a
      exact ⟨c,b,fun i p => r i ⟨p.1.1,p.2⟩⟩)
    refine ⟨.ite e d c,e.cost + max b f,?_⟩
    intro i hi
    by_cases z : u i = 0
    · obtain ⟨t,k,j,le,out⟩ := h i ⟨hi,z⟩
      have s := ok i hi
      rw [z] at s
      exact ⟨_,_,Exec.ite_false s j,by omega,out⟩
    · obtain ⟨t,k,j,le,out⟩ := g i ⟨hi,z⟩
      exact ⟨_,_,Exec.ite_true (ok i hi) z j,by omega,out⟩

def Known (M : Model ι) (P : ι → Prop) (b : ι → Bool) :=
  Plan M (fun i v => b i = v) P

def Word (M : Model ι) (P : ι → Prop) (v : ι → ℕ) :=
  Plan M (fun i e => Has M i e (v i)) P

variable {b d : ι → Bool} {u v : ι → ℕ}

theorem Known.branch (p : Known M P b)
    (yes : Plan M R (fun i => P i ∧ b i = true))
    (no : Plan M R (fun i => P i ∧ b i = false)) : Plan M R P := by
  apply Plan.bind p
  rintro (_|_)
  · exact no
  · exact yes

theorem Known.fixed (M : Model ι) (P : ι → Prop) (b : Bool) : Known M P (fun _ => b) :=
  .leaf b fun _ _ => rfl

theorem Known.mono (p : Known M P b) (sub : ∀ i, Q i → P i) : Known M Q b :=
  Plan.restrict p sub

theorem Known.op (p : Known M P b) (q : Known M P d) (f : Bool → Bool → Bool) :
    Known M P (fun i => f (b i) (d i)) := by
  refine Plan.bind p fun a => Plan.map (q.mono fun _ h => h.1) (f a) ?_
  intro i z h e
  simp only [h.2,e]

theorem Known.congr (p : Known M P b) (eq : ∀ i, P i → b i = d i) : Known M P d :=
  Plan.map p id (fun i _ h m => (eq i h).symm.trans m)

theorem Word.mono (p : Word M P u) (sub : ∀ i, Q i → P i) : Word M Q u :=
  Plan.restrict p sub

theorem Word.eq (p : Word M P u) (q : Word M P v) :
    Known M P (fun i => decide (u i = v i)) := by
  refine Plan.bind p fun a => Plan.bind (q.mono (fun _ h => h.1)) fun z => ?_
  refine .test (.op .eq a z) (fun i => if u i = v i then 1 else 0) ?_ (.leaf false ?_) (.leaf true ?_)
  · intro i h
    exact (eval_op h.1.2 h.2).trans (binop_eq (M.wide i))
  · intro i h
    have h := h.2; split at h <;> simp_all
  · intro i h
    have h := h.2; split at h <;> simp_all

theorem Word.read (p : Word M P u) (a : Arr)
    (data : ∀ i, P i → ((M.s i).arrs a)[u i]? = some (v i))
    (fits : ∀ i, P i → v i < 2^(M.w i)) : Word M P v :=
  Plan.map p (Expr.read a) fun i _ h he => eval_read he (data i h) (fits i h)

theorem Word.store (p : Word M P u) (r : Reg) :
    Realizes M P (fun i t => t = (M.s i).setReg r (u i)) :=
  Plan.compile p (fun a => ⟨.assign r a,a.cost+1,fun _ h =>
    ⟨_,_,Exec.assign h.2,le_rfl,rfl⟩⟩)

end DFlat.Ram.Probe
