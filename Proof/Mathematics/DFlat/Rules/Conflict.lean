import DFlat.Rules.Apply

/-!
A certificate of incompatibility follows a common sequence of darts from
the arrow to two vertices requiring disjoint degree intervals. Walking
through a gap (or off the end of a certificate) cannot prove a conflict.
-/
namespace DFlat.Rules
open Classical

inductive Move where
  | rev | next | prev

def clash (a b : Row) : Bool :=
  (a.hi != 0 && a.hi < b.lo) || (b.hi != 0 && b.hi < a.lo)

theorem clash_false {a b : Row} {n : Nat} (x : a.allows n) (y : b.allows n) :
    clash a b = false := by
  unfold Row.allows at x y
  simp [clash]
  omega

def test (a b : Rule) : List Move → Nat → Nat → Nat → Nat → Bool
  | [],i,_,k,_ => clash (a.row i) (b.row k)
  | .rev::ps,i,j,k,l => test a b ps j i l k
  | m::ps,i,j,k,l =>
    let back := match m with | .prev => true | _ => false
    let w := a.spin back i j
    let z := b.spin back k l
    w != 0 && z != 0 && test a b ps i w k z

variable {V : Type} {G : Frame V} {u v : V} {a b : Rule} {f g : Nat → V}

theorem test_false (p : Match G u v a f) (q : Match G u v b g)
    (ms : List Move) {i j k l : Nat} (x : f i = g k) (y : f j = g l)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    test a b ms i j k l = false := by
  induction ms generalizing i j k l with
  | nil =>
    have t := p.degree i
    rw [x] at t
    exact clash_false t (q.degree k)
  | cons m ms ih =>
    have step (dir : Bool) (ha : a.spin dir i j ≠ 0) (hb : b.spin dir k l ≠ 0) :
        test a b ms i (a.spin dir i j) k (b.spin dir k l) = false := by
      have e := p.face dir i j hj ha
      rw [x,y] at e
      exact ih x (Frame.forced e (q.face dir k l hl hb)) hi ha hk hb
    cases m with
    | rev => exact ih y x hj hi hl hk
    | next =>
      by_cases ha : a.spin false i j = 0
      · simp [test,ha]
      by_cases hb : b.spin false k l = 0
      · simp [test,hb]
      simp [test,step false ha hb]
    | prev =>
      by_cases ha : a.spin true i j = 0
      · simp [test,ha]
      by_cases hb : b.spin true k l = 0
      · simp [test,hb]
      simp [test,step true ha hb]

/-- A row of proposed conflict witnesses, indexed by candidate id.
A missing witness or a bad id merely forgoes a possible pruning step. -/
structure Candidate where
  rule : Rule
  id : Nat
  paths : List (List Move)

def keep (a b : Candidate) : Bool :=
  !test a.rule b.rule ((a.paths[b.id]?).getD []) 1 2 1 2

theorem keep_both {x y : Candidate}
    (a : Applies G u v x.rule) (b : Applies G u v y.rule) : keep x y = true := by
  obtain ⟨f,p⟩ := a
  obtain ⟨g,q⟩ := b
  unfold keep
  rw [test_false p q _ (p.source.trans q.source.symm) (p.target.trans q.target.symm)
    (by decide) (by decide) (by decide) (by decide)]
  rfl

def weight (xs : List Candidate) := (xs.map fun a => a.rule.amount).sum

def cap : Nat → Nat → List Candidate → Bool
  | _, _, [] => true
  | 0, bound, xs => decide (weight xs ≤ bound)
  | fuel+1, bound, x::xs =>
    if weight (x::xs) ≤ bound then true else
    x.rule.amount ≤ bound && cap fuel bound xs &&
      cap fuel (bound-x.rule.amount) (xs.filter (keep x))

variable {P : Rule → Prop}

noncomputable def total (P : Rule → Prop) (xs : List Candidate) :=
  transfer (xs.map Candidate.rule) P

@[simp] theorem total_nil : total P [] = 0 := rfl
@[simp] theorem total_cons (x : Candidate) (xs : List Candidate) :
    total P (x::xs) = sent P x.rule + total P xs := by
  simp [total,transfer]

theorem total_le (xs : List Candidate) : total P xs ≤ weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons]
    exact Nat.add_le_add (by simp [sent]; split <;> omega) ih

theorem filter_keep (sound : ∀ r, P r → Applies G u v r) {x : Candidate}
    (hx : P x.rule) (ys : List Candidate) : total P (ys.filter (keep x)) = total P ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons]
    split
    · simp [ih]
    · next h =>
      have no : ¬P y.rule := fun hy => h (keep_both (sound _ hx) (sound _ hy))
      simp [ih,sent,no]

theorem cap_sound (sound : ∀ r, P r → Applies G u v r)
    {k bound : Nat} {xs : List Candidate} (ok : cap k bound xs = true) :
    total P xs ≤ bound := by
  induction k generalizing bound xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons => exact Nat.le_trans (total_le _) (of_decide_eq_true ok)
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [cap] at ok
      split at ok
      · exact Nat.le_trans (total_le _) (by assumption)
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [total_cons]
      by_cases h : P x.rule
      · have t := ih ok.2
        rw [filter_keep sound h] at t
        rw [sent,ite_eq_left h]
        omega
      · simpa [sent,h] using ih ok.1.2

end DFlat.Rules
