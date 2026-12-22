import Std

/-! Conditional expectations for §12 of arXiv:2603.24880v4.
Each ring requests a partition of the four colors and a Boolean decision
per component that it meets. Component numbers may appear more than once.
The tag lists used by the caller are deduplicated. Weights are integral,
scaled by 2^18. The inequalities also hold for repeated tags. -/

namespace DFlat.Simultaneous

structure Request where
  partition : Fin 3
  scope : List Nat
  want : Nat → Bool

abbrev Picks := Nat → Bool

def setBit (p : Picks) (i : Nat) (b : Bool) : Picks :=
  fun j => if j = i then b else p j

/-- Undecided visits contribute 1. Decided visits contribute 2 on agreement
and 0 on disagreement. With repeated visits, a correct choice for a component
may more than double a surviving score. -/
def score (w : Picks) (todo : List Nat) (p : Picks) : List Nat → Nat
  | [] => 1
  | i::is =>
    let rest := score w todo p is
    if i ∈ todo then rest else if p i = w i then 2 * rest else 0

variable {w p : Picks} {i : Nat} {l todo : List Nat}

theorem score_start (incl : ∀ j ∈ l, j ∈ todo) : score w todo p l = 1 := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    rw [score,ite_eq_left (incl j (by simp)), ih (by grind)]

theorem score_irrel (h : i ∉ l ∨ i ∈ todo) (b : Bool) :
    score w todo (setBit p i b) l = score w (i::todo) p l := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    have ht : i ∉ js ∨ i ∈ todo := by grind
    simp only [score,ih ht,setBit,List.mem_cons]
    by_cases hj : j = i
    · subst j
      have : i ∈ todo := by grind
      simp [this]
    · simp [hj]

theorem score_hit (hi : i ∉ todo) :
    score w (i::todo) p l ≤ score w todo (setBit p i (w i)) l ∧
    (i ∈ l → 2 * score w (i::todo) p l ≤ score w todo (setBit p i (w i)) l) := by
  induction l with
  | nil => simp [score]
  | cons j js ih =>
    by_cases hj : j = i
    · subst j
      simp only [score,List.mem_cons,hi,setBit, ↓reduceIte, true_or]
      omega
    · simp only [score,List.mem_cons,hj,Ne.symm hj,setBit, ↓reduceIte,false_or]
      split
      · exact ih
      · split
        · exact ⟨Nat.mul_le_mul_left 2 ih.1, fun e => by have := ih.2 e; omega⟩
        · simp

theorem score_average (w p : Picks) (i : Nat) (todo l : List Nat) :
    2 * score w (i::todo) p l ≤
    score w todo (setBit p i false) l + score w todo (setBit p i true) l := by
  by_cases h : i ∉ l ∨ i ∈ todo
  · rw [score_irrel h,score_irrel h]; omega
  have h2 := (score_hit (w:=w) (p:=p) (i:=i) (l:=l) (todo:=todo)
    (by grind)).2 (by grind)
  cases e : w i <;> rw [e] at h2 <;> omega

def accepts (q : Request) (p : Picks) : Bool := q.scope.all fun i => p i == q.want i

theorem score_end (w p : Picks) (l : List Nat) :
    score w [] p l = if l.all (fun i => p i == w i) then 2 ^ l.length else 0 := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [score,ih,List.not_mem_nil,↓reduceIte,List.all_cons,Bool.and_eq_true,
      beq_iff_eq,List.length_cons,Nat.pow_succ]
    split <;> split <;> grind

variable {α : Type} (q : α → Request)

def weight (q : Request) := 2^(18-q.scope.length)

def mass (todo : List Nat) (p : Picks) : List α → Nat
  | [] => 0
  | a::as => weight (q a) * score (q a).want todo p (q a).scope + mass todo p as

def incident (i : Nat) (as : List α) := as.filter fun a => (q a).scope.contains i

def prefer (i : Nat) (todo : List Nat) (p : Picks) (as : List α) : Bool :=
  decide (mass q todo (setBit p i false) (incident q i as) ≤
          mass q todo (setBit p i true) (incident q i as))

theorem local_to_global (as : List α) (todo : List Nat) (p : Picks) (i : Nat)
    (b : Bool) :
    mass q todo (setBit p i b) as + mass q todo (setBit p i (!b)) (incident q i as) =
    mass q todo (setBit p i (!b)) as + mass q todo (setBit p i b) (incident q i as) := by
  unfold incident
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : i ∈ (q a).scope
    · simp only [List.filter_cons,List.contains_iff_mem,h, ↓reduceIte,mass]
      omega
    · simp only [List.filter_cons,List.contains_iff_mem,h, ↓reduceIte,mass,
        score_irrel (i:=i) (Or.inl h)]
      omega

theorem prefer_good (as : List α) (todo : List Nat) (p : Picks) (i : Nat) :
    mass q (i::todo) p as ≤ mass q todo (setBit p i (prefer q i todo p as)) as := by
  have avg : 2 * mass q (i::todo) p as ≤
      mass q todo (setBit p i false) as + mass q todo (setBit p i true) as := by
    induction as with
    | nil => simp [mass]
    | cons a as ih =>
      simp only [mass]
      have := Nat.mul_le_mul_left (weight (q a)) (score_average (q a).want p i todo (q a).scope)
      rw [Nat.mul_add,Nat.mul_left_comm] at this
      omega
  have h := local_to_global q as todo p i false
  simp only [Bool.not_false] at h
  cases hq : prefer q i todo p as <;> simp [prefer] at hq <;> omega

def chooseBits (as : List α) : List Nat → Picks → Picks
  | [], p => p
  | i::todo, p => chooseBits as todo (setBit p i (prefer q i todo p as))

theorem chooseBits_mass (as : List α) (todo : List Nat) (p : Picks) :
    mass q todo p as ≤ mass q [] (chooseBits q as todo p) as := by
  induction todo generalizing p with
  | nil => exact Nat.le_refl _
  | cons i todo ih => exact Nat.le_trans (prefer_good q as todo p i) (ih _)

theorem mass_start (as : List α) (todo : List Nat) (p : Picks)
    (h : ∀ a ∈ as, ∀ i ∈ (q a).scope, i ∈ todo) : as.length ≤ mass q todo p as := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    rw [mass, score_start (h a (by simp)), List.length_cons,Nat.mul_one,Nat.add_comm as.length]
    exact Nat.add_le_add (Nat.pow_pos (by decide)) (ih (by grind))

theorem mass_end (as : List α) (p : Picks)
    (h : ∀ a ∈ as, (q a).scope.length ≤ 18) :
    mass q [] p as ≤ 2^18 * (as.filter (fun a => accepts (q a) p)).length := by
  induction as with
  | nil => simp [mass]
  | cons a as ih =>
    specialize ih (by grind)
    have he : weight (q a) * 2^(q a).scope.length = 2^18 := by
      rw [weight, ← Nat.pow_add, Nat.sub_add_cancel (h a (by simp))]
    simp only [accepts] at ih ⊢
    rw [mass,score_end,List.filter_cons]
    split
    · rw [List.length_cons,he]; omega
    · rw [Nat.mul_zero,Nat.zero_add]; exact ih

def group (as : List α) (c : Fin 3) := as.filter fun a => (q a).partition == c

def majority (as : List α) : Fin 3 :=
  let size := fun c => (group q as c).length
  if size 0 ≥ size 1 then (if size 0 ≥ size 2 then 0 else 2)
  else if size 1 ≥ size 2 then 1 else 2

theorem majority_size (as : List α) :
    as.length ≤ 3 * (group q as (majority q as)).length := by
  have h : as.length = (group q as 0).length + (group q as 1).length +
                       (group q as 2).length := by
    unfold group
    induction as with
    | nil => rfl
    | cons a as ih =>
      have : (q a).partition = 0 ∨ (q a).partition = 1 ∨ (q a).partition = 2 := by omega
      rcases this with e|e|e <;> simp [e] <;> omega
  unfold majority
  dsimp only
  split <;> split <;> omega

/-- Each chain is processed once, even if it meets many rings. -/
def distinct : List Nat → List Nat
  | [] => []
  | i::is => if i ∈ is then distinct is else i :: distinct is

@[simp] theorem mem_distinct {l : List Nat} {i : Nat} : i ∈ distinct l ↔ i ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons j js ih =>
    rw [distinct]; split <;> simp [ih] <;> grind

theorem nodup_distinct (l : List Nat) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons j js ih =>
    rw [distinct]; split <;> simp_all

theorem length_distinct (l : List Nat) : (distinct l).length ≤ l.length :=
  (nodup_distinct l).length_le_of_subset (fun _ h => mem_distinct.mp h)

def agenda (as : List α) := distinct (as.flatMap fun a => (q a).scope)

def decisions (as : List α) : Picks :=
  chooseBits q as (agenda q as) (fun _ => false)

def survivors (as : List α) : List α :=
  let v := group q as (majority q as)
  v.filter fun a => accepts (q a) (decisions q v)

/-- The denominator of p in Lemma 12.1. -/
abbrev factor : Nat := 3 * 2^18

theorem survivors_size (as : List α) (h : ∀ a ∈ as, (q a).scope.length ≤ 18) :
    as.length ≤ factor * (survivors q as).length := by
  let v := group q as (majority q as)
  have hv : ∀ a ∈ v, (q a).scope.length ≤ 18 :=
    fun a ha => h a (List.mem_filter.mp ha).1
  have step : v.length ≤ mass q [] (decisions q v) v := by
    exact Nat.le_trans (mass_start q _ _ _
      (fun a ha i hi => mem_distinct.mpr (List.mem_flatMap.mpr ⟨a,ha,hi⟩)))
      (chooseBits_mass q v (agenda q v) (fun _ => false))
  exact Nat.le_trans (majority_size q as) (by
    rw [show factor = 3 * 2^18 from rfl,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 (Nat.le_trans step (mass_end q v _ hv)))

theorem survivors_sublist (as : List α) : (survivors q as).Sublist as :=
  (List.filter_sublist).trans List.filter_sublist

theorem survivors_agree (as : List α) {a : α} (ha : a ∈ survivors q as) :
    (q a).partition = majority q as ∧
    ∀ i ∈ (q a).scope, decisions q (group q as (majority q as)) i = (q a).want i := by
  obtain ⟨hav,h⟩ := List.mem_filter.mp ha
  exact ⟨beq_iff_eq.mp (List.mem_filter.mp hav).2,
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h i hi)⟩

end DFlat.Simultaneous
