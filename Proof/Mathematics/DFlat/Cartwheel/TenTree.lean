import DFlat.Cartwheel.NineRules

/-!
A certificate is a preorder stream of bytes. A branch tests the degree
of a named slot. A leaf gives either an upper bound on charge or a clause
whose degree requirements are forced. All arithmetic is on Nat.
-/
namespace DFlat.Cartwheel.Tree
open Flow Rules

abbrev Clauses := List (List Nat)

def Conclusions (f : Nat → Nat) (cs : Clauses) :=
  ∀ clause ∈ cs, ¬∀ q ∈ clause, f (q/10) = q%10

def obey (f : Nat → Nat) (b : Nat) :=
  ∀ i, b.testBit i = true →
    if i%2 = 0 then f (i/20) ≤ i/2%10 else i/2%10 < f (i/20)

def atom (f : Nat → Nat) (i : Nat) :=
  if i%2 = 0 then f (i/20) ≤ i/2%10 else i/2%10 < f (i/20)

variable {f : Nat → Nat} {s : Nat} {i k : Nat}

theorem add_bit (ok : obey f s) {p : Nat} (h : atom f p) :
    obey f (s ||| (2^p)) := by
  intro i hi
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
  rcases hi with m | rfl
  · exact ok i m
  · exact h

theorem yes (h : k < 10) : atom f (20*i+2*k) ↔ f i ≤ k := by
  unfold atom
  rw [show (20*i+2*k)/20=i by omega,show (20*i+2*k)/2%10=k by omega,
    ite_eq_left (by omega)]

theorem no (h : k < 10) : atom f (20*i+2*k+1) ↔ k < f i := by
  unfold atom
  rw [show (20*i+2*k+1)/20=i by omega,show (20*i+2*k+1)/2%10=k by omega,
    ite_eq_right (by omega)]

def levels := [5,6,7,8]

def maskAt (r : Requirement) (k : Nat) :=
  if k < r.lo then 2^(20*r.label+2*k) else
    if r.hi ≤ k then 2^(20*r.label+2*k+1) else 0

def union (xs : List Nat) := xs.foldr (· ||| ·) 0

def mask (r : Requirement) := union (levels.map (maskAt r))

def forbidden (c : Charge) := union (c.req.map mask)

def safe (f : Nat → Nat) (m : Nat) := ∀ i, m.testBit i = true → ¬ atom f i

private theorem union_safe {α : Type} {xs : List α} {g : α → Nat}
    (p : ∀ x ∈ xs, safe f (g x)) : safe f (union (xs.map g)) := by
  induction xs with
  | nil => simp [safe,union]
  | cons x xs ih =>
    intro i hi
    simp only [List.map_cons,union,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at hi
    exact hi.elim (p x (.head _) i) (ih (fun a ha => p a (.tail _ ha)) i)

private theorem mask_safe {r : Requirement} (h : accepts f r) : safe f (mask r) := by
  apply union_safe
  intro k hk i hi
  have kl : k < 10 := by simp [levels] at hk; omega
  unfold maskAt at hi
  unfold accepts at h
  split at hi
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    subst i
    rw [yes kl]; omega
  split at hi
  · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hi
    subst i
    rw [no kl]; omega
  simp at hi

theorem live {c : Charge} (h : ∀ r ∈ c.req, accepts f r) (p : obey f s) :
    forbidden c &&& s = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  have a : safe f (forbidden c) := union_safe (fun x hx => mask_safe (h x hx))
  cases b : (forbidden c).testBit i
  · simp
  · have : s.testBit i = false :=
      Bool.eq_false_iff.mpr (fun e => a i b (p i e))
    simp [this]

abbrev Row := List (Nat × Nat)
def compileRow (xs : List Charge) : Row := xs.map (fun c => (forbidden c,c.weight))

def sum (s : Nat) : Row → Nat
  | [] => 0
  | x::xs => (if x.1 &&& s == 0 then x.2 else 0) + sum s xs

theorem upper (ok : obey f s) (xs : List Charge) :
    score f xs ≤ sum s (compileRow xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [score,compileRow,List.map_cons,sum]
    apply Nat.add_le_add _ ih
    split
    · next p => simp [live p ok]
    · exact Nat.zero_le _

abbrev Table := List (Nat × Row)

def upperTotal (s : Nat) : Table → Nat
  | [] => 0
  | r::rs => min r.1 (sum s r.2) + upperTotal s rs

def has (s : Nat) (q : Nat) :=
  let k := q%10
  let j := q/10
  (k == 5 || (5 < k && s.testBit (20*j+2*(k-1)+1))) &&
  (k == 9 || s.testBit (20*j+2*k))

theorem has_sound (lo : ∀ j, 5 ≤ f j) (hi : ∀ j, f j ≤ 9)
    (p : obey f s) {q : Nat} (e : has s q = true) : f (q/10) = q%10 := by
  simp only [has,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  have a : q%10 ≤ f (q/10) := by
    rcases e.1 with k|⟨k,t⟩
    · rw [k]; exact lo _
    have b := (no (by omega : q%10-1 < 10) (f:=f) (i:=q/10)).mp (p _ t)
    omega
  have b : f (q/10) ≤ q%10 := by
    rcases e.2 with k|t
    · rw [k]; exact hi _
    exact (yes (by omega : q%10 < 10)).mp (p _ t)
  omega

def killed (cs : Clauses) (s n : Nat) :=
  match cs[n]? with
  | none => false
  | some xs => xs.all (has s)

/-- 0 is a charge leaf, 1..200 split a threshold, 201..254 select
a blocker and 255 selects one by its index in the following byte. -/
def run (rows : Table) (goal : Nat) (cs : Clauses) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, s, code =>
    let tag := code%256
    let tail := code/256
    if tag = 0 then
      if upperTotal s rows < goal then some tail else none
    else if tag ≤ 200 then
      let id := tag-1
      let j := id/4
      let k := id%4+5
      match run rows goal cs fuel (s ||| (2^(20*j+2*k))) tail with
      | none => none
      | some t => run rows goal cs fuel (s ||| (2^(20*j+2*k+1))) t
    else
      if killed cs s (if tag = 255 then tail%256 else tag-201)
      then some (if tag = 255 then tail/256 else tail) else none

theorem run_sound {cs : Clauses} {rows : Table} {goal fuel code stop : Nat}
    (lo : ∀ j, 5 ≤ f j) (hi : ∀ j, f j ≤ 9) (p : obey f s)
    (alive : Conclusions f cs)
    (ok : run rows goal cs fuel s code = some stop) :
    ∃ b, obey f b ∧ upperTotal b rows < goal := by
  induction fuel generalizing s code stop with
  | zero => simp [run] at ok
  | succ fuel ih =>
    rw [run] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · exact ⟨s,p,by assumption⟩
      · contradiction
    split at ok
    · split at ok
      · contradiction
      · next t r =>
        by_cases h : f ((code%256-1)/4) ≤ (code%256-1)%4+5
        · exact ih (add_bit p ((yes (by omega)).mpr h)) r
        · exact ih (add_bit p ((no (by omega)).mpr (Nat.lt_of_not_ge h))) ok
    split at ok <;> split at ok <;> try contradiction
    all_goals
      rename_i eq
      unfold killed at eq
      split at eq
      · contradiction
      · next xs m =>
        exact False.elim (alive xs (List.mem_of_getElem? m)
          (fun q hq => has_sound lo hi p (List.all_eq_true.mp eq _ hq)))

end DFlat.Cartwheel.Tree
