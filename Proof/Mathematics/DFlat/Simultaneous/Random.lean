import DFlat.Simultaneous.Round

/-! §3.1, finite counting version. A protocol takes a state, chooses
one of three partitions and then flips a fair coin for each component.
An assignment can be padded by repeating a component label. Only the
last coin at a repeated label is used, leaving a uniform choice on
distinct components and a common sample-space size at every state. -/
namespace DFlat.Simultaneous.Chance
open Outside

variable {α : Type} {k : Nat}

def coins (f : Picks → Nat) : List Nat → Picks → Nat
  | [], p => f p
  | i::l, p => coins f l (setBit p i false) + coins f l (setBit p i true)

theorem coins_const (l : List Nat) (p : Picks) (c : Nat) :
    coins (fun _ => c) l p = 2^l.length * c := by
  induction l generalizing p with
  | nil => simp [coins]
  | cons i l ih => rw [coins,ih,ih,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,
      Nat.mul_two]

theorem coins_add (l : List Nat) (p : Picks) (f g : Picks → Nat) :
    coins (fun a => f a + g a) l p = coins f l p + coins g l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => simp only [coins,ih]; omega

theorem coins_mono (l : List Nat) (p : Picks) {f g : Picks → Nat}
    (h : ∀ a, f a ≤ g a) : coins f l p ≤ coins g l p := by
  induction l generalizing p with
  | nil => exact h p
  | cons i l ih => rw [coins,coins]; exact Nat.add_le_add (ih _) (ih _)

theorem coin_mass (l : List Nat) (p : Picks) (weight : Nat) (f : Picks → Nat) :
    coins (fun a => weight * f a) l p = weight * coins f l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => simp only [coins,ih,Nat.mul_add]

/-- At least a fraction 2^(-|scope|) of all assignments hit a request.
The bound remains valid if a component is visited repeatedly. -/
theorem target (scope : List Nat) (want : Picks) (l : List Nat) (p : Picks)
    (win : Picks → Nat) (ok : ∀ a, (∀ i ∈ scope, a i = want i) → 1 ≤ win a) :
    2^l.length * score want l p scope ≤ 2^scope.length * coins win l p := by
  induction l generalizing p with
  | nil =>
    rw [score_end,coins,List.length_nil,Nat.pow_zero,Nat.one_mul]
    split
    · rename_i h
      have yes := ok p (fun _ m => beq_iff_eq.mp (List.all_eq_true.mp h _ m))
      exact Nat.le_mul_of_pos_right _ yes
    · exact Nat.zero_le _
  | cons i l ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,coins,Nat.mul_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (score_average _ _ _ _ _))
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih _) (ih _)

structure State {α : Type} {k : Nat} (H : List α → Graph k) (r : α → Ring k) where
  pending : List α
  paint : Paint k
  good : Coloring (H pending) paint
  exterior : Exterior H r pending
  ready : ∀ a ∈ pending, DReducible (r a).g 25

variable {H : List α → Graph k} {r : α → Ring k}

namespace State
noncomputable section
open Classical

variable (s : State H r)

def tags : Tags (H s.pending) s.paint := Classical.choice (tags_exist _ _)
def todo (j : Fin 3) := (List.finRange k).map (s.tags.label j)

def moved (j : Fin 3) (p : Picks) := move s.tags j p

def left (j : Fin 3) (p : Picks) :=
  s.pending.filter fun a => decide (¬ (r a).level 0 (s.moved j p))

theorem sub (j p) : (s.left j p).Sublist s.pending := List.filter_sublist

theorem done (j p) : ∀ a ∈ s.pending, a ∉ s.left j p → (r a).level 0 (s.moved j p) := by
  simp [left]; grind

theorem extend (j p) :
    ∃ d, Keep (H s.pending) (s.moved j p) d ∧ Coloring (H (s.left j p)) d :=
  s.exterior.restore _ _ (List.Sublist.refl _) (s.sub j p) _
    (move_legal s.tags j p s.good).2 (s.done j p)

def next (j : Fin 3) (p : Picks) : State H r :=
  ⟨s.left j p,(s.extend j p).choose,(s.extend j p).choose_spec.2,
    s.exterior.restrict (s.sub j p),fun a m => s.ready a ((s.sub j p).subset m)⟩

theorem one (j p) :
    Path H r 1 s.pending s.paint (s.next j p).pending (s.next j p).paint :=
  .change (move_legal s.tags j p s.good).1 (move_legal s.tags j p s.good).2
    (.insert (s.sub j p) (s.done j p) (s.extend j p).choose_spec.1 (s.extend j p).choose_spec.2 .done)

def weighted (f : State H r → Nat) (j : Fin 3) :=
  coins (fun p => f (s.next j p)) (s.todo j) (fun _ => false)

def total (f : State H r → Nat) := s.weighted f 0 + s.weighted f 1 + s.weighted f 2

theorem choose_one (f : State H r → Nat) (j : Fin 3) : s.weighted f j ≤ s.total f := by
  unfold total
  match j with
  | 0 | 1 | 2 => omega

def reached (a : α) (d : Nat) (s : State H r) :=
  a ∉ s.pending ∨ d ≠ 0 ∧ (r a).level d s.paint

def bit (P : Prop) : Nat := if P then 1 else 0

theorem step (a : α) (d : Nat) (h : reached a (d+1) s) :
    3*2^k ≤ factor * s.total (fun t => bit (reached a d t)) := by
  have existsRequest : ∃ j, ∃ p : Picks, ∀ b : Picks, (∀ i ∈ (r a).border.map (s.tags.label j), b i = p i) →
      reached a d (s.next j b) := by
    by_cases m : a ∈ s.pending
    · have ex := s.exterior.disk _ (List.Sublist.refl _) a m
      have attain : ∃ c, Kempe (H s.pending) s.paint c ∧ (r a).level d c := by
        have g := (h.resolve_left (fun h => h m)).2
        rw [Ring.level,Extendible] at g
        rcases g with g|g
        · exact ⟨_,⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,fun _ => rfl⟩,g⟩
        obtain ⟨c,mv,_,good⟩ := g _ _ _ _ ex.1 ex.2 s.good rfl
        exact ⟨c,mv,good⟩
      obtain ⟨c,mv,good⟩ := attain
      obtain ⟨j,p,rfl⟩ := move_complete s.tags mv
      refine ⟨j,p,fun b agree => ?_⟩
      by_cases zero : d = 0
      · subst d
        left
        intro now
        have no := of_decide_eq_true (List.mem_filter.mp (show a ∈ s.left j b from now)).2
        apply no
        rw [Ring.level,moved,on_border _ _ _ _ p agree]
        exact good
      refine .inr ⟨zero,?_⟩
      have same := (s.extend j b).choose_spec.1.border (r a) ex
      change (r a).level d (s.extend j b).choose
      rw [Ring.level,← same]
      unfold moved
      rw [on_border _ _ _ _ p agree]
      exact good
    · exact ⟨0,(fun _ => false),fun b _ => .inl (fun inc => m ((s.sub 0 b).subset inc))⟩
  obtain ⟨j,p,hp⟩ := existsRequest
  let scope := (r a).border.map (s.tags.label j)
  let f := fun t : State H r => bit (reached a d t)
  have win := target scope p (s.todo j) (fun _ => false) (fun b => f (s.next j b))
    (by intro b eq; simp [f,bit,hp b eq])
  have incl : scope ⊆ s.todo j := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_finRange x)
  rw [score_start incl,Nat.mul_one,show (s.todo j).length = k by simp [todo]] at win
  have len : scope.length ≤ 18 := by rw [show scope.length = (r a).g.ring by
    exact (List.length_map (as := (r a).border) (f := s.tags.label j)).trans (r a).len]; exact (r a).short
  unfold factor
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 3 (Nat.le_trans win
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) len) (s.choose_one f j)))

end
end State
end DFlat.Simultaneous.Chance
