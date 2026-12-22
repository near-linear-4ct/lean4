import DFlat.Rules.Equality

namespace DFlat.Rules
open Classical Plane
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem leftSeven :
    cap 84 7 (candidates.tail.filter fun c => c.id != 29) = true := by decide +kernel

private theorem rightSeven :
    cap 84 7 (candidates.tail.filter fun c => c.id != 30) = true := by decide +kernel

private theorem filter_first : ((candidates.drop 7).filter (keep c0)).isEmpty = true :=
  by decide +kernel

private theorem skip_left (x : Candidate) (hx : x ∈ candidates.tail) (e : x.id = 29) :
    x.rule = rule016_1 := by
  have all : (candidates.tail.filter fun c => c.id == 29) = [c29] := rfl
  have m : x ∈ (candidates.tail.filter fun c => c.id == 29) := List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr e⟩
  rw [all] at m
  rw [List.mem_singleton.mp m]
  rfl

private theorem skip_right (x : Candidate) (hx : x ∈ candidates.tail) (e : x.id = 30) :
    x.rule = rule016_2 := by
  have all : (candidates.tail.filter fun c => c.id == 30) = [c30] := rfl
  have m : x ∈ (candidates.tail.filter fun c => c.id == 30) := List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr e⟩
  rw [all] at m
  rw [List.mem_singleton.mp m]
  rfl

variable {V : Type} {G : Frame V} {u v : V} {P : Rule → Prop}

private theorem absent {i : Nat} {xs : List Candidate}
    (h : ∀ c ∈ xs, c.id = i → ¬P c.rule) :
    total P (xs.filter fun c => c.id != i) = total P xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    specialize ih (fun a ha => h a (.tail _ ha))
    by_cases e : c.id = i
    · simp [e,ih,sent,h c (.head xs) e]
    · simp [e,ih]

theorem no_first (ex : ExactDegree G) (sound : ∀ r, P r → Applies G u v r)
    (h : ¬P rule001) : transfer rules P ≤ 7 := by
  rw [← projection]
  change total P (c0::candidates.tail) ≤ 7
  rw [total_cons,sent,ite_eq_right (show ¬P c0.rule from h),Nat.zero_add]
  by_cases p : P rule016_1
  · have t := cap_sound sound rightSeven
    rw [absent (fun c hc e q => incompatible ex (sound _ p)
      (sound _ ((skip_right c hc e) ▸ q)))] at t
    exact t
  · have t := cap_sound sound leftSeven
    rw [absent (fun c hc e q => p ((skip_left c hc e) ▸ q))] at t
    exact t

def FirstSeven (P : Rule → Prop) :=
  P rule001 ∧ P rule002_1 ∧ P rule002_2 ∧ P rule003_1 ∧ P rule003_2 ∧
  P rule004_1 ∧ P rule004_2

theorem equality (ex : ExactDegree G) (sound : ∀ r, P r → Applies G u v r)
    (h : transfer rules P = 8) : FirstSeven P := by
  have first : P rule001 := by
    apply Classical.byContradiction
    intro no
    have := no_first ex sound no
    omega
  have rem := filter_keep sound (x := c0) first (candidates.drop 7)
  rw [List.isEmpty_iff.mp filter_first,total_nil] at rem
  rw [← projection] at h
  change total P (c0::c1::c2::c3::c4::c5::c6::candidates.drop 7) = 8 at h
  simp only [total_cons,← rem] at h
  change sent P rule001 + (sent P rule002_1 + (sent P rule002_2 +
    (sent P rule003_1 + (sent P rule003_2 + (sent P rule004_1 + (sent P rule004_2 + 0)))))) = 8 at h
  have n1 : rule001.amount = 2 := rfl
  have n2 : rule002_1.amount = 1 := rfl
  have n3 : rule002_2.amount = 1 := rfl
  have n4 : rule003_1.amount = 1 := rfl
  have n5 : rule003_2.amount = 1 := rfl
  have n6 : rule004_1.amount = 1 := rfl
  have n7 : rule004_2.amount = 1 := rfl
  simp only [sent,ite_eq_left first,n1,n2,n3,n4,n5,n6,n7] at h
  unfold FirstSeven
  grind

end DFlat.Rules
