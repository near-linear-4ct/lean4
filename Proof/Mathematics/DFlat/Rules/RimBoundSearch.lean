import DFlat.Rules.RimBound
import DFlat.Rules.RimBoundData
import DFlat.Rules.Propagation
import DFlat.Rules.Rim

namespace DFlat.Rules.Rim
open Plane Propagation
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def fits (r : Row) (d : Nat) : Bool :=
  min r.lo 9 ≤ d && (r.hi == 0 || d ≤ r.hi)

theorem fits_degree {r : Row} {d : Nat} (h : r.allows d) : fits r (min d 9) = true := by
  unfold Row.allows at h
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

def possible (a x b : Nat) (r : Rule) :=
  fits (r.row 1) x && fits (r.row 2) 9 &&
    ((r.spin true 2 1 == 0 || fits (r.row (r.spin true 2 1)) a) &&
     (r.spin false 2 1 == 0 || fits (r.row (r.spin false 2 1)) b))

noncomputable def low (a x b : Nat) :=
  let k := rimBound a x b
  4 ≤ k || search codes (actual ++ clashes) 84 (k+1) []
    (candidates.filter fun c => possible a x b c.rule)

theorem lowChecked :
    (List.range' 5 5).all (fun a => (List.range' 5 5).all fun x =>
      (List.range' 5 5).all (low a x)) = true := by decide +kernel

theorem low_all {A X B : Nat} (l : 5 ≤ A) (m : 5 ≤ X) (r : 5 ≤ B) :
    low (min A 9) (min X 9) (min B 9) = true := by
  have h := lowChecked
  simp only [List.all_eq_true] at h
  have mem (n : Nat) (p : 5 ≤ n) : min n 9 ∈ List.range' 5 5 :=
    List.mem_range'.mpr ⟨min n 9-5,by omega,by omega⟩
  exact h _ (mem A l) _ (mem X m) _ (mem B r)

variable {n e f : Nat} {M : Plane.Rotation n e f} {t : M.Triangulated}
  {a x b y : Fin (n+1)}

theorem possible_of_applies (d : 9 ≤ t.graph.degree y)
    (L : Rotation.Turn M y a x) (R : Rotation.Turn M y x b)
    {r : Rule} (p : Applies (Rotation.frame t) x y r) :
    possible (min (t.graph.degree a) 9) (min (t.graph.degree x) 9)
      (min (t.graph.degree b) 9) r = true := by
  obtain ⟨g,h⟩ := p
  have deg (j) : fits (r.row j) (min (t.graph.degree (g j)) 9) = true :=
    fits_degree (h.degree j)
  simp only [possible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [← h.source]
    exact deg 1
  · simpa only [h.target,Nat.min_eq_right d] using deg 2
  · by_cases z : r.spin true 2 1 = 0
    · exact .inl z
    have q : Rotation.Turn M (g 2) (g (r.spin true 2 1)) (g 1) :=
      h.face true 2 1 (by decide) z
    rw [h.target,h.source] at q
    rw [← q.prev t L]
    exact .inr (deg _)
  · by_cases z : r.spin false 2 1 = 0
    · exact .inl z
    have q : Rotation.Turn M (g 2) (g 1) (g (r.spin false 2 1)) :=
      h.face false 2 1 (by decide) z
    rw [h.target,h.source] at q
    rw [← q.next t R]
    exact .inr (deg _)

theorem prune {P : Rule → Prop} {A X B : Nat}
    (safe : ∀ r, P r → possible A X B r = true) (xs : List Candidate) :
    total P (xs.filter fun c => possible A X B c.rule) = total P xs := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    rw [List.filter_cons]
    split
    · simp [ih]
    · next he =>
      have no : ¬P c.rule := fun p => he (safe c.rule p)
      simp [ih,sent,no]

theorem low_force (d : 9 ≤ t.graph.degree y)
    (L : Rotation.Turn M y a x) (R : Rotation.Turn M y x b)
    (la : 5 ≤ t.graph.degree a) (lx : 5 ≤ t.graph.degree x) (lb : 5 ≤ t.graph.degree b)
    (lt : rimBound (min (t.graph.degree a) 9) (min (t.graph.degree x) 9)
      (min (t.graph.degree b) 9) < 4)
    (excess : (rimBound (min (t.graph.degree a) 9) (min (t.graph.degree x) 9)
      (min (t.graph.degree b) 9) : Int) < phi t x y) :
    ∃ p ∈ actual ++ clashes, Live t x y p := by
  have h := low_all la lx lb
  unfold low at h
  have ok := (Bool.or_eq_true _ _ |>.mp h).resolve_left (fun e =>
    Nat.not_le.mpr lt (of_decide_eq_true e))
  unfold Live
  rw [← projection]
  apply exhaustive (Rotation.periodic t) (u := x) (v := y) (fun _ p => p) ok (by simp)
  · exact fun c hc => aligned tags c (List.mem_filter.mp hc).1
  · rw [prune (fun _ h => possible_of_applies d L R h)]
    unfold total
    rw [projection]
    unfold phi at excess
    omega

end DFlat.Rules.Rim
