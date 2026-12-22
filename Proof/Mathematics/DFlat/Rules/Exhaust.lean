import DFlat.Rules.Period
import DFlat.Rules.Obstruction

namespace DFlat.Rules
open Classical

/-- A nonzero code proposes a conflict across a full degree-seven orbit.
Offset 10 exchanges the two rules; offset 20 exchanges the endpoints. -/
def wrap (a b : Rule) (code : Nat) : Bool :=
  if code = 0 then false else
  let (i,j) := if code ≥ 20 then (2,1) else (1,2)
  if code % 20 ≥ 10 then cross b a i j (code%10) else cross a b i j (code%10)

variable {V : Type} {G : Frame V} {u v : V} {P : Rule → Prop}

theorem wrap_false (cyc : Periodic G) {a b : Rule}
    (pa : Applies G u v a) (pb : Applies G u v b) (code : Nat) : wrap a b code = false := by
  obtain ⟨f,p⟩ := pa
  obtain ⟨g,q⟩ := pb
  have s := p.source.trans q.source.symm
  have t := p.target.trans q.target.symm
  unfold wrap
  split
  · rfl
  by_cases big : code ≥ 20 <;> simp only [big,↓reduceIte] <;> split
  · exact cross_false cyc q p t.symm s.symm _
  · exact cross_false cyc p q t s _
  · exact cross_false cyc q p s.symm t.symm _
  · exact cross_false cyc p q s t _

abbrev Codes := Nat → Nat → Nat

def allow (cs : Codes) (x y : Candidate) :=
  keep x y && !wrap x.rule y.rule (cs x.id y.id)

theorem filter_allow (cyc : Periodic G) (sound : ∀ r, P r → Applies G u v r)
    (cs : Codes) {x : Candidate} (hx : P x.rule) (ys : List Candidate) :
    total P (ys.filter (allow cs x)) = total P ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons]
    split
    · simp [ih]
    · next h =>
      have no : ¬ P y.rule := by
        intro hy
        exact h (by simp [allow,keep_both (sound _ hx) (sound _ hy),
          wrap_false cyc (sound _ hx) (sound _ hy)])
      simp [ih,sent,no]

def search (cs : Codes) (ps : List PC) : Nat → Nat → List Nat → List Candidate → Bool
  | _, 0, ids, _ => ps.any fun p => p.members == ids.reverse
  | 0, k+1, _, xs => decide (weight xs < k+1)
  | _+1, _+1, _, [] => true
  | fuel+1, k+1, ids, x::xs =>
    if weight (x::xs) < k+1 then true else
      search cs ps fuel (k+1) ids xs &&
      search cs ps fuel (k+1-x.rule.amount) (x.id::ids) (xs.filter (allow cs x))

def Active (rs : List Rule) (P : Rule → Prop) (i : Nat) :=
  ∃ r, rs[i]? = some r ∧ P r

theorem exhaustive (cyc : Periodic G) (sound : ∀ r, P r → Applies G u v r)
    {cs : Codes} {rs : List Rule} {ps : List PC} {k fuel : Nat}
    {xs : List Candidate} {ids : List Nat} (ok : search cs ps fuel k ids xs = true)
    (known : ∀ i ∈ ids, Active rs P i)
    (listed : ∀ c ∈ xs, rs[c.id]? = some c.rule)
    (enough : k ≤ total P xs) :
    ∃ p ∈ ps, ∀ i ∈ p.members, Active rs P i := by
  induction fuel generalizing k ids xs with
  | zero =>
    cases k with
    | zero =>
      obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ok
      exact ⟨p,hp,by simpa [beq_iff_eq.mp e] using known⟩
    | succ k =>
      have h : weight xs < k+1 := of_decide_eq_true ok
      exact False.elim ((Nat.not_lt.mpr (Nat.le_trans enough (total_le _))) h)
  | succ fuel ih =>
    cases k with
    | zero =>
      obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ok
      exact ⟨p,hp,by simpa [beq_iff_eq.mp e] using known⟩
    | succ k =>
      cases xs with
      | nil => simp at enough
      | cons x xs =>
        rw [search,ite_eq_right (Nat.not_lt.mpr (Nat.le_trans enough (total_le _)))] at ok
        have ok' := Bool.and_eq_true _ _ |>.mp ok
        rw [total_cons] at enough
        by_cases hx : P x.rule
        · rw [sent,ite_eq_left hx] at enough
          apply ih ok'.2
          · intro i hi
            rcases List.mem_cons.mp hi with rfl|h
            · exact ⟨_,listed x (.head _),hx⟩
            · exact known i h
          · exact fun c h => listed c (.tail _ (List.mem_filter.mp h).1)
          · rw [filter_allow cyc sound _ hx]
            omega
        · rw [sent,ite_eq_right hx,Nat.zero_add] at enough
          exact ih ok'.1 known (fun c h => listed c (.tail _ h)) enough

theorem aligned {xs : List Candidate} (h : xs.map Candidate.id = List.range xs.length) :
    ∀ x ∈ xs, (xs.map Candidate.rule)[x.id]? = some x.rule := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have tag : xs[i].id = i := by
    have t := congrArg (fun l : List Nat => l[i]?) h
    simpa [List.getElem?_map,hi] using t
  simp [tag,hi]

end DFlat.Rules
