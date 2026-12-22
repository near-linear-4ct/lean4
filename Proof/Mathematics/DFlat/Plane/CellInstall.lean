import DFlat.Plane.CellModes

/-! Install the chosen child requests. The parent face is left unchanged
when triangular and given a hub when quadrilateral or pentagonal. -/

namespace DFlat.Plane.Rotation.Laminar.CellModes
open Recurrence.Tree Tile

variable {n e f : Nat} {G : Rotation n e f} {L : List (List (Dart e))}
  {root : Fin (n+1)} {D : Domains n L} {cs : List (Part n L)} {c : Part n L}

private def capKind (len : Nat) : Kind := if len = 3 then 0 else if len = 4 then 3 else 4

private theorem capKind_size {len : Nat} (lo : 3 ≤ len) (hi : len ≤ 5) : rim (capKind len) = len := by
  have cases : len = 3 ∨ len = 4 ∨ len = 5 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

private theorem capKind_hub {len : Nat} (lo : 4 ≤ len) : hub (capKind len) = true := by
  by_cases four : len = 4
  · subst len; decide
  · rw [capKind,ite_eq_right (by omega : len ≠ 3),ite_eq_right four]
    decide

theorem install (d : Decomposition G L root D cs) (hc : c ∈ cs)
    (cuts : ∀ i : Label L, Cut G root i.val) (plans : Label L → RingRequest (Fin (n+1)))
    (valid : ∀ i ∈ c.kids, (plans i).Valid G i.val)
    (childHub : ∀ i ∈ c.kids, hub (plans i).kind = true → i.val.length = 5) :
    ∃ p : Placement G c, ∃ q : Requests p,
      (∀ i ∈ c.kids, ofRequests q i = plans i) ∧
      (∀ i, c.key = some i → q.drop i = none ∧ (4 ≤ i.val.length → hub (p.kind i) = true)) ∧
      (∀ i ∈ c.kids, hub (p.kind i) = true → i.val.length = 5) ∧
      (∀ i, c.key = some i → i.val.length = 3 → p.kind i = 0) ∧
      (∀ i, ¬ IncidentRing c i → q.drop i = none) := by
  classical
  have notChild (i : Label L) (key : c.key = some i) : i ∉ c.kids := by
    intro kid
    have self := ((d.direct c hc).1 i |>.mp kid).1
    rw [key] at self
    exact D.irrefl i self
  let fallback (i : Label L) : RingRequest (Fin (n+1)) :=
    ⟨capKind i.val.length,(D.first i).choose,none⟩
  have fallbackValid (i : Label L) : (fallback i).Valid G i.val := by
    refine ⟨capKind_size (cuts i).cycle.length (cuts i).size,?_,?_⟩
    · change (D.first i).choose ∈ i.val.map G.tail
      rw [← d.boundary i]
      exact (D.first i).choose_spec
    · intro y eq
      simp [fallback] at eq
  let selected (i : Label L) := if i ∈ c.kids then plans i else fallback i
  have selectedValid (i : Label L) : (selected i).Valid G i.val := by
    by_cases kid : i ∈ c.kids
    · simpa [selected,kid] using valid i kid
    · simpa [selected,kid] using fallbackValid i
  let p : Placement G c :=
    ⟨fun i => (selected i).kind,fun i => (selected i).start,
      fun i _ => (selectedValid i).size,fun i _ => (selectedValid i).start_on⟩
  let q : Requests p := ⟨fun i => (selected i).drop,by
    intro i y eq
    have kid : i ∈ c.kids := by
      by_cases h : i ∈ c.kids
      · exact h
      · simp [selected,h,fallback] at eq
    exact ⟨.inr kid,(selectedValid i).drop_ok y eq⟩⟩
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · intro i kid
    change selected i = plans i
    simp [selected,kid]
  · intro i key
    have no := notChild i key
    exact ⟨by simp [q,selected,no,fallback],fun lo => by
      simpa [p,selected,no,fallback] using capKind_hub lo⟩
  · intro i kid h
    exact childHub i kid (by simpa [p,selected,kid] using h)
  · intro i key three
    simp [p,selected,notChild i key,fallback,capKind,three]
  · intro i notIncident
    have no : i ∉ c.kids := fun kid => notIncident (.inr kid)
    simp [q,selected,no,fallback]

end DFlat.Plane.Rotation.Laminar.CellModes
