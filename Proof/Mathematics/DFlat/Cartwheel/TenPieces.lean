import DFlat.Cartwheel.TenTable

/-! The stream is checked in independent chunks. No particular chunk
length has mathematical significance. -/
namespace DFlat.Cartwheel.Tree

abbrev Entry := List Nat × Clauses
def Certified (xs : List Entry) :=
  ∀ p ∈ xs, ∃ code, passes p.1 p.2 code = true

def checks (xs : List Entry) (codes : List Nat) :=
  (xs.zip codes).all fun p => passes p.1.1 p.1.2 p.2

theorem stop : Certified [] := by simp [Certified]

theorem chunk {xs : List Entry} {codes : List Nat} (h : checks xs codes = true)
    (tail : Certified (xs.drop codes.length)) : Certified xs := by
  induction codes generalizing xs with
  | nil => exact tail
  | cons a codes ih =>
    cases xs with
    | nil => exact stop
    | cons x xs =>
      simp only [checks,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|m
      · exact ⟨a,h.1⟩
      · exact ih h.2 tail p m

end DFlat.Cartwheel.Tree
