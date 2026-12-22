import DFlat.Flat.SingleRead

namespace DFlat.Flat.Single
open Cartwheel Tree

abbrev Item := List Nat × Clauses × List Nat
abbrev Items := List Item

def Approved (p : Item) := Valid (ledger p.1) p.1.length p.2.1 p.2.2 (seed 41)
def Checked (xs : Items) := ∀ p ∈ xs, Approved p

def inspect (xs : Items) (codes : List Nat) :=
  (xs.zip codes).all fun t =>
    let p := t.1
    (run (ledger p.1) p.1.length p.2.1 p.2.2 64 (seed 41) t.2).isSome

theorem stop : Checked [] := by simp [Checked]

theorem advance {xs : Items} {codes : List Nat}
    (h : inspect xs codes = true)
    (tail : Checked (xs.drop codes.length)) : Checked xs := by
  induction codes generalizing xs with
  | nil => exact tail
  | cons c codes ih =>
    cases xs with
    | nil => exact stop
    | cons p xs =>
      simp only [inspect,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact tree c h.1
      · exact ih h.2 tail q m

def first (xs : Items) := xs.headD ([],[],[])

theorem big (xs : Items) (h : Approved (first xs)) (tail : Checked (xs.drop 1)) :
    Checked xs := by
  cases xs with
  | nil => exact stop
  | cons p xs =>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact h
    · exact tail _ m

end DFlat.Flat.Single
