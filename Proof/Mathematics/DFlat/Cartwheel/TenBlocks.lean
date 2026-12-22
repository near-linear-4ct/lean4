import DFlat.Cartwheel.TenNet
import DFlat.Cartwheel.TenPieces

namespace DFlat.Cartwheel.Tree

def target (w : List Nat) : Int :=
  10 * (w.length : Int) - 60 + if w.all (· ≤ 6) then 0 else 1

abbrev Build := List Nat → Ledger

def Complete (make : Build) (xs : List Entry) :=
  ∀ p ∈ xs, Valid (make p.1) (target p.1) p.2 0

def many (make : Build) (xs : List Entry) (codes : List Nat) :=
  (xs.zip codes).all fun p =>
    (readNet (make p.1.1) (target p.1.1) p.1.2 64 0 p.2).isSome

theorem endOf (make : Build) : Complete make [] := by simp [Complete]

theorem several {make : Build} {xs : List Entry} {codes : List Nat}
    (h : many make xs codes = true)
    (tail : Complete make (xs.drop codes.length)) : Complete make xs := by
  induction codes generalizing xs with
  | nil => exact tail
  | cons c codes ih =>
    cases xs with
    | nil => exact endOf _
    | cons p xs =>
      simp only [many,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact tree c h.1
      · exact ih h.2 tail q m

def head (xs : List Entry) := xs.headD ([],[])

theorem big {make : Build} (xs : List Entry)
    (first : Valid (make (head xs).1) (target (head xs).1) (head xs).2 0)
    (tail : Complete make (xs.drop 1)) : Complete make xs := by
  cases xs with
  | nil => exact endOf _
  | cons p xs =>
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact first
    · exact tail q m

end DFlat.Cartwheel.Tree
