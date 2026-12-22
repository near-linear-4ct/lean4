import DFlat.Cartwheel.Group
namespace DFlat.Cartwheel
open Plane Rules
def alphabetWords : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun a => (alphabetWords k).map (a::·)

def middleBucket (d a b c : Nat) :=
  ((alphabetWords (d-3)).map fun l => a::b::c::l).filter canonical

theorem enumerates {w : List Nat} (small : w ⊆ alphabet) :
    w ∈ alphabetWords w.length := by
  induction w with
  | nil => simp [alphabetWords]
  | cons a w ih =>
    rw [List.cons_subset] at small
    rw [List.length_cons,alphabetWords]
    exact List.mem_flatMap.mpr ⟨_,small.1,List.mem_map.mpr ⟨_,ih small.2,rfl⟩⟩
end DFlat.Cartwheel
