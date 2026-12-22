import FastTable

namespace DFlat.Cartwheel.Cover.FastIndex

structure Index (α : Type) where
  data : List α
  lookup : Nat → Option α
  agrees : ∀ i, lookup i = data[i]?

def chunk {α : Type} (xs : List α) : Index α :=
  ⟨xs, fun i => xs[i]?, fun _ => rfl⟩

def append {α : Type} (a b : Index α) (len : Nat) (count : a.data.length = len) : Index α :=
  ⟨a.data ++ b.data,
   fun i => if i < len then a.lookup i else b.lookup (i-len),
   by
    intro i
    rw [List.getElem?_append, count]
    simp only [a.agrees, b.agrees]⟩

end DFlat.Cartwheel.Cover.FastIndex
