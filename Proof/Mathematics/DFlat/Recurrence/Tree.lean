import DFlat.Recurrence.Time

namespace DFlat.Recurrence.Tree
variable {α β : Type}

structure Cell (α β : Type) where
  key : Option β
  own : List α
  kids : List β

def tag (rim : β → Rim) : Option β → Rim
  | none => .root
  | some b => rim b

def Floor : Rim → Nat
  | .root => 0 | .three | .four => 1 | .five => 2

def Valid (rim : β → Rim) (c : Cell α β) :=
  (∀ b ∈ c.kids, rim b ≠ .root) ∧ 3*c.kids.length ≤ c.own.length ∧
    (c.kids = [] → Floor (tag rim c.key) ≤ c.own.length)

/-- The preorder traversal records the actual cycle labels and the
vertices belonging exclusively to each cell. -/
inductive Layout (rim : β → Rim) : List (Option β) → List (Cell α β) → Prop
  | nil : Layout rim [] []
  | cons {c : Cell α β} {todo cs} (ok : Valid rim c)
      (rest : Layout rim (c.kids.map some ++ todo) cs) :
      Layout rim (c.key :: todo) (c :: cs)

def ceiling (rim : β → Rim) (c : Cell α β) :=
  c.own.length + (tag rim c.key).copy + (tag rim c.key).apex +
    total Rim.star (c.kids.map rim)

end DFlat.Recurrence.Tree
