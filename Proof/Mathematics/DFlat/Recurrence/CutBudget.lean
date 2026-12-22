import Std

/-! §13.3. Give each original vertex to exactly one piece. A ring vertex
belongs to the piece on the parent side. The child pays for its copy of
the ring, an outer apex, and the possible central vertex in the parent.
A small child pays for this last vertex from its own original vertices,
even when there are large pieces deeper down the tree. -/

namespace DFlat.Recurrence

inductive Rim where
  | root | three | four | five

namespace Rim

def edge : Rim → Nat
  | root => 0
  | _ => 1

def copy : Rim → Nat
  | root => 0 | three => 3 | four => 4 | five => 5

def apex : Rim → Nat
  | four | five => 1
  | _ => 0

def star : Rim → Nat
  | five => 1
  | _ => 0

theorem extra (r : Rim) : r.copy + r.apex + r.star ≤ 7 * r.edge := by
  cases r <;> decide

end Rim

def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

/-- `own` excludes the outer cycle, includes all child rings, and includes
the distinguished vertex of the root. For a non-root leaf the inside of
an obstructing cycle has at least one vertex, two for a pentagon. -/
structure Piece where
  rim : Rim
  kids : List Rim
  proper : ∀ r ∈ kids, r ≠ .root
  own : Nat
  disjoint : 3 * kids.length ≤ own
  leaf : kids = [] → match rim with
    | .root => True
    | .three | .four => 1 ≤ own
    | .five => 2 ≤ own
  size : Nat
  modified : size ≤ own + rim.copy + rim.apex + total Rim.star kids

/-- Read the tree in preorder. There is one piece for each entry popped
from the pending stack, starting with one root. -/
inductive Forest : List Rim → List Piece → Prop where
  | nil : Forest [] []
  | cons {p : Piece} {todo ps} (next : Forest (p.kids ++ todo) ps) :
      Forest (p.rim :: todo) (p::ps)

variable {todo : List Rim} {ps : List Piece}

def cycles (ps : List Piece) := total (fun p => p.rim.edge) ps

theorem Piece.credit (p : Piece) : p.rim.edge + p.rim.star ≤ p.own := by
  by_cases h : p.kids = []
  · have hh := p.leaf h
    cases e : p.rim <;> simp [e,Rim.edge,Rim.star] at hh ⊢ <;> omega
  · have h₁ : 0 < p.kids.length := List.length_pos_iff.mpr h
    have h₂ := p.disjoint
    cases p.rim <;> simp [Rim.edge,Rim.star] <;> omega

theorem owned (ps : List Piece) : cycles ps ≤ total Piece.own ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) p.credit) ih

theorem count_pieces (h : Forest todo ps) :
    ps.length + total Rim.edge todo = cycles ps + todo.length := by
  induction h with
  | nil => rfl
  | @cons p todo ps _ ih =>
    have kids : total Rim.edge p.kids = p.kids.length := by
      suffices ∀ rs : List Rim, (∀ r ∈ rs, r ≠ .root) → total Rim.edge rs = rs.length from
        this _ p.proper
      intro rs
      induction rs with
      | nil => intro; rfl
      | cons r rs ih =>
        intro ok
        have hr := ok r (by simp)
        have e : r.edge = 1 := by cases r <;> simp_all [Rim.edge]
        change r.edge + total Rim.edge rs = rs.length + 1
        rw [e,ih (by grind),Nat.add_comm]
    rw [show total Rim.edge (p.kids ++ todo) = total Rim.edge p.kids + total Rim.edge todo
      by simp [total],kids,List.length_append] at ih
    change ps.length + 1 + (p.rim.edge + total Rim.edge todo) =
      p.rim.edge + cycles ps + (todo.length+1)
    omega

theorem count_root (h : Forest [.root] ps) : ps.length = cycles ps + 1 :=
  count_pieces h

def big (n c : Nat) (p : Piece) := decide (100 * (n + 7*c) < p.size * c)
def large (n c : Nat) (ps : List Piece) := (ps.filter (big n c)).map Piece.size

private theorem accounting (n c : Nat) (h : Forest todo ps) :
    total Piece.size ps + total Rim.star todo ≤ total Piece.own ps + 7 * cycles ps ∧
    (large n c ps).sum + cycles ps + total Rim.star todo ≤
      total Piece.own ps + 8 * (large n c ps).length := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @cons p todo ps _ ih =>
    have h₁ := p.modified
    have h₂ := p.rim.extra
    have h₃ := p.credit
    rw [show total Rim.star (p.kids ++ todo) = total Rim.star p.kids + total Rim.star todo
      by simp [total]] at ih
    rw [show cycles (p::ps) = p.rim.edge + cycles ps from rfl,
      show total Piece.own (p::ps) = p.own + total Piece.own ps from rfl,
      show total Piece.size (p::ps) = p.size + total Piece.size ps from rfl,
      show total Rim.star (p.rim::todo) = p.rim.star + total Rim.star todo from rfl]
    have h₄ : p.rim.edge ≤ 1 := by cases p.rim <;> decide
    cases hb : big n c p
    · rw [show large n c (p::ps) = large n c ps by simp [large,hb]]
      constructor <;> omega
    · rw [show large n c (p::ps) = p.size :: large n c ps by simp [large,hb],
        List.sum_cons,List.length_cons]
      constructor <;> omega

private theorem threshold (n c : Nat) (ps : List Piece) :
    100 * (n + 7*c) * (large n c ps).length ≤ total Piece.size ps * c := by
  induction ps with
  | nil => simp [total,large]
  | cons p ps ih =>
    rw [show total Piece.size (p::ps) = p.size + total Piece.size ps from rfl,Nat.add_mul]
    cases hb : big n c p
    · rw [show large n c (p::ps) = large n c ps by simp [large,hb]]
      omega
    · rw [show large n c (p::ps) = p.size :: large n c ps by simp [large,hb],
        List.length_cons,Nat.mul_succ]
      simp [big] at hb
      omega

theorem budget (h : Forest [.root] ps) (nonempty : 0 < cycles ps) :
    let n := total Piece.own ps
    let c := cycles ps
    let bs := large n c ps
    total Piece.size ps ≤ n + 7*c ∧ 100 * bs.length ≤ c ∧
      bs.sum + c ≤ n + 8 * bs.length ∧ 2 * bs.sum + c ≤ 2 * n := by
  intro n c bs
  have acc := accounting n c h
  have all : total Piece.size ps ≤ n + 7*c := acc.1
  have credit : bs.sum + c ≤ n + 8*bs.length := acc.2
  have few : 100 * bs.length ≤ c := by
    have le := Nat.le_trans (threshold n c ps) (Nat.mul_le_mul_right c all)
    rw [Nat.mul_comm 100,Nat.mul_assoc] at le
    have pos : 0 < c := nonempty
    exact Nat.le_of_mul_le_mul_left le (by omega)
  exact ⟨all,few,credit,by omega⟩

end DFlat.Recurrence
