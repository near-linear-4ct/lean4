import DFlat.Plane.BoardValid

/-! Structural results for local replacements in parallel. The graph
contains exactly the old edges and the newly specified chords or spokes. -/
namespace DFlat.Plane.Tile
open Outside
variable {n e f : Nat} {G : Rotation n e f}

theorem extra_edges (k : Kind) (i : Nat) (h : i < added k) :
    fromV k (extra k i false) = (if hub k then 5 else 0) ∧
    toV k (extra k i false) = (if hub k then i else i+2) := by
  have test : ∀ k : Kind, ∀ i : Fin 5, i.val < added k →
      fromV k (extra k i false) = (if hub k then 5 else 0) ∧
      toV k (extra k i false) = (if hub k then i.val else i.val+2) := by decide +kernel
  have hi : added k ≤ 5 := by unfold added;have := (counts k).2.1;split <;> omega
  exact test _ ⟨i,by omega⟩ h

namespace Board
variable (B : Board G) {j : J f} {i : Nat}
noncomputable section

def pivot (j : J f) := B.vertex j (if hub (B.kind j) then 5 else 0)
def target (j : J f) (i : Nat) := B.vertex j (if hub (B.kind j) then i else i+2)

def Extra (x y : V n f) := ∃ j i, i < added (B.kind j) ∧ B.pivot j = x ∧ B.target j i = y
def Base : V n f → V n f → Prop
  | .inl x,.inl y => G.H x y
  | _, _ => False
def graph (x y : V n f) := Base (G:=G) x y ∨ B.Extra x y ∨ B.Extra y x

theorem new_ends (h : i < added (B.kind j)) :
    B.tail (.inr (j,i),false) = B.pivot j ∧
    B.tail (.inr (j,i),true) = B.target j i := by
  obtain ⟨lo,lt,id,b⟩ := extra_ok (B.kind j) i false
  have loc : B.atD j (extra (B.kind j) i false) = (.inr (j,i),false) := by
    simp only [atD,ite_eq_right (Nat.not_lt_of_ge lo),id,b]
  have tail := B.tail_at (lt.mpr h)
  have head := B.head_at (lt.mpr h)
  rw [loc,(extra_edges _ _ h).1] at tail
  rw [loc,(extra_edges _ _ h).2] at head
  exact ⟨tail,head⟩

theorem incidence (x y : V n f) :
    B.graph x y ↔ ∃ a : A e f, B.valid a.1 ∧ B.tail a = x ∧ B.tail (Cut.flip a) = y := by
  constructor
  · rintro (oldEdge|⟨j,i,h,rfl,rfl⟩|⟨j,i,h,rfl,rfl⟩)
    · cases x <;> cases y <;> try contradiction
      obtain ⟨a,rfl,rfl⟩ := oldEdge
      exact ⟨old a,trivial,B.tail_old a,by rw [old_flip,tail_old]⟩
    · exact ⟨(.inr (j,i),false),h,B.new_ends h⟩
    · exact ⟨(.inr (j,i),true),h,(B.new_ends h).2,(B.new_ends h).1⟩
  · rintro ⟨⟨d|⟨j,i⟩,b⟩,valid,rfl,rfl⟩
    · left
      change Base (G:=G) (B.tail (old (d,b))) (B.tail (Cut.flip (old (d,b))))
      rw [old_flip,tail_old,tail_old];exact ⟨(d,b),rfl,rfl⟩
    · have p := B.new_ends (j:=j) (i:=i) valid
      cases b
      · exact .inr (.inl ⟨j,i,valid,p.1.symm,p.2.symm⟩)
      · exact .inr (.inr ⟨j,i,valid,p.1.symm,p.2.symm⟩)

theorem star (h : hub (B.kind j) = true) (hi : i < rim (B.kind j)) :
    B.graph (.inr j) (.inl (G.tail ((B.poly j).dart i))) := by
  refine .inr (.inl ⟨j,i,by simp [added,h,hi],by simp [pivot,h,vertex],?_⟩)
  rw [target,ite_eq_left h,B.rim_vertex hi]

theorem fan (h : hub (B.kind j) = false) (hi : i < rim (B.kind j)) (ne : i ≠ 0) :
    B.graph (.inl (G.tail ((B.poly j).dart 0))) (.inl (G.tail ((B.poly j).dart i))) := by
  have size := (counts (B.kind j)).1
  have first : 0 < rim (B.kind j) := by omega
  have orig (a) (ha : a < rim (B.kind j)) :
      G.H (G.tail ((B.poly j).dart a)) (G.tail ((B.poly j).dart (successor (B.kind j) a))) :=
    ⟨_,rfl,by rw [←(B.poly _).next _ ha,G.follows]⟩
  by_cases one : i = 1
  · have p := orig 0 first
    rw [successor, Nat.mod_eq_of_lt (by omega : 0+1 < rim (B.kind j))] at p
    subst i
    exact .inl p
  by_cases last : i+1 = rim (B.kind j)
  · have p := orig i hi
    rw [successor,last,Nat.mod_self] at p
    exact .inl (Rotation.reverse_adj p)
  · refine .inr (.inl ⟨j,i-2,by simp only [added,h,ite_false,Bool.false_eq_true];omega,?_,?_⟩)
    · simpa [pivot,h] using B.rim_vertex first
    · simp only [target,h,Bool.false_eq_true,ite_false,show i-2+2=i by omega,B.rim_vertex hi]

theorem triangle (a : A e f) (h : B.valid a.1) : B.next (B.next (B.next a)) = a := by
  obtain ⟨hi,eq⟩ := B.slot a h
  generalize B.locate a = p at hi eq
  obtain ⟨j,i⟩ := p
  change i < span (B.kind j) at hi
  change B.atD j i = a at eq
  subst a
  have h1 := edge _ _ hi
  rw [B.next_at hi,B.next_at h1.1,B.next_at (edge _ _ h1.1).1,h1.2.1]

end
end Board
end DFlat.Plane.Tile
