import DFlat.Plane.CutSideSplit
import DFlat.Plane.Insert

/-!
The uncapped side of a chordless cycle. In contrast to the triangular
case, its new outer face may have length four or five. The permutation
there follows the exposed boundary darts in order.
-/
namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {s : G.Sides ds} {q : Bool} {a b : Dart e} {x y : Fin (n+1)}
namespace Rim

theorem on_cycle (r : Rim G ds q) (c : G.Cycle ds) (m : x ∈ ds.map G.tail) :
    r.move x ∈ ds.map G.tail :=
  ((r.outer x m).nodes c).2

theorem move_inj (r : Rim G ds q) (mx : x ∈ ds.map G.tail) (my : y ∈ ds.map G.tail)
    (eq : r.move x = r.move y) : x = y := by
  have p (z) (m : z ∈ ds.map G.tail) : r.prev (r.move z) = z :=
    (r.back (r.out z) (r.outer z m)).trans (r.start z m)
  rw [← p x mx,← p y my,eq]

theorem next_adj (r : Rim G ds q) (m : x ∈ ds.map G.tail) : G.H x (r.move x) :=
  ⟨r.out x,r.start x m,rfl⟩

theorem adjacent (r : Rim G ds q) (free : G.Chordless ds)
    (mx : x ∈ ds.map G.tail) (my : y ∈ ds.map G.tail) :
    G.H x y ↔ r.move x = y ∨ r.move y = x := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    have cases : Rotation.outer ds q d ∨ Rotation.outer ds q (rev d) := by
      cases q <;> simp [Rotation.outer]
      · exact free _ mx my
      · exact (free _ mx my).symm
    rcases cases with h|h
    · left; rw [move,r.first d h]
    · right; rw [move,r.first _ h,head,rev_rev]
  · rintro (rfl|rfl)
    · exact r.next_adj mx
    · exact reverse_adj (r.next_adj my)

end Rim

namespace Border
variable (r : Rim G ds q) (c : G.Cycle ds) (ex : s.Exact)
include c ex

theorem on_next (m : a.1 ∈ s.edgeIds q) : s.on q (step s r a) ↔ s.on q a := by
  by_cases t : s.on q a
  · rw [step_in s r t]
    exact iff_of_true (Cap.next_in s t) t
  have h := (s.outer_iff ex).mpr ⟨m,t⟩
  rw [step_out s r t]
  exact iff_of_false ((s.outer_iff ex).mp (r.outer _ (h.nodes c).2)).2 t

theorem valid (m : a.1 ∈ s.edgeIds q) : (step s r a).1 ∈ s.edgeIds q := by
  by_cases main : s.on q a
  · rw [step_in s r main]
    exact s.mem_id.mpr (.inl (Cap.next_in s main))
  have outside := (s.outer_iff ex).mpr ⟨m,main⟩
  rw [step_out s r main]
  exact ((s.outer_iff ex).mp (r.outer _ (outside.nodes c).2)).1

theorem next_tail (m : a.1 ∈ s.edgeIds q) : G.tail (step s r a) = G.head a := by
  by_cases main : s.on q a
  · rw [step_in s r main]
    exact G.follows a
  have outside := (s.outer_iff ex).mpr ⟨m,main⟩
  rw [step_out s r main]
  exact r.start _ (outside.nodes c).2

theorem one_to_one (m : a.1 ∈ s.edgeIds q) (p : b.1 ∈ s.edgeIds q)
    (e : step s r a = step s r b) : a = b := by
  have h : s.on q a ↔ s.on q b := by rw [← on_next r c ex m,← on_next r c ex p,e]
  by_cases ha : s.on q a
  · rw [step_in s r ha,step_in s r (h.mp ha)] at e
    exact G.injective a b e
  have o := (s.outer_iff ex).mpr ⟨m,ha⟩
  have l := (s.outer_iff ex).mpr ⟨p,mt h.mpr ha⟩
  have head : G.head a = G.head b := by
    rw [← next_tail r c ex m,← next_tail r c ex p,e]
  have eq : G.tail a = G.tail b := by rw [← r.back _ o,← r.back _ l,head]
  rw [← r.first a o,← r.first b l,eq]

theorem onto (m : a.1 ∈ s.edgeIds q) :
    ∃ d : Dart e, d.1 ∈ s.edgeIds q ∧ step s r d = a := by
  by_cases ha : s.on q a
  · obtain ⟨d,rfl⟩ := G.surjective a
    have hd : s.on q d := by simpa [Sides.on,G.stays] using ha
    exact ⟨d,s.mem_id.mpr (.inl hd),step_in s r hd⟩
  have o := (s.outer_iff ex).mpr ⟨m,ha⟩
  have ⟨h,k⟩ := r.reverse _ (o.nodes c).1
  have p := r.outer _ h
  exact ⟨_,((s.outer_iff ex).mp p).1,exposed r ex p o k⟩

end Border
end DFlat.Plane.Rotation
