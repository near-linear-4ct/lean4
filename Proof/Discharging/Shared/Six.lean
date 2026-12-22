import Twelve
import DFlat.Rules.WheelModels

/-! Lemma 8.2, Figure 11. For every cyclic degree word in {5,6}
with a degree-five neighbor, a stamp identifies the internal vertices
of one actual catalogue entry. Ring positions are inferred from local
stars. The all-six case is the union of two adjacent six-wheels. -/

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules Rules.Wheel
namespace Six
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def r0 : Star.Rows := [[3,4,9,7,2],[2,6,9,8,1],[1,7,9,5,0],[5,8,7,6,4]]
private def r1 : Star.Rows := [[1,10,8,6,0],[5,6,7,10,9,4],[3,4,8,10,2],[2,9,8,7,1]]
private def r7 : Star.Rows := [[2,3,10,13,9,1],[1,8,13,11,7,0],[4,5,12,13,8,3],[7,9,13,12,6],[6,11,13,10,5],[8,10,12,11,9]]
private def r14 : Star.Rows := [[7,8,12,14,10,6],[5,6,9,14,13,4],[2,13,14,12,1],[1,11,14,9,8,0],[3,4,10,14,11,2],[9,12,11,13,10]]
private def r4 : Star.Rows := [[3,4,10,9,2],[2,8,10,11,12,1],[5,11,9,8,4],[6,7,12,9,10,5],[1,9,11,7,0]]
private def r23 : Star.Rows := [[4,5,12,11,14,3],[12,13,15,16,14,10],[6,13,11,10,5],[7,15,11,12,6],[2,3,10,11,16,1],[8,9,16,11,13,7],[1,14,11,15,9,0]]
private def r9 : Star.Rows := [[7,8,12,10,6],[5,6,9,12,11,4],[4,10,12,13,3],[8,14,13,11,10,9],[2,3,11,12,14,1],[1,13,12,8,0]]
private def r16 : Star.Rows := [[6,7,11,12,5],[8,9,15,12,10,7],[10,11,15,13,14,5],[2,3,14,12,15,1],[4,5,12,13,3],[1,13,12,11,9,0]]
private def r6 : Star.Rows := [[4,5,10,11,12,3],[6,7,11,9,5],[8,13,12,9,10,7],[2,3,9,11,13,1],[1,12,11,8,0]]
private def r32 : Star.Rows := [[7,8,15,13,12,6],[5,6,11,13,16,4],[11,15,17,14,16,12],[2,16,13,17,1],[9,10,17,13,11,8],[3,4,12,13,14,2],[1,14,13,15,10,0]]
private def r2834 : Star.Rows := [[15,17,18,20,19,16],[10,11,17,14,16,9],[8,9,15,14,19,7],[12,21,18,14,15,11],[17,21,22,23,20,14],[6,7,16,14,20,5],[5,19,14,18,23,4],[0,22,18,17,12,13],[1,2,23,18,21,0],[3,4,20,18,22,2]]

private def cases56 : List (List Nat × Stamp) := [
  ([5,5,5,5,5,5],⟨0,r0,[2,0,4,3]⟩),
  ([5,6,5,5,5,5],⟨0,r0,[2,0,4,3]⟩),
  ([5,5,6,5,5,5],⟨0,r0.map List.reverse,[5,0,3,4]⟩),
  ([5,6,6,5,5,5],⟨0,r0.map List.reverse,[5,0,3,4]⟩),
  ([5,5,5,6,5,5],⟨0,r0.map List.reverse,[1,0,4,5]⟩),
  ([5,6,5,6,5,5],⟨1,r1,[4,3,2,0]⟩),
  ([5,5,6,6,5,5],⟨0,r0.map List.reverse,[1,0,4,5]⟩),
  ([5,6,6,6,5,5],⟨7,r7,[2,1,3,5,4,0]⟩),
  ([5,5,5,5,6,5],⟨0,r0.map List.reverse,[2,0,5,1]⟩),
  ([5,6,5,5,6,5],⟨1,r1.map List.reverse,[3,4,5,0]⟩),
  ([5,5,6,5,6,5],⟨1,r1.map List.reverse,[3,4,5,0]⟩),
  ([5,6,6,5,6,5],⟨1,r1.map List.reverse,[3,4,5,0]⟩),
  ([5,5,5,6,6,5],⟨0,r0.map List.reverse,[2,0,5,1]⟩),
  ([5,6,5,6,6,5],⟨1,r1.map List.reverse,[5,1,2,0]⟩),
  ([5,5,6,6,6,5],⟨7,r7,[3,2,4,1,5,0]⟩),
  ([5,6,6,6,6,5],⟨14,r14.map List.reverse,[2,3,5,1,4,0]⟩),
  ([5,5,5,5,5,6],⟨0,r0,[2,0,4,3]⟩),
  ([5,6,5,5,5,6],⟨0,r0,[2,0,4,3]⟩),
  ([5,5,6,5,5,6],⟨1,r1.map List.reverse,[4,5,1,0]⟩),
  ([5,6,6,5,5,6],⟨7,r7,[1,5,2,4,3,0]⟩),
  ([5,5,5,6,5,6],⟨1,r1,[4,3,2,0]⟩),
  ([5,6,5,6,5,6],⟨1,r1,[4,3,2,0]⟩),
  ([5,5,6,6,5,6],⟨1,r1.map List.reverse,[4,5,1,0]⟩),
  ([5,6,6,6,5,6],⟨14,r14.map List.reverse,[1,2,4,5,3,0]⟩),
  ([5,5,5,5,6,6],⟨0,r0.map List.reverse,[3,0,1,2]⟩),
  ([5,6,5,5,6,6],⟨7,r7,[5,4,1,3,2,0]⟩),
  ([5,5,6,5,6,6],⟨1,r1.map List.reverse,[1,2,3,0]⟩),
  ([5,6,6,5,6,6],⟨14,r14,[1,5,3,2,4,0]⟩),
  ([5,5,5,6,6,6],⟨7,r7,[4,3,5,2,1,0]⟩),
  ([5,6,5,6,6,6],⟨14,r14.map List.reverse,[4,5,2,3,1,0]⟩),
  ([5,5,6,6,6,6],⟨14,r14.map List.reverse,[3,4,1,2,5,0]⟩),
  ([6,5,5,5,5,5,5],⟨1,r1,[3,0,5,4]⟩),
  ([6,6,5,5,5,5,5],⟨1,r1,[3,0,5,4]⟩),
  ([6,5,6,5,5,5,5],⟨1,r1,[3,0,5,4]⟩),
  ([6,6,6,5,5,5,5],⟨1,r1,[3,0,5,4]⟩),
  ([6,5,5,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,6,5,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,5,6,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,6,6,6,5,5,5],⟨1,r1,[4,0,6,5]⟩),
  ([6,5,5,5,6,5,5],⟨1,r1,[5,0,1,6]⟩),
  ([6,6,5,5,6,5,5],⟨4,r4,[2,0,3,4,5]⟩),
  ([6,5,6,5,6,5,5],⟨1,r1,[5,0,1,6]⟩),
  ([6,6,6,5,6,5,5],⟨4,r4.map List.reverse,[6,0,5,4,3]⟩),
  ([6,5,5,6,6,5,5],⟨1,r1,[5,0,1,6]⟩),
  ([6,6,5,6,6,5,5],⟨4,r4,[5,0,6,1,2]⟩),
  ([6,5,6,6,6,5,5],⟨1,r1,[5,0,1,6]⟩),
  ([6,6,6,6,6,5,5],⟨23,r23,[4,0,5,6,3,1,2]⟩),
  ([6,5,5,5,5,6,5],⟨1,r1,[6,0,2,1]⟩),
  ([6,6,5,5,5,6,5],⟨1,r1,[2,0,4,3]⟩),
  ([6,5,6,5,5,6,5],⟨4,r4,[3,0,4,5,6]⟩),
  ([6,6,6,5,5,6,5],⟨4,r4,[3,0,4,5,6]⟩),
  ([6,5,5,6,5,6,5],⟨1,r1,[6,0,2,1]⟩),
  ([6,6,5,6,5,6,5],⟨9,r9,[6,5,4,0,3,2]⟩),
  ([6,5,6,6,5,6,5],⟨4,r4.map List.reverse,[1,0,6,5,4]⟩),
  ([6,6,6,6,5,6,5],⟨16,r16.map List.reverse,[4,3,0,1,6,2]⟩),
  ([6,5,5,5,6,6,5],⟨1,r1,[6,0,2,1]⟩),
  ([6,6,5,5,6,6,5],⟨4,r4.map List.reverse,[3,0,2,1,6]⟩),
  ([6,5,6,5,6,6,5],⟨4,r4,[6,0,1,2,3]⟩),
  ([6,6,6,5,6,6,5],⟨6,r6.map List.reverse,[4,3,0,5,6]⟩),
  ([6,5,5,6,6,6,5],⟨1,r1,[6,0,2,1]⟩),
  ([6,6,5,6,6,6,5],⟨16,r16,[2,3,0,5,6,4]⟩),
  ([6,5,6,6,6,6,5],⟨23,r23.map List.reverse,[2,0,1,6,3,5,4]⟩),
  ([6,6,6,6,6,6,5],⟨32,r32,[3,2,0,6,4,1,5]⟩),
  ([6,5,5,5,5,5,6],⟨1,r1,[3,0,5,4]⟩),
  ([6,6,5,5,5,5,6],⟨1,r1,[3,0,5,4]⟩),
  ([6,5,6,5,5,5,6],⟨1,r1,[3,0,5,4]⟩),
  ([6,6,6,5,5,5,6],⟨1,r1,[3,0,5,4]⟩),
  ([6,5,5,6,5,5,6],⟨4,r4,[4,0,5,6,1]⟩),
  ([6,6,5,6,5,5,6],⟨4,r4.map List.reverse,[5,0,4,3,2]⟩),
  ([6,5,6,6,5,5,6],⟨4,r4,[4,0,5,6,1]⟩),
  ([6,6,6,6,5,5,6],⟨23,r23,[3,0,4,5,2,6,1]⟩),
  ([6,5,5,5,6,5,6],⟨1,r1,[1,0,3,2]⟩),
  ([6,6,5,5,6,5,6],⟨4,r4,[2,0,3,4,5]⟩),
  ([6,5,6,5,6,5,6],⟨9,r9,[1,6,5,0,4,3]⟩),
  ([6,6,6,5,6,5,6],⟨16,r16.map List.reverse,[3,2,0,6,5,1]⟩),
  ([6,5,5,6,6,5,6],⟨4,r4.map List.reverse,[2,0,1,6,5]⟩),
  ([6,6,5,6,6,5,6],⟨6,r6,[4,5,0,3,2]⟩),
  ([6,5,6,6,6,5,6],⟨16,r16,[1,2,0,4,5,3]⟩),
  ([6,6,6,6,6,5,6],⟨32,r32,[2,1,0,5,3,6,4]⟩),
  ([6,5,5,5,5,6,6],⟨1,r1,[1,0,3,2]⟩),
  ([6,6,5,5,5,6,6],⟨1,r1,[2,0,4,3]⟩),
  ([6,5,6,5,5,6,6],⟨4,r4.map List.reverse,[4,0,3,2,1]⟩),
  ([6,6,6,5,5,6,6],⟨23,r23,[2,0,3,4,1,5,6]⟩),
  ([6,5,5,6,5,6,6],⟨4,r4,[1,0,2,3,4]⟩),
  ([6,6,5,6,5,6,6],⟨16,r16.map List.reverse,[2,1,0,5,4,6]⟩),
  ([6,5,6,6,5,6,6],⟨6,r6.map List.reverse,[5,4,0,6,1]⟩),
  ([6,6,6,6,5,6,6],⟨32,r32,[1,6,0,4,2,5,3]⟩),
  ([6,5,5,5,6,6,6],⟨1,r1,[1,0,3,2]⟩),
  ([6,6,5,5,6,6,6],⟨23,r23,[1,0,2,3,6,4,5]⟩),
  ([6,5,6,5,6,6,6],⟨16,r16.map List.reverse,[1,6,0,4,3,5]⟩),
  ([6,6,6,5,6,6,6],⟨32,r32,[6,5,0,3,1,4,2]⟩),
  ([6,5,5,6,6,6,6],⟨23,r23,[6,0,1,2,5,3,4]⟩),
  ([6,6,5,6,6,6,6],⟨32,r32,[5,4,0,2,6,3,1]⟩),
  ([6,5,6,6,6,6,6],⟨32,r32,[4,3,0,1,5,2,6]⟩)]

private def allSix : Stamp := ⟨2834,r2834,[0,1,6,2,3,5,4,7,8,9]⟩

private noncomputable def valid (degs : List Nat) (tri : Triples) (m : Stamp) :=
  Wheel.check (catalogue m.id) (start m.id) (rest m.id) m degs tri

private theorem table :
    (cases56.all fun p => valid p.1 (fan 0 (rim (p.1.length-1))) p.2) = true := by
  decide +kernel

private theorem exhaustive :
    ((patterns 5 ++ patterns 6).all fun ds => (cases56.map Prod.fst).contains ds) = true := by
  decide +kernel

private theorem pair_verified : valid (List.replicate 10 6) twins allSix = true := by
  decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x u y : Fin (n+1)} {degs : List Nat} {tri : Triples} {m : Stamp}
    {v : Nat → Fin (n+1)}

private theorem finisher (model : Model t x v degs tri) (proof : valid degs tri m = true) :
    found G (t.graph.Near x 2) := by
  obtain ⟨w,al,near⟩ := Wheel.realize model proof
  have check := (Bool.and_eq_true_iff.mp proof).1
  have within (y) (h : interior (catalogue m.id) w y) : t.graph.Near x 2 y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact near i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue m.id) G w
  · obtain ⟨ds,obs,short,sub⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u mem => within u (sub u mem)⟩
    have l := obs.1.length
    cases ds with
    | nil => simp at l
    | cons d ds => exact ⟨G.tail d,by simp [support]⟩
  have imm := al.immersion check
  have app : Appears G m.id w := ⟨imm.embed t h (catalogue_properties m.id).diameter,
    imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt m.id)⟩
  have first := (catalogue_belt m.id).linked _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (m.id,w),.inr app,⟨_,(start m.id).1,first.1.1,first.1.2,rfl⟩,within⟩

private theorem one (base : t.graph.Near x 1 u)
    (bound : ∀ z, t.graph.Near x 2 z → t.graph.degree z = 5 ∨ t.graph.degree z = 6)
    (five : ∃ y ∈ t.graph.nb u, t.graph.degree y = 5) :
    found G (t.graph.Near x 2) := by
  have hd := bound _ (base.mono (by decide))
  obtain ⟨ds,mem,F,model⟩ := one_wheel base rfl hd bound five
  have inTable : ds ∈ patterns 5 ++ patterns 6 := by
    rcases hd with e|e <;> rw [e] at mem
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem
  obtain ⟨⟨degs,m⟩,hm,rfl⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp exhaustive ds inTable))
  have val := List.all_eq_true.mp table _ hm
  have length : degs.length - 1 = t.graph.degree u := by
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
    have h := (List.mem_filter.mp hl).1
    suffices ∀ d, l ∈ signatures d → l.length = d by
      change t.graph.degree u :: l = degs at eq
      rw [← eq,List.length_cons,Nat.add_sub_cancel]
      exact this _ h
    intro d
    clear h hl eq
    induction d generalizing l with
    | zero => simp [signatures]
    | succ d ih =>
      intro m
      obtain ⟨ys,hy,e⟩ := List.mem_flatMap.mp m
      simp at e
      rcases e with rfl|rfl <;> simp [ih ys hy]
  change valid degs (fan 0 (rim (degs.length-1))) m = true at val
  rw [length] at val
  exact finisher model val

private theorem below (t : G.Triangulated) (low : t.graph.degree y ≤ 4) (mem : t.graph.Near x 2 y) :
    found G (t.graph.Near x 2) := by
  obtain ⟨i,F,_,app,_,sing⟩ := low_appearance t low
  exact ⟨.inr (i,F),.inr app,⟨y,(sing y).mpr rfl⟩,fun z hz => by rw [(sing z).mp hz]; exact mem⟩

private theorem no_fives (h : ∀ z, t.graph.Near x 2 z → t.graph.degree z = 5 ∨ t.graph.degree z = 6)
    (none : ¬ found G (t.graph.Near x 2)) (y : Fin (n+1)) (mem : t.graph.Near x 2 y) :
    t.graph.degree y = 6 := by
  rcases h y mem with five|six
  · apply False.elim
    apply none
    cases mem with
    | self =>
      have size := t.localTriangles.minDeg x
      change 3 ≤ (t.graph.nb x).length at size
      cases eq : t.graph.nb x with
      | nil => simp [eq] at size
      | cons v vs =>
        have mem : v ∈ t.graph.nb x := by simp [eq]
        exact one (Graph.Near.one mem) h ⟨x,t.graph.sym mem,five⟩
    | step near e => exact one near h ⟨y,e,five⟩
  · exact six

end Six

/-- Lemma 8.2. If the two-neighborhood has degree at most six, then
it contains either a separating 3/4-cycle or a catalogue occurrence. -/
theorem lemma8_2 {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated) :
    ∀ x, t.graph.capped x 2 6 → found G (t.graph.Near x 2) := by
  intro x cap
  apply Classical.byContradiction
  intro no
  have bound (z) (near : t.graph.Near x 2 z) :
      t.graph.degree z = 5 ∨ t.graph.degree z = 6 := by
    have lo : ¬ t.graph.degree z ≤ 4 := fun le => no (Six.below t le near)
    have hi := cap z near
    omega
  obtain ⟨w,h⟩ := two_wheels (Six.no_fives bound no)
  exact no (Six.finisher h Six.pair_verified)

#print axioms lemma8_2
end DFlat.Structure
