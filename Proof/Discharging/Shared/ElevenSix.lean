import ElevenSimple
import DFlat.Cartwheel.BasicWheelSix

/-! The exceptional degree-eleven word using only 5 and 6. The senders
at positions five and seven suffice to expose the outer two vertices
of D8196, including their degrees. No assumption on the other transfers
or on global injectivity of the outer layer is needed. -/

namespace DFlat.Structure
open Plane Plane.Rotation Charge Rules Rules.Wheel Cartwheel
namespace Alternating

def word : List Nat := [5,5,5,5,6,5,6,5,6,5,6]

private def atlas : Triples :=
  fan 0 (rim 11) ++ fan 6 [0,5,12,13,7]

private def witness : Stamp := ⟨8196,[
  [0,18,19,14,20,15,16,23,17,11,12],
  [19,21,22,20,13],
  [7,16,13,20,6],
  [8,23,13,15,7],
  [10,11,13,23,9],
  [1,2,19,13,0],
  [3,21,14,13,18,2],
  [6,15,13,14,22,5],
  [4,22,14,19,3],
  [5,20,14,21,4],
  [9,17,13,16,8]].map List.reverse,[0,6,4,3,1,8,7,5,13,12,2]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified :
    Wheel.check (catalogue witness.id) (start witness.id) (rest witness.id) witness
      (11::word++[5,5]) atlas = true := by decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {v : Nat → Fin (n+1)} {x : Fin (n+1)}

private theorem extended
    (model : Model t x v (11::word) (fan 0 (rim 11)))
    (near : ∀ i, i < (11::word).length → t.graph.Ball x 2 (v i))
    (root : v 0 = x)
    (spin : ∀ p ∈ turns (rim 11), Rules.Rotation.Turn G x (v p.1) (v p.2))
    (absent : ¬ found G (t.graph.Ball x 2))
    (left : phi t (v 5) x = 5) (right : phi t (v 7) x = 5) :
    ∃ F, Model t x F (11::word++[5,5]) atlas ∧
      ∀ i, i < (11::word++[5,5]).length → t.graph.Ball x 2 (F i) := by
  have ab : Rules.Rotation.Turn G x (v 5) (v 6) := spin (5,6) (by decide)
  have bc : Rules.Rotation.Turn G x (v 6) (v 7) := spin (6,7) (by decide)
  obtain ⟨p,hp,_,gp⟩ := equal_five t absent left
  obtain ⟨q,hq,_,gq⟩ := equal_five t absent right
  have a := model.degree 5 6 rfl
  have b := model.degree 6 5 rfl
  have d := model.degree 7 6 rfl
  obtain ⟨y,ay,dy⟩ := neighbour5_left hp gp ab bc a d
  obtain ⟨z,zc,dz⟩ := neighbour5_right hq gq ab bc a d
  have yz := close_pair t b ab bc ay zc
  let F := fun i => if i=12 then y else if i=13 then z else v i
  have keep (i) (lt : i < 12) : F i = v i := by
    unfold F; split <;> first | omega | split <;> first | omega | rfl
  have ball : ∀ i, i < (11::word++[5,5]).length → t.graph.Ball x 2 (F i) := by
    intro i hi
    change i < 14 at hi
    have ext : t.graph.Ext x 1 (v 6) := .one ((t.adjacency _ _).mpr ab.again.choose_spec.edge)
    have cap : t.graph.degree (v 6) ≤ 8 := by omega
    have : i < 12 ∨ i=12 ∨ i=13 := by omega
    rcases this with h|rfl|rfl
    · rw [keep _ h]; exact near _ h
    · exact ⟨.step ext (.inr cap) ((t.adjacency _ _).mpr ay.again.choose_spec.edge),
        .inr (show t.graph.degree y ≤ 8 by omega)⟩
    · exact ⟨.step ext (.inr cap) ((t.adjacency _ _).mpr zc.edge),
        .inr (show t.graph.degree z ≤ 8 by omega)⟩
  refine ⟨F,⟨?_,fun i hi => (ball i hi).1.near,?_⟩,ball⟩
  · intro i m h
    have hi : i < 14 := (List.getElem?_eq_some_iff.mp h).choose
    have : i < 12 ∨ i=12 ∨ i=13 := by omega
    rcases this with lt|rfl|rfl
    · rw [keep _ lt]
      apply model.degree
      exact (List.getElem?_append_left (show i < (11::word).length from lt)).symm.trans h
    · change some 5 = some m at h
      exact dy.trans (Option.some.inj h)
    · change some 5 = some m at h
      exact dz.trans (Option.some.inj h)
  · intro p hp
    rcases List.mem_append.mp hp with m|m
    · refine fan_real t (v:=F) (i:=0) (r:=rim 11) ?_ _ m
      intro e he
      obtain ⟨m₁,m₂⟩ := List.of_mem_zip (show (e.1,e.2) ∈ _ from he)
      have mem : e.2 ∈ rim 11 := (List.mem_append.mp m₂).elim List.mem_of_mem_drop List.mem_of_mem_take
      have lt (i) (h : i ∈ rim 11) : i < 12 := by
        obtain ⟨j,hj,eq⟩ := List.mem_range'.mp h
        omega
      rw [keep 0 (by decide),root,keep _ (lt _ m₁),keep _ (lt _ mem)]
      exact spin _ he
    · refine fan_real t (v:=F) (i:=6) (r:=[0,5,12,13,7]) ?_ _ m
      intro e h
      change e ∈ [(0,5),(5,12),(12,13),(13,7),(7,0)] at h
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · rw [← root] at ab; exact ab.rotate t
      · exact ay
      · exact yz
      · exact zc
      · rw [← root] at bc; exact (bc.rotate t).rotate t

end Alternating

theorem stamp_found {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {v : Nat → Fin (n+1)} {x : Fin (n+1)} {m : Stamp} {ds : List Nat} {tri : Triples}
    (model : Model t x v ds tri)
    (near : ∀ i, i < ds.length → t.graph.Ball x 2 (v i))
    (pr : Wheel.check (catalogue m.id) (start m.id) (rest m.id) m ds tri = true) :
    found G (t.graph.Ball x 2) := by
  obtain ⟨w,al,within⟩ := Wheel.realizeOn model pr (P:=t.graph.Ball x 2) near
  have check := (Bool.and_eq_true_iff.mp pr).1
  have sub (y) (h : interior (catalogue m.id) w y) : t.graph.Ball x 2 y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact within i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue m.id) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have sz := obs.1.length
    cases ds with
    | nil => simp at sz
    | cons a ds => exact ⟨G.tail a,by simp [support]⟩
  have imm := al.immersion check
  have app : Appears G m.id w := ⟨imm.embed t h (catalogue_properties m.id).diameter,
    imm.toStars,fun _ => al.neighbor check,al.direction check (catalogue_belt m.id)⟩
  have first := (catalogue_belt m.id).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (m.id,w),.inr app,⟨_,(start m.id).1,first.1.1,first.1.2,rfl⟩,sub⟩

theorem eleven_six {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated)
    {x : Fin (n+1)} {v : Nat → Fin (n+1)}
    (deg : t.graph.degree x = 11) (root : v 0 = x)
    (perm : ((rim 11).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim 11), Rules.Rotation.Turn G x (v p.1) (v p.2))
    (word : (rim 11).map (stamp t ∘ v) = [5,5,5,5,6,5,6,5,6,5,6])
    (left : phi t (v 5) x = 5) (right : phi t (v 7) x = 5) :
    found G (t.graph.Ball x 2) := by
  have cap : ∀ a ∈ Alternating.word, a ≤ 8 := by
    intro a ha
    simp [Alternating.word] at ha
    omega
  obtain ⟨model,near⟩ := basicWheel t deg root perm spin word cap
  apply Classical.byContradiction
  intro no
  obtain ⟨F,ext,ball⟩ := Alternating.extended model near root spin no left right
  exact no (stamp_found (m:=Alternating.witness) ext ball Alternating.verified)

#print axioms eleven_six
end DFlat.Structure
