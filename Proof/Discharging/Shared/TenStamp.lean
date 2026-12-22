import ElevenCases
import DFlat.Cartwheel.TenStamp

namespace DFlat.Cartwheel.Probe
open Plane Structure Rules Rules.Wheel
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {m : Evidence} {tri : Triples} {F : Nat → Fin (n+1)} {x : Fin (n+1)}

theorem found_of_check (t : G.Triangulated)
    (spins : ∀ p ∈ tri, Rules.Rotation.Turn G (F p.1) (F p.2.1) (F p.2.2))
    (meets : ∀ p ∈ needs (catalogue m.id) m, t.graph.degree (F p.1) = p.2 ∧ t.graph.Ball x 2 (F p.1))
    (ok : check (catalogue m.id) (Structure.start m.id) (rest m.id) m tri = true) :
    found G (t.graph.Ball x 2) := by
  obtain ⟨w,al,within⟩ := align t spins meets ok
  have shape := (Bool.and_eq_true_iff.mp ok).1
  have sub (y) (h : Plane.Rotation.interior (catalogue m.id) w y) : t.graph.Ball x 2 y := by
    obtain ⟨i,lo,hi,rfl⟩ := h
    exact within i ⟨lo,hi⟩
  by_cases h : ShortIn (catalogue m.id) G w
  · obtain ⟨ds,obs,short,incl⟩ := h
    refine ⟨.inl ds,.inl ⟨obs,short⟩,?_,fun u hm => sub u (incl u hm)⟩
    have sz := obs.1.length
    cases ds with
    | nil => simp at sz
    | cons d ds => exact ⟨G.tail d,by simp [support]⟩
  have imm := al.immersion shape
  have app : Appears G m.id w := ⟨imm.embed t h (catalogue_properties m.id).diameter,
    imm.toStars,fun _ => al.neighbor shape,al.direction shape (catalogue_belt m.id)⟩
  have first := (catalogue_belt m.id).linked _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact ⟨.inr (m.id,w),.inr app,⟨_,(Structure.start m.id).1,first.1.1,first.1.2,rfl⟩,sub⟩

end DFlat.Cartwheel.Probe
