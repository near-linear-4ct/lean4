import DFlat.Rules.Rim
import DFlat.Rules.Figure

/-! Two degree-six spokes flank a degree-five neighbor. When they each
send five, their surviving rules fix the degrees of the two additional
vertices adjacent to that neighbor. -/
namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x a b c : Fin (n+1)} {p : PC} {F : Nat → Fin (n+1)}

private theorem source_six (mem : p ∈ survivors) (g : Glued t p a x F)
    (d : t.graph.degree a = 6) :
    p = pc74 ∨ p = pc114 ∨ p = pc260 ∨ p = pc316 := by
  have ok := g.degree p.source
  rw [Function.comp_apply,g.source,d] at ok
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) |
    exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl)) |
    (have h := ok.1; change 7 ≤ 6 at h; omega) |
    (have h := ok.2; change 5=0 ∨ 6 ≤ 5 at h; omega)

theorem neighbour5_left (mem : p ∈ survivors) (g : Glued t p a x F)
    (ab : Turn G x a b) (bc : Turn G x b c)
    (da : t.graph.degree a = 6) (dc : t.graph.degree c = 6) :
    ∃ y, Turn G b a y ∧ t.graph.degree y = 5 := by
  rcases source_six mem g da with rfl|rfl|rfl|rfl
  · have edge := g.turn 4 3 5 (by decide) (by decide) rfl
    have s : F 3 = a := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 5 = b := edge.next t ab
    have v := g.turn 5 3 6 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 6
    change 5 ≤ t.graph.degree (F 6) ∧ (5 = 0 ∨ t.graph.degree (F 6) ≤ 5) at deg
    exact ⟨_,v,by omega⟩
  · have edge := g.turn 4 3 1 (by decide) (by decide) rfl
    have s : F 3 = a := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 1 = b := edge.next t ab
    have v := g.turn 1 3 2 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact ⟨_,v,by omega⟩
  · have edge := g.turn 4 3 6 (by decide) (by decide) rfl
    have s : F 3 = a := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 6 = b := edge.next t ab
    have other := g.turn 4 6 7 (by decide) (by decide) rfl
    rw [m,h] at other
    have eq : F 7 = c := other.next t bc
    have up := (g.degree 7).2
    change 5 = 0 ∨ t.graph.degree (F 7) ≤ 5 at up
    rw [eq,dc] at up
    omega
  · have edge := g.turn 4 3 1 (by decide) (by decide) rfl
    have s : F 3 = a := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 1 = b := edge.next t ab
    have v := g.turn 1 3 2 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact ⟨_,v,by omega⟩

theorem neighbour5_right (mem : p ∈ survivors) (g : Glued t p c x F)
    (ab : Turn G x a b) (bc : Turn G x b c)
    (da : t.graph.degree a = 6) (dc : t.graph.degree c = 6) :
    ∃ y, Turn G b y c ∧ t.graph.degree y = 5 := by
  rcases source_six mem g dc with rfl|rfl|rfl|rfl
  · have edge := g.turn 4 1 3 (by decide) (by decide) rfl
    have s : F 3 = c := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 1 = b := edge.prev t bc
    have v := g.turn 1 2 3 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact ⟨_,v,by omega⟩
  · have edge := g.turn 4 5 3 (by decide) (by decide) rfl
    have s : F 3 = c := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 5 = b := edge.prev t bc
    have v := g.turn 5 6 3 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 6
    change 5 ≤ t.graph.degree (F 6) ∧ (5 = 0 ∨ t.graph.degree (F 6) ≤ 5) at deg
    exact ⟨_,v,by omega⟩
  · have edge := g.turn 4 1 3 (by decide) (by decide) rfl
    have s : F 3 = c := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 1 = b := edge.prev t bc
    have v := g.turn 1 2 3 (by decide) (by decide) rfl
    rw [m,s] at v
    have deg := g.degree 2
    change 5 ≤ t.graph.degree (F 2) ∧ (5 = 0 ∨ t.graph.degree (F 2) ≤ 5) at deg
    exact ⟨_,v,by omega⟩
  · have edge := g.turn 4 6 3 (by decide) (by decide) rfl
    have s : F 3 = c := g.source
    have h : F 4 = x := g.target
    rw [s,h] at edge
    have m : F 6 = b := edge.prev t bc
    have other := g.turn 4 7 6 (by decide) (by decide) rfl
    rw [m,h] at other
    have eq : F 7 = a := other.prev t ab
    have up := (g.degree 7).2
    change 5 = 0 ∨ t.graph.degree (F 7) ≤ 5 at up
    rw [eq,da] at up
    omega

theorem close_pair {y z : Fin (n+1)}
    (t : G.Triangulated) (deg : t.graph.degree b = 5)
    (ab : Turn G x a b) (bc : Turn G x b c)
    (ay : Turn G b a y) (zc : Turn G b z c) :
    Turn G b y z := by
  obtain ⟨w,_,aw,wz⟩ := gap t deg zc ((bc.rotate t).rotate t) (ab.rotate t)
  rw [aw.next t ay] at wz
  exact wz

end DFlat.Cartwheel
