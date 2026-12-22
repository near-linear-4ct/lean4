import DFlat.Plane.Restrict

/-! Simplification with the original order on retained edge indices. -/

namespace DFlat.Plane.Rotation
open Outside Classical
variable {n e f : Nat}

theorem restrict_primary_ordered (G : Rotation n e f) (sphere : G.Spherical) (size : 2 ≤ n+1) :
    let es := (List.finRange e).filter fun i => decide (G.primary i)
    ∃ l, ∃ H : Rotation n es.length l, H.Simple ∧ H.Spherical ∧
      (∀ i j, H.H i j ↔ G.H i j ∧ i ≠ j) ∧
      ∃ r : G.Restriction H id G.primary, ∀ i, r.edge i = es.get i := by
  obtain ⟨l,H,adj,r,order⟩ := G.map_exists_ordered id (fun _ _ h => h)
    G.primary (fun a _ => ⟨_,rfl⟩) (G.primary_nonempty size) G.primary_connected
  exact ⟨l,H,r.primary_simple,r.spherical sphere,fun i j => (adj i j).trans (G.primary_adj i j),r,order⟩

end DFlat.Plane.Rotation
