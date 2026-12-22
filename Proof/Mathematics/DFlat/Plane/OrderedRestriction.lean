import DFlat.Plane.Restrict

namespace DFlat.Plane.Rotation
open Outside Classical
variable {n m e f : Nat}

/-- Restrict to a connected induced subgraph and number its edges in their
original order. -/
theorem restrict_induced_ordered (G : Rotation n e f) (sphere : G.Spherical)
    (simple : G.Simple) (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (edge : ∃ i j, G.H (v i) (v j))
    (conn : Connected (fun i j => G.H (v i) (v j)) (fun _ => True)) :
    let es := (List.finRange e).filter fun i => decide (G.inducedEdges v i)
    ∃ l, ∃ H : Rotation m es.length l, H.Simple ∧ H.Spherical ∧
      (∀ i j, H.H i j ↔ G.H (v i) (v j)) ∧
      ∃ r : G.Restriction H v (G.inducedEdges v), ∀ j, r.edge j = es.get j := by
  have eq : G.subgraph v (G.inducedEdges v) = fun i j => G.H (v i) (v j) :=
    funext fun i => funext fun j => propext (G.induced_iff v i j)
  obtain ⟨i,j,p⟩ := edge
  obtain ⟨d,mem,_⟩ := (G.induced_iff v i j).mpr p
  obtain ⟨l,H,adj,r,order⟩ := G.map_exists_ordered v inj (G.inducedEdges v)
    (fun a ha => ha a.2) ⟨d.1,mem⟩ (by rw [eq]; exact conn)
  exact ⟨l,H,r.simple simple,r.spherical sphere,fun i j => (adj i j).trans (G.induced_iff v i j),
    r,order⟩

end DFlat.Plane.Rotation
