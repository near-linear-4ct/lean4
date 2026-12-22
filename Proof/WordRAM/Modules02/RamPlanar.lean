module

public import Ram
public import GraphMinor.Crossing.PlanarEuler

/-! Linear size of the single input array for all finite simple planar
graphs, including graphs with zero, one and two vertices. -/

@[expose] public section
namespace DFlat.Ram
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem planar_sparse (p : Planar G) : Nat.card G.edgeSet ≤ 3*n := by
  classical
  by_cases h : 3 ≤ n
  · have le := GraphMinor.Crossing.planar_edge_bound_univ (G := G) p (by simpa)
    rw [Fintype.card_fin,G.edgeFinset_card] at le
    rw [Nat.card_eq_fintype_card]
    omega
  · have h₁ := entries_bound (canonical_valid G)
    rw [entries_length (canonical_valid G)] at h₁
    have h₂ : n*n ≤ n*2 := Nat.mul_le_mul_left _ (by omega)
    omega

theorem CSR.linear {x : List ℕ} (h : CSR G x) (p : Planar G) :
    x.length ≤ 7 * (n+1) :=
  h.linear_of_sparse (planar_sparse p)

theorem PlanarCSRInput.word_count (input : PlanarCSRInput) : input.csrWords.length ≤ 7 * (input.vertexCount+1) :=
  input.csrEncodesGraph.linear input.isPlanar

end DFlat.Ram
