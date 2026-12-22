module

public import Ram.CSR
public import GraphMinor.HP25.Web

/-! Input and output of Theorem 1.1. The program receives the CSR words.
The graph and its planarity witness specify the valid inputs and outputs. -/

@[expose] public section
namespace DFlat.Ram
variable {n : ℕ}

def Planar (G : SimpleGraph (Fin n)) : Prop :=
  Nonempty (GraphMinor.HP25.PlaneEmbedding G Set.univ)

/-- A planar graph and a matching CSR encoding. Only csrWords are passed to the RAM. -/
structure PlanarCSRInput where
  vertexCount : ℕ
  graph : SimpleGraph (Fin vertexCount)
  csrWords : List ℕ
  isPlanar : Planar graph
  csrEncodesGraph : CSR graph csrWords

/-- The output words encode a proper four-coloring in vertex order. -/
def IsFourColoringOutput (G : SimpleGraph (Fin n)) (y : List ℕ) : Prop :=
  ∃ f : Fin n → Fin 4, y = List.ofFn (fun i => (f i).val) ∧
    ∀ u v, G.Adj u v → f u ≠ f v

end DFlat.Ram
