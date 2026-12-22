module

public import Euler
public import Partitions

/-! Connecting side assignment to the spherical face count for each
connected input with an edge. No rotation is assumed in the input. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor.LRPlanarity GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open PortEuler

variable {n : ℕ} {G : SimpleGraph (Fin n)} {T : Forest n}
    {order : ContourOrder n} {color : Coloring n}

def SphericalOrder (G : SimpleGraph (Fin n)) (T : Forest n) (order : ContourOrder n) : Prop :=
  ∃ (dfs : T.IsDFS G) (ok : ValidContourOrder T G order),
    n + Nat.card (Faces dfs ok) = Nat.card G.edgeSet + 2

theorem Signed.spherical (sign : Signed G T color) (conn : G.Connected)
    (edge : Nonempty (Dart G)) :
    SphericalOrder G T (signedContourOrder T G color) :=
  ⟨sign.1,sign.2.2.2.1,euler sign.1 sign.2.2.2.1 conn edge sign.2.2.2.2.2⟩

theorem Flex.bySide_spherical {sign : Arc n → Color} {b : Fin n → List (Arc n)}
    (high : Flex.MaxSigns T G color sign) (bk : Flex.Buckets T G b)
    (dfs : T.IsDFS G) (fc : T.ForkConstraints G color) (wa : T.WeakAlignment G color)
    (conn : G.Connected) (edge : Nonempty (Dart G)) :
    ∃ r : Flex.Routing n, r.selected T G color = (fun v => Flex.bySide sign (b v)) ∧
      SphericalOrder G T (@Flex.traceOrder n r T G color) := by
  obtain ⟨r,eq,ok,_,na⟩ := Flex.valid_bySide high bk dfs fc wa
  exact ⟨r,eq,dfs,ok,euler dfs ok conn edge na⟩

/-- The computed signs are sufficient to specify a spherical order.
The time bound stops at the assignment, not at the later task of
writing out the order or its face traversal. -/
theorem signed_geometry {x : List ℕ} (h : CSR G x) (plane : Planar G)
    (conn : G.Connected) (edge : Nonempty (Dart G))
    (w : ℕ) (hw : wordSize 42 n ≤ w) (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w recoverProgram s t steps ∧ steps ≤ 14000*(n+1) ∧
      ∃ (search : Search) (color : Coloring n),
        depthFirstSearch (List.ofFn (rowView n x)).toArray = some search ∧
        SearchAt n (2*Nat.card G.edgeSet) t search ∧
        OutgoingAt n t (bucketOrder n search.edges) ∧
        Signed G (search.forest n) color ∧
        SphericalOrder G (search.forest n) (signedContourOrder (search.forest n) G color) ∧
        ∀ i, i < search.edges.size → ∀ u v : Fin n,
          search.edges[i]!.source = u.val → search.edges[i]!.target = v.val →
          (t.arrs outArr)[i]? = some (Undo.bit (color (u,v))) := by
  obtain ⟨t,k,ex,tm,a,c,eq,hs,ho,valid,m⟩ := recoverProgram_spec h plane w hw s input
  exact ⟨t,k,ex,tm,a,c,eq,hs,ho,valid,valid.spherical conn edge,m⟩

end DFlat.Ram
