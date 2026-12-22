import DFlat.Plane.RingRegions
import DFlat.Recurrence.Nesting

namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence Recurrence.Tree
variable {n e f K : Nat} {G : Rotation n e f} {L : List (List (Dart e))}

abbrev Part (n : Nat) (L : List (List (Dart e))) := Cell (Fin (n+1)) (Label L)
abbrev Domains (n : Nat) (L : List (List (Dart e))) := Regions (Fin (n+1)) (Label L)

/-- A cell knows its parent ring, its own vertices and the rings of
its immediate children. Vertex and ring permutations keep the original
identities. Modified sizes can vary with the child coloring decisions. -/
structure Decomposition (G : Rotation n e f) (L : List (List (Dart e)))
    (root : Fin (n+1)) (D : Domains n L) (cs : List (Part n L)) : Prop where
  off : ∀ d ∈ L, root ∉ d.map G.tail
  rim : ∀ i, (D.rim i = .three ↔ i.val.length = 3) ∧
    (D.rim i = .four ↔ i.val.length = 4) ∧ (D.rim i = .five ↔ i.val.length = 5)
  boundary : ∀ i, D.border i = i.val.map G.tail
  interior : ∀ i z, z ∈ D.core i ↔ G.off i.val z ∧ ¬Inside G.H (G.off i.val) root z
  nested : D.laminar
  preorder : Layout D.rim [none] cs
  direct : ∀ c ∈ cs, D.Describes (List.finRange (n+1)) c
  vertices : (cs.flatMap Cell.own).Perm (List.finRange (n+1))
  children : (cs.flatMap Cell.kids).Perm L.attach
  count : cs.length = L.length + 1

theorem decompose (t : G.Triangulated) (obs : ∀ ds ∈ L, G.Obstructing ds)
    (free : ∀ ds ∈ L, G.Chordless ds) (pair : Apart G L) :
    ∃ x D cs, Decomposition G L x D cs := by
  obtain ⟨x,D,off,lam,border,core,rims,_,nd⟩ := ring_regions t L obs free pair
  obtain ⟨cs,h,vertices,kids,desc⟩ :=
    D.build lam (List.finRange (n+1)) (fun i => List.mem_finRange i) (List.nodup_finRange _)
      (L.attach.length+1) none L.attach (by omega) nd (fun a => by simp [Regions.under])
  have cnt := h.length
  rw [kids.length_eq,List.length_attach] at cnt
  exact ⟨x,D,cs,off,rims,border,core,lam,h,desc,vertices,kids,cnt⟩

theorem Decomposition.shrink {x D cs} (d : Decomposition G L x D cs)
    (many : n+1 ≤ K * L.length) (size : Part n L → Nat)
    (fits : ∀ c ∈ cs, size c ≤ ceiling D.rim c) :
    Branch K (n+1) (recursive (n+1) L.length size cs) ∧
    2*K * (recursive (n+1) L.length size cs).sum + (n+1) ≤ 2*K * (n+1) ∧
    2 * (recursive (n+1) L.length size cs).sum + L.length ≤ 2*(n+1) ∧
    (cs.map size).sum ≤ n+1+7*L.length := by
  have own := d.vertices.length_eq
  have edges := d.children.length_eq
  rw [List.length_finRange] at own
  rw [List.length_attach] at edges
  have pos : 0 < L.length := by
    by_cases z : L.length = 0
    · rw [z,Nat.mul_zero] at many;omega
    · omega
  have result := d.preorder.cost (K:=K) size fits (by omega) (by rw [own,edges];exact many)
  dsimp only at result
  rw [own,edges] at result
  obtain ⟨ps,_,sz,_,_,b,h,half,total,_⟩ := result
  rw [recursive_eq _ _ sz]
  exact ⟨b,h,half,by rw [← sz];exact total⟩

#print axioms decompose
#print axioms Decomposition.shrink
end DFlat.Plane.Rotation.Laminar
