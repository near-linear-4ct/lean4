import DFlat.Rules.Wheel
import DFlat.Structure.Immersion

/-!
A finite witness of an occurrence in a labelled triangle list. Known
images in Copy.labels use label + 1. A zero marks a missing ring vertex.
Some ring images may be retained to bridge gaps at cut vertices.
-/
namespace DFlat.Cartwheel.Probe
open Plane Structure Trace Rules Rules.Wheel

structure Evidence where
  id : Fin 8202
  copy : Rules.Copy

def addr (m : Evidence) (i : Nat) := m.copy.atV i - 1
def present (m : Evidence) (i : Nat) := m.copy.atV i != 0

def needs (g : Patch) (m : Evidence) : List (Nat × Nat) :=
  (vertices g).map fun i => (addr m i,(Star.row g m.copy.orders i).length)

def test (g : Patch) (m : Evidence) (tri : Triples) (i : Nat) :=
  let r := Star.row g m.copy.orders i
  let z := addr m i
  present m i && distinct r && r.all (fun j => (neighbors g i).contains j) &&
    (neighbors g i).all r.contains && r.any (present m) &&
    decide (((turns r).filter fun p => present m p.1 && !(present m p.2)).length ≤ 1) &&
    (r.all fun j => !(present m j) || tri.any (fun p => p.1 == z &&
      (p.2.1 == addr m j || p.2.2 == addr m j))) &&
    (turns r).all (fun p => !(present m p.1 && present m p.2) ||
      tri.contains (z,addr m p.1,addr m p.2))

def check (g : Patch) (s : Spoke) (l : List Spoke) (m : Evidence) (tri : Triples) :=
  Star.check g m.copy.orders s l && (vertices g).all (test g m tri)

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {g : Patch} {m : Evidence} {tri : Triples} {s : Spoke} {l : List Spoke}
    {F : Nat → Fin (n+1)} {x : Fin (n+1)}

theorem align (t : G.Triangulated)
    (spins : ∀ p ∈ tri, Rules.Rotation.Turn G (F p.1) (F p.2.1) (F p.2.2))
    (meets : ∀ p ∈ needs g m, t.graph.degree (F p.1) = p.2 ∧ t.graph.Ball x 2 (F p.1))
    (ok : check g s l m tri = true) :
    ∃ u, Star.Aligned t g m.copy.orders u ∧ ∀ i, Internal g i → t.graph.Ball x 2 (u i) := by
  classical
  have exactAt (i) (hi : Internal g i) :=
    meets _ (List.mem_map_of_mem (f:=fun i => (addr m i,(Star.row g m.copy.orders i).length))
      (mem_vertices.mpr hi))
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp ok
  simp only [List.all_eq_true,mem_vertices,test,Bool.and_eq_true,distinct_iff,
    List.contains_iff_mem,mem_neighbors,List.any_eq_true,decide_eq_true_eq] at rows
  let base := F ∘ addr m
  have fill (i : Nat) (hi : Internal g i) :
      ∃ w, (∀ j, present m j = true → w j = base j) ∧
        ((Star.row g m.copy.orders i).map w).Perm (t.graph.nb (base i)) ∧
        ∀ p ∈ turns (Star.row g m.copy.orders i), Rules.Rotation.Turn G (base i) (w p.1) (w p.2) := by
    obtain ⟨⟨⟨⟨⟨⟨⟨_,nd⟩,_⟩,_⟩,ne⟩,gap⟩,edges⟩,spin⟩ := rows i hi
    apply Rules.Rotation.expand t nd (exactAt i hi).1.symm ne gap
    · intro j hj known
      have edge := edges j hj
      simp only [known,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,
        beq_iff_eq] at edge
      obtain ⟨p,hp,e₁,e₂⟩ := edge
      rcases Bool.or_eq_true_iff.mp e₂ with h|h
      · have e := (spins p hp).edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
      · have e := (spins p hp).again.choose_spec.edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
    · intro p hp hp₁ hp₂
      have a := spin p hp
      simp only [hp₁,hp₂,Bool.and_self,Bool.not_true,Bool.false_or] at a
      exact spins _ (List.contains_iff_mem.mp a)
  let f := fun i => if hi : Internal g i then (fill i hi).choose else F
  have eq (i) (hi : Internal g i) : f i = (fill i hi).choose := by simp [f,hi]
  have loc : Star.Local t g m.copy.orders base f := by
    constructor
    · intro i hi j
      obtain ⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,_⟩,_⟩,_⟩,_⟩ := rows i hi
      exact ⟨a j,b j⟩
    · intro i hi j hj
      rw [eq i hi]
      exact (fill i hi).choose_spec.1 _ (rows j hj).1.1.1.1.1.1.1
    · intro i hi
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.1
    · intro i hi j k z
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.2 (j,k) (List.contains_iff_mem.mp z)
  obtain ⟨u,hu,al⟩ := Star.align loc shape
  refine ⟨u,al,?_⟩
  intro i hi
  rw [hu i hi]
  exact (exactAt i hi).2
end DFlat.Cartwheel.Probe
