import DFlat.Rules.Alignment

/-! Realizing small wheels using internal labels and oriented triangles
only. Ring positions are unknown. Consecutive known neighbors at each
internal vertex suffice to complete its star, and Star.align reconciles
the different completions. -/
namespace DFlat.Rules.Wheel
open Plane Structure Trace Rotation

abbrev Triples := List (Nat × Nat × Nat)
def fan (i : Nat) (row : List Nat) : Triples := (turns row).flatMap fun p =>
  [(i,p.1,p.2),(p.2,i,p.1),(p.1,p.2,i)]

def Known (g : Patch) (i : Nat) : Bool := decide (g.ring ≤ i ∧ i < g.ring + g.inner)
@[simp] theorem known_iff {g : Patch} {i} : Known g i = true ↔ Internal g i := by
  simp [Known,Internal]

structure Stamp where
  id : Fin 8202
  order : Star.Rows
  image : List Nat

def atCore (g : Patch) (m : Stamp) (i : Nat) := (m.image[i-g.ring]?).getD 0

def rowCheck (g : Patch) (m : Stamp) (degs : List Nat) (tri : Triples) (i : Nat) :=
  let u := atCore g m
  let r := Star.row g m.order i
  distinct r && r.all (fun j => (neighbors g i).contains j) &&
    (neighbors g i).all r.contains && degs[u i]? == some r.length &&
    r.any (Known g) &&
    decide (((turns r).filter (fun p => Known g p.1 && !(Known g p.2))).length ≤ 1) &&
    (r.all fun j => !(Known g j) || tri.any (fun p => p.1 == u i && (p.2.1 == u j || p.2.2 == u j))) &&
    (turns r).all (fun p => !(Known g p.1 && Known g p.2) ||
      tri.contains (u i, u p.1, u p.2))

def check (g : Patch) (a : Spoke) (l : List Spoke) (m : Stamp)
    (degs : List Nat) (tri : Triples) :=
  Star.check g m.order a l && (vertices g).all (rowCheck g m degs tri)

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {g : Patch} {m : Stamp} {degs : List Nat} {tri : Triples} {a : Spoke} {l : List Spoke}
  {v : Nat → Fin (n+1)} {x : Fin (n+1)}

structure Model (t : G.Triangulated) (x : Fin (n+1)) (v : Nat → Fin (n+1))
    (degs : List Nat) (tri : Triples) : Prop where
  degree : ∀ i d, degs[i]? = some d → t.graph.degree (v i) = d
  near : ∀ i, i < degs.length → t.graph.Near x 2 (v i)
  spin : ∀ p ∈ tri, Turn G (v p.1) (v p.2.1) (v p.2.2)

theorem fan_real (t : G.Triangulated) {i : Nat} {r : List Nat}
    (h : ∀ p ∈ turns r, Turn G (v i) (v p.1) (v p.2)) :
    ∀ p ∈ fan i r, Turn G (v p.1) (v p.2.1) (v p.2.2) := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact h j hj
  · exact (h j hj).rotate t
  · exact ((h j hj).rotate t).rotate t

theorem realizeOn (model : Model t x v degs tri) (ok : check g a l m degs tri = true)
    {P : Fin (n+1) → Prop} (within : ∀ i, i < degs.length → P (v i)) :
    ∃ u, Star.Aligned t g m.order u ∧ ∀ i, Internal g i → P (u i) := by
  classical
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp ok
  simp only [List.all_eq_true,mem_vertices,rowCheck,Bool.and_eq_true,distinct_iff,
    List.contains_iff_mem,mem_neighbors,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at rows
  let base := v ∘ atCore g m
  have fill (i) (hi : Internal g i) :
      ∃ w, (∀ j, Known g j = true → w j = base j) ∧
      ((Star.row g m.order i).map w).Perm (t.graph.nb (base i)) ∧
      ∀ p ∈ turns (Star.row g m.order i), Turn G (base i) (w p.1) (w p.2) := by
    obtain ⟨⟨⟨⟨⟨⟨⟨nd,_⟩,_⟩,degree⟩,ne⟩,gap⟩,edges⟩,spin⟩ := rows i hi
    apply expand t nd (model.degree _ _ degree).symm ne gap
    · intro j mem kj
      have edge := edges j mem
      simp only [kj,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
      obtain ⟨p,hp,e₁,e₂⟩ := edge
      rcases Bool.or_eq_true_iff.mp e₂ with h|h
      · have e := (model.spin p hp).edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
      · have e := (model.spin p hp).again.choose_spec.edge
        rw [e₁,beq_iff_eq.mp h] at e
        exact e
    · intro p hp hp₁ hp₂
      have h := spin p hp
      simp only [hp₁,hp₂,Bool.and_self,Bool.not_true,Bool.false_or] at h
      exact model.spin _ (List.contains_iff_mem.mp h)
  let f := fun i => if h : Internal g i then (fill i h).choose else base
  have eq (i) (hi : Internal g i) : f i = (fill i hi).choose := by simp [f,hi]
  have loc : Star.Local t g m.order base f := by
    constructor
    · intro i hi j
      obtain ⟨⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := rows i hi
      exact ⟨a j,b j⟩
    · intro i hi j hj
      rw [eq i hi]
      exact (fill i hi).choose_spec.1 _ (known_iff.mpr hj)
    · intro i hi
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.1
    · intro i hi j k pair
      rw [eq i hi]
      exact (fill i hi).choose_spec.2.2 (j,k) (List.contains_iff_mem.mp pair)
  obtain ⟨u,hu,align⟩ := Star.align loc shape
  refine ⟨u,align,?_⟩
  intro i hi
  rw [hu i hi]
  exact within _ (List.getElem?_eq_some_iff.mp (rows i hi).1.1.1.1.2).choose

theorem realize (model : Model t x v degs tri) (ok : check g a l m degs tri = true) :
    ∃ u, Star.Aligned t g m.order u ∧ ∀ i, Internal g i → t.graph.Near x 2 (u i) :=
  realizeOn model ok model.near

end DFlat.Rules.Wheel
