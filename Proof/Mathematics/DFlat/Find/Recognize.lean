import DFlat.Cycles.Find
import DFlat.Structure.Immersion

/-! Recognize one candidate map using labels in the completed patch,
the incident darts at images of internal vertices and their face steps.
No traversal of the whole graph is needed for a separating-cycle test. -/
namespace DFlat.Find
open Trace Plane Plane.Rotation Structure

variable {n e f : Nat} {G : Rotation n e f} {g : Patch} {v : Nat → Fin (n+1)}
    {a : Spoke} {l : List Spoke}

def clean (g : Patch) := ∀ i, Internal g i →
    ∀ j, adjacent g i j → j < g.ring+g.inner

def neighborsAt (r : G.Rows) (x) := (r.incident x).map G.head

theorem at_iff (r : G.Rows) (x y) : y ∈ neighborsAt r x ↔ G.H x y := by
  simp only [neighborsAt,List.mem_map,r.mem,H,adj,head]

/-- Use the forward step even in the reflected case. On a triangle
the next dart in the reflected map is the reversal of the second
successor of the reversed original dart. -/
def turns (r : G.Rows) (back : Bool) (v : Nat → Fin (n+1)) (x : Spoke) :
    List Spoke → Bool
  | [] => true
  | y::ys =>
    let z := if x.2 = y.2 then y.1 else y.2
    (r.incident (v x.1)).any (fun d =>
      G.head d == v x.2 &&
      (if back then G.opposite (rev d) else G.opposite d) == v z) &&
    turns r back v y ys

theorem turns_ok (r : G.Rows) (t : G.Triangulated) (back : Bool) :
    turns r back v a l = true ↔ (if back then G.mirror else G).Oriented v a l := by
  induction l generalizing a with
  | nil => simp [turns,Oriented]
  | cons y ys ih =>
    have inv (d : Dart e) : G.prev d = G.step (G.step d) :=
      G.injective _ _ ((G.step_prev _).trans (t.tri _).symm)
    have eq (d : Dart e) : G.tail (rev (G.mirror.step d)) = G.opposite (rev d) := by
      rw [mirror_step,rev_rev,inv,G.follows]; rfl
    cases back <;>
      simp only [turns,Oriented,Triangle,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
        r.mem,ih,Bool.false_eq_true,ite_true,ite_false,mirror_tail,eq] <;> rfl

def checkVertex (r : G.Rows) (g : Patch) (v : Nat → Fin (n+1)) (i : Nat) :=
  let row := neighbors g i
  let darts := r.incident (v i)
  decide ((darts.take 13).length ≤ 12) &&
    (row.all fun j => (neighborsAt r (v i)).contains (v j)) &&
    (darts.all fun d => row.any (fun j => v j == G.head d)) &&
    (row.all fun j => row.all fun k => v j != v k || j == k) &&
    ((vertices g).all fun j =>
      (v i != v j || i == j) &&
      (!row.contains j || darts.all fun d =>
        G.head d != v j || row.any (fun k =>
          (neighbors g j).contains k && v k == G.opposite d)))

def check (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (v : Nat → Fin (n+1)) : Bool :=
  ((vertices g).all fun i => checkVertex r g v i) &&
  (turns r false v a (l++[a]) || turns r true v a (l++[a]))

def satisfies (t : G.Triangulated) (g : Patch) (a : Spoke) (l : List Spoke)
    (v : Nat → Fin (n+1)) :=
  InternalMap g G v ∧ Stars g G v ∧
  (∀ i, Internal g i → ∀ y, G.H (v i) y ↔
    ∃ b, b < g.ring+g.inner ∧ adjacent g i b ∧ v b = y) ∧
  (G.Oriented v a (l++[a]) ∨ G.mirror.Oriented v a (l++[a])) ∧
  (∀ y, interior g v y → t.graph.degree y ≤ 12)

theorem check_iff (r : G.Rows) (t : G.Triangulated) (ok : clean g) :
    check r g a l v = true ↔ satisfies t g a l v := by
  have bound (z) : min 13 z ≤ 12 ↔ z ≤ 12 := by omega
  simp only [check,checkVertex,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.any_eq_true,List.length_take,bound,r.size t,r.mem,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,mem_vertices,mem_neighbors,at_iff,turns_ok r t,ite_true,
    Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨h,turn⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,turn,?_⟩
    · intro i j hi hj eq
      exact ((h i hi).2 j hj).1.resolve_left (fun n => n eq)
    · exact fun i j hi _ e => (h i hi).1.1.1.2 j e
    · intro i j k hi ij ik eq
      exact ((h i hi).1.2 j ij k ik).resolve_left (fun n => n eq)
    · intro i j hi hj e d li lj
      have hh := ((h i hi).2 j hj).2.resolve_left (fun n => n e)
      obtain ⟨k,mk,kj,eq⟩ := (hh d li).resolve_left (fun n => n lj)
      exact ⟨_,ok _ hi _ mk,mk,kj,eq⟩
    · intro i hi y
      constructor
      · rintro ⟨d,hd,rfl⟩
        obtain ⟨k,mk,e⟩ := (h i hi).1.1.2 d hd
        exact ⟨_,ok _ hi _ mk,mk,e⟩
      · rintro ⟨j,_,e,rfl⟩
        exact (h i hi).1.1.1.2 j e
    · rintro _ ⟨i,p,q,rfl⟩
      exact (h i ⟨p,q⟩).1.1.1.1
  · rintro ⟨m,stars,nb,turn,deg⟩
    refine ⟨?_,turn⟩
    intro i hi
    refine ⟨⟨⟨⟨deg _ ⟨i,hi.1,hi.2,rfl⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · exact fun j e => (nb _ hi _).mpr ⟨j,ok _ hi _ e,e,rfl⟩
    · intro d hd
      obtain ⟨j,_,adj,eq⟩ := (nb _ hi (G.head d)).mp ⟨d,hd,rfl⟩
      exact ⟨_,adj,eq⟩
    · intro j ij k ik
      by_cases eq : v j = v k
      · exact .inr (stars.localInj _ _ _ hi ij ik eq)
      · exact .inl eq
    · intro j hj
      constructor
      · by_cases eq : v i = v j
        · exact .inr (m.inj _ _ hi hj eq)
        · exact .inl eq
      · by_cases e : adjacent g i j
        · right
          intro d hd
          by_cases eq : G.head d = v j
          · obtain ⟨k,_,a,b,c⟩ := stars.lift _ _ hi hj e _ hd eq
            exact .inr ⟨k,a,b,c⟩
          · exact .inl eq
        · exact .inl e

end DFlat.Find
