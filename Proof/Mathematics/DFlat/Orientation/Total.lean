import DFlat.Orientation.Verified
import ConfigurationBranch

/-!
Uniform face orientation in (Z4) extracted from the catalogue occurrence
used by the counting theorem. No extra condition on the found occurrence
is imposed. The primary theorem is direction; all_triangles also states
faciality independently of how a source triangle is presented.
-/
namespace DFlat.Orientation
open Plane Plane.Rotation Structure AllD Trace
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked (i : Fin 8202) : Checked (catalogue i) (rows i)
    (Structure.start i) (rest i) := by
  unfold catalogue rows Structure.start rest schedule
  by_cases h : i.val < 8200
  · simp only [dite_eq_left h]
    exact verified.proof i.val (AllD.count.symm ▸ h) (rows_count.symm ▸ h) (schedule_count.symm ▸ h)
  simp only [dite_eq_right h]
  split <;> exact sound [] (by decide +kernel)

theorem order (i : Fin 8202) : Order (catalogue i) (rows i) := (checked i).order

theorem regular (i : Fin 8202) : Regular (catalogue i) := (checked i).regular

variable {n e f : Nat} {G : Rotation n e f} {i : Fin 8202} {v : Nat → Fin (n+1)}

/-- The *same* global choice of orientation works at every internal
vertex, even across cut vertices. -/
theorem direction (t : G.Triangulated) (p : Appears G i v) :
    oriented (catalogue i) (rows i) G v ∨ oriented (catalogue i) (rows i) G.mirror v := by
  rcases p.turns with a|b
  · exact .inl ((checked i).all (direct t p.stars) a)
  · exact .inr ((checked i).all (reversed t p.stars) b)

private theorem flip (t : G.Triangulated) {x y z : Fin (n+1)}
    (q : G.mirror.Triangle x y z) : G.Triangle y x z := by
  obtain ⟨d,ex,ey,ez⟩ := q
  have inv (a) : G.prev a = G.step (G.step a) :=
    G.injective _ _ ((G.step_prev a).trans (t.tri a).symm)
  refine ⟨rev d,ey,by simpa only [head,rev_rev,mirror_tail] using ex,?_⟩
  simpa only [mirror_step,mirror_tail,head,rev_rev,inv,G.follows] using ez

/-- The oriented inner facial triangles of the source, read off consecutive
neighbors of an internal vertex. -/
def insideFace (g : Patch) (rs : Rows) (a b c : Nat) : Prop :=
  Internal g a ∧ Internal g b ∧ Internal g c ∧ (b,c) ∈ Rules.turns (row g rs a)

theorem z4 (t : G.Triangulated) (p : Appears G i v) :
    let face := insideFace (catalogue i) (rows i)
    InternalMap (catalogue i) G v ∧
      ((∀ a b c, face a b c → G.Triangle (v a) (v b) (v c)) ∨
       (∀ a b c, face a b c → G.Triangle (v a) (v c) (v b))) := by
  refine ⟨p.map,?_⟩
  rcases direction t p with h|h
  · exact .inl (fun a b c f => h a f.1 (b,c) f.2.2.2)
  · exact .inr (fun a b c f => rotate (direct t p.stars)
      (flip t (h a f.1 (b,c) f.2.2.2)))

/-- Every 3-cycle consisting of internal labels maps to a face. -/
theorem all_triangles (t : G.Triangulated) (p : Appears G i v) {a b c : Nat}
    (ha : Internal (catalogue i) a) (hb : Internal (catalogue i) b)
    (ab : adjacent (catalogue i) a b) (ac : adjacent (catalogue i) a c)
    (bc : adjacent (catalogue i) b c) :
    G.Triangle (v a) (v b) (v c) ∨ G.Triangle (v b) (v a) (v c) := by
  obtain ⟨d,x,y⟩ := p.map.edge a b ha hb ab
  obtain ⟨k,hk,ik,jk,eq⟩ := p.stars.lift a b ha hb ab d x y
  have q : G.Triangle (v a) (v b) (v k) := ⟨d,x,y,eq.symm⟩
  by_cases same : k = c
  · exact .inl (same ▸ q)
  exact .inr (across (direct t p.stars) (regular i) ha hb ab ik jk ac bc same q)

private theorem iff_of_direction {M : Rotation n e f} (simple : M.Triangles)
    (p : Appears G i v) (o : oriented (catalogue i) (rows i) M v)
    {a b c : Nat} (ha : Internal (catalogue i) a) (ab : adjacent (catalogue i) a b)
    (ac : adjacent (catalogue i) a c) :
    (b,c) ∈ Rules.turns (row (catalogue i) (rows i) a) ↔ M.Triangle (v a) (v b) (v c) := by
  refine ⟨o a ha (b,c),?_⟩
  intro tri
  let ns := row (catalogue i) (rows i) a
  have mem : b ∈ (Rules.turns ns).map Prod.fst := by
    unfold Rules.turns
    rw [List.map_fst_zip]
    · exact ((order i).adj a ha b).mpr ab
    · simp only [List.length_drop,List.length_append,List.length_take]
      omega
  obtain ⟨⟨b',d⟩,md,e⟩ := List.mem_map.mp mem
  change b' = b at e
  subst b'
  obtain ⟨y,u,w,r⟩ := o a ha (b,d) md
  obtain ⟨z,s,k,l⟩ := tri
  have same := simple.simple y z (u.trans s.symm) (w.trans k.symm)
  subst z
  have m : d ∈ ns := by
    have h := (List.of_mem_zip md).2
    exact (List.mem_append.mp h).elim List.mem_of_mem_drop List.mem_of_mem_take
  have eq := p.stars.localInj a d c ha (((order i).adj a ha d).mp m) ac (r.symm.trans l)
  exact eq ▸ md

/-- In the chosen orientation the source order agrees with the host face
test at every internal star, in both directions. -/
theorem direction_iff (t : G.Triangulated) (p : Appears G i v) :
    ∃ M : Rotation n e f, (M = G ∨ M = G.mirror) ∧
      ∀ a b c, Internal (catalogue i) a → adjacent (catalogue i) a b →
        adjacent (catalogue i) a c →
        ((b,c) ∈ Rules.turns (row (catalogue i) (rows i) a) ↔ M.Triangle (v a) (v b) (v c)) := by
  have h : G.Triangles := ⟨t.unique,t.tri⟩
  rcases direction t p with pos|neg
  · exact ⟨G,.inl rfl,fun _ _ _ => iff_of_direction h p pos⟩
  · exact ⟨G.mirror,.inr rfl,fun _ _ _ => iff_of_direction h.mirror p neg⟩

#print axioms direction_iff
#print axioms order
#print axioms regular
#print axioms direction
#print axioms z4
#print axioms all_triangles
end DFlat.Orientation
