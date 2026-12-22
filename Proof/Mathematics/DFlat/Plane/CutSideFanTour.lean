import DFlat.Plane.CutSideFanBare

namespace DFlat.Plane.Rotation.Rim
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {q : Bool} {a b c d z u : Fin (n+1)}
    (r : Rim G ds q) (cy : G.Cycle ds)

include cy in
private theorem orbit_size {l : List (Fin (n+1))} (ha : a ∈ ds.map G.tail)
    (inList : a ∈ l) (closed : ∀ i ∈ l, r.move i ∈ l) : ds.length ≤ l.length := by
  suffices ds.map G.tail ⊆ l by simpa using cy.simple.length_le_of_subset this
  intro j hj
  have path := r.walk cy ha hj
  clear hj
  induction path with
  | refl => exact inList
  | next _ ih => exact closed _ ih

private theorem fill {l : List (Fin (n+1))} (nd : l.Nodup) (sub : l ⊆ ds.map G.tail)
    (len : ds.length = l.length) (member : u ∈ ds.map G.tail) : u ∈ l := by
  apply Classical.byContradiction
  intro missing
  have h := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (l₂ := ds.map G.tail) ((List.cons_subset).mpr ⟨member,sub⟩)
  simp [len] at h; omega

include cy in
theorem seq4 (len : 4 ≤ ds.length) (ha : a ∈ ds.map G.tail) :
    [a,r.move a,r.move (r.move a),r.move (r.move (r.move a))].Nodup := by
  let b := r.move a
  let c := r.move b
  let d := r.move c
  have hb := r.on_cycle cy ha
  have hc := r.on_cycle cy hb
  have ne : a ≠ b := by
    intro eq
    have t := r.orbit_size cy ha (l:=[a]) (.head _) (by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact List.mem_singleton.mpr eq.symm)
    simp at t;omega
  have ac : a ≠ c := by
    intro eq
    have t := r.orbit_size cy ha (l:=[a,b]) (.head _) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with u|u
      · rw [u];exact .tail _ (.head _)
      · rw [u,show r.move b = _ from eq.symm];exact .head _)
    simp at t;omega
  have ad : a ≠ d := by
    intro eq
    have t := r.orbit_size cy ha (l:=[a,b,c]) (.head _) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|e|e
      · exact .tail _ (.head _)
      · rw [e];exact .tail _ (.tail _ (.head _))
      rw [e,show r.move c = _ from eq.symm]
      exact .head _)
    simp at t;omega
  have bc : b ≠ c := fun e => ne (r.move_inj ha hb e)
  have bd : b ≠ d := fun e => ac (r.move_inj ha hc e)
  have cd : c ≠ d := fun e => bc (r.move_inj hb hc e)
  change [a,b,c,d].Nodup
  simp [ne,ac,ad,bc,bd,cd]

include cy in
theorem seq5 (len : ds.length = 5) (ha : a ∈ ds.map G.tail) :
    [a,r.move a,r.move (r.move a),r.move (r.move (r.move a)),
      r.move (r.move (r.move (r.move a)))].Nodup := by
  let b := r.move a
  let c := r.move b
  let d := r.move c
  have hb := r.on_cycle cy ha
  have ne : a ≠ r.move d := by
    intro eq
    have t := r.orbit_size cy ha (l:=[a,b,c,d]) (.head _) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with f|f|f|f
      · rw [f];exact .tail _ (.head _)
      · rw [f];exact .tail _ (.tail _ (.head _))
      · rw [f];exact .tail _ (.tail _ (.tail _ (.head _)))
      rw [f,← eq]
      exact .head _)
    simp at t;omega
  have t := r.seq4 cy (by omega) ha
  have h := r.seq4 cy (by omega) hb
  change (a::[b,c,d,r.move d]).Nodup
  have m : a ∉ [b,c,d] := (List.nodup_cons.mp t).1
  refine List.nodup_cons.mpr ⟨?_,h⟩
  intro p
  change a ∈ [b,c,d] ++ [r.move d] at p
  exact (List.mem_append.mp p).elim m (fun e => ne (List.mem_singleton.mp e))

include cy in
theorem fourth (len : ds.length = 4) (ha : a ∈ ds.map G.tail)
    (ab : r.move a = b) (bc : r.move b = c) (cd : r.move c = d) :
    [a,b,c,d].Nodup ∧ r.move d = a ∧ ∀ i ∈ ds.map G.tail, i ∈ [a,b,c,d] := by
  subst b c d
  have nd := r.seq4 cy (by omega) ha
  have hb := r.on_cycle cy ha
  have hc := r.on_cycle cy hb
  have hd := r.on_cycle cy hc
  have sub : [a,r.move a,r.move (r.move a),r.move (r.move (r.move a))] ⊆ ds.map G.tail := by
    simp [List.cons_subset,ha,hb,hc,hd]
  have all (x) (h : x ∈ ds.map G.tail) := fill nd sub len h
  refine ⟨nd,?_,all⟩
  have hp := all _ (r.reverse a ha).1
  have pre : r.move (r.prev a) = a := (r.reverse a ha).2
  have m := (List.nodup_cons.mp nd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp m
  rcases hp with h|h|h|h <;> rw [h] at pre <;> grind

include cy in
theorem fifth (len : ds.length = 5) (ha : a ∈ ds.map G.tail)
    (ab : r.move a = b) (bc : r.move b = c) (cd : r.move c = d) (dz : r.move d = z) :
    [a,b,c,d,z].Nodup ∧ r.move z = a ∧ ∀ i ∈ ds.map G.tail, i ∈ [a,b,c,d,z] := by
  subst b c d z
  have nd := r.seq5 cy len ha
  have hb := r.on_cycle cy ha
  have hc := r.on_cycle cy hb
  have hd := r.on_cycle cy hc
  have hz := r.on_cycle cy hd
  have all (x) (h : x ∈ ds.map G.tail) := fill nd
    (by simp [List.cons_subset,ha,hb,hc,hd,hz]) len h
  refine ⟨nd,?_,all⟩
  have hp := all _ (r.reverse a ha).1
  have pre : r.move (r.prev a) = a := (r.reverse a ha).2
  have m := (List.nodup_cons.mp nd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp m
  rcases hp with h|h|h|h|h <;> rw [h] at pre <;> grind

end DFlat.Plane.Rotation.Rim
