import DFlat.Plane.Ear
import DFlat.Charge.FromRotation

namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f}

private theorem many (G : Rotation n e f) (h : G.Simple) (n3 : 3 ≤ n+1) :
    3*(f+1) ≤ 2*e := by
  let pick := fun i => (G.hasFace i).choose
  let row := fun i => [pick i,G.step (pick i),G.step (G.step (pick i))]
  have same (i d) (m : d ∈ row i) : G.face d = i := by
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [G.stays,pick,(G.hasFace i).choose_spec]
  have ne (a) : G.step a ≠ a := fun eq => h.noLoop a ((congrArg G.tail eq).symm.trans (G.follows a))
  have nd (i) : (row i).Nodup := by
    simp [row,Ne.symm (ne _), Ne.symm (h.not_two n3 _)]
  have rows (l : List (Fin (f+1))) (u : l.Nodup) :
      (l.flatMap row).Nodup ∧ (l.flatMap row).length = 3*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at u
      obtain ⟨good,eq⟩ := ih u.2
      rw [List.flatMap_cons,List.nodup_append,List.length_append,eq]
      refine ⟨⟨nd _,good,?_⟩,?_⟩
      · intro x hx y hy he
        obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hy
        have e : i = a := (same i y hy).symm.trans ((congrArg G.face he.symm).trans (same a x hx))
        exact u.1 (e ▸ hi)
      · rw [show (row a).length = 3 from rfl,List.length_cons]
        omega
  have size (l : List (Fin e)) : (dirs l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (dirs l).length + 2 = 2*(l.length+1)
      omega
  obtain ⟨no,eq⟩ := rows _ (List.nodup_finRange _)
  have card := no.length_le_of_subset (fun d _ => dirs_mem d)
  rw [eq,size,List.length_finRange,List.length_finRange] at card
  exact card

theorem Simple.edge_bound (h : G.Simple) (s : G.Spherical) (n3 : 3 ≤ n+1) :
    e ≤ 3*(n+1)-6 := by
  have := many G h n3
  unfold Spherical at s
  omega

theorem Triangulated.size_exact (t : G.Triangulated) : e = 3*(n+1)-6 := by
  have h := t.euler
  rw [t.handshaking] at h
  omega

theorem Simple.progress (h : G.Simple) (s : G.Spherical) (n4 : 4 ≤ n+1) :
    G.Triangulated ∨ ∃ a, G.Diagonal a := by
  by_cases done : ∀ a, G.step (G.step (G.step a)) = a
  · exact .inl ⟨s,n4,h.noLoop,h.unique,done⟩
  obtain ⟨a,l⟩ := Classical.not_forall.mp done
  rcases h.diagonal s (by omega) l with p | p | p <;> exact .inr ⟨_,p⟩

end DFlat.Plane.Rotation
