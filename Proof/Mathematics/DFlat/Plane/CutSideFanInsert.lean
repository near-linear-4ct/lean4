import DFlat.Plane.CutSideFanTour

namespace DFlat.Plane.Rotation.Fan
open DFlat.Plane.Rotation.Insert

variable {n e f : Nat} {G : Rotation n e f} {a b : Dart e}

def extra {α : Type} (u v x y : α) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def Preserves {j k} (M : Rotation n j k) (G : Rotation n e f) (a : Dart e) :=
  ∀ b, G.face b ≠ G.face a → M.Triangle (G.tail b) (G.head b) (G.opposite b)

private theorem full (simple : G.Simple) (sphere : G.Spherical)
    (size : e = 3*(n+1)-6) (order : 4 ≤ n+1) : G.Triangulated := by
  rcases simple.progress sphere order with h|⟨d,p⟩
  · exact h
  · have := (inserted_simple simple p).edge_bound (inserted_spherical sphere p) (by omega)
    omega

private theorem diagonal
    (nd : [G.head a,G.head (G.step a),G.head (c G a),G.head (d G a)].Nodup)
    (fresh : ¬G.H (G.head a) (G.head (c G a))) : G.Diagonal a := by
  have n : [a,G.step a,c G a,d G a].Nodup := by
    have m : ([a,G.step a,c G a,d G a].map G.head).Nodup := nd
    exact (List.pairwise_map.mp m).imp (fun {i j} h e => h (congrArg _ e))
  refine ⟨n,?_,fresh⟩
  exact fun p => (List.nodup_cons.mp nd).1 (.tail _ (p.symm ▸ List.mem_cons_self))

theorem old_arc (p : G.Diagonal a) (b : Dart e) :
    (inserted p).tail (old b) = G.tail b ∧ (inserted p).head (old b) = G.head b := by
  obtain ⟨t,_⟩ := inserted_updates p
  exact ⟨t b,t (rev b)⟩

private theorem uncut (p : G.Diagonal a) (ne : G.face b ≠ G.face a) :
    (inserted p).step (old b) = old (G.step b) ∧
    (inserted p).face (old b) ≠ (inserted p).face (old a) := by
  have na : b ≠ a := fun e => ne (congrArg _ e)
  have nb : b ≠ G.step a := fun e => ne ((congrArg _ e).trans (G.stays _))
  have nc : b ≠ c G a := by rintro rfl; simp [c,G.stays] at ne
  obtain ⟨_,_,_,_,_,_,_,step,face,_,_⟩ := inserted_updates p
  refine ⟨step b na nc,?_⟩
  rw [face,face,ite_eq_right (not_or.mpr ⟨nb,nc⟩)]
  split
  · intro eq
    have p := congrArg Fin.val eq
    simp at p
    omega
  · exact fun eq => ne (Fin.castSucc_inj.mp eq)

theorem first_preserves (p : G.Diagonal a) : Preserves (inserted p) G a := by
  intro b ne
  obtain ⟨x,y⟩ := old_arc p b
  refine ⟨old b,x,y,?_⟩
  rw [(uncut p ne).1]
  exact (old_arc p _).2

private theorem two_preserve (p : G.Diagonal a) (m : (inserted p).Diagonal (old a)) :
    Preserves (inserted m) G a := by
  intro b ne
  obtain ⟨k,h⟩ := uncut p ne
  have t := first_preserves m _ h
  rw [(old_arc p b).1,(old_arc p b).2,opposite,k,(old_arc p _).2] at t
  exact t

/-- Insert exactly the requested diagonal and retain every other face. -/
theorem four (simple : G.Simple) (sphere : G.Spherical) (order : 4 ≤ n+1)
    (size : e+1 = 3*(n+1)-6)
    (nd : [G.head a,G.head (G.step a),G.head (c G a),G.head (d G a)].Nodup)
    (fresh : ¬G.H (G.head a) (G.head (c G a))) :
    ∃ M : Rotation n (e+1) (f+1), M.Triangulated ∧ Preserves M G a ∧
      ∀ u v, M.H u v ↔ G.H u v ∨ extra (G.head a) (G.head (c G a)) u v := by
  let p := diagonal nd fresh
  exact ⟨inserted p,full (inserted_simple simple p) (inserted_spherical sphere p) size order,
    first_preserves p,inserted_adj p⟩

/-- After the first insertion the remaining quadrilateral starts with
the new diagonal. The next diagonal uses the same initial vertex. -/
theorem five (simple : G.Simple) (sphere : G.Spherical) (order : 4 ≤ n+1)
    (size : e+2 = 3*(n+1)-6)
    (nd : [G.head a,G.head (G.step a),G.head (c G a),G.head (d G a),
           G.head (G.step (d G a))].Nodup)
    (fresh : ¬G.H (G.head a) (G.head (c G a)))
    (next : ¬G.H (G.head a) (G.head (d G a))) :
    ∃ M : Rotation n (e+2) (f+2), M.Triangulated ∧ Preserves M G a ∧
      ∀ u v, M.H u v ↔ G.H u v ∨ extra (G.head a) (G.head (c G a)) u v ∨
        extra (G.head a) (G.head (d G a)) u v := by
  have no := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at no
  have pre : [G.head a,G.head (G.step a),G.head (c G a),G.head (d G a)].Nodup := by
    simp [not_or]; grind
  let p := diagonal pre fresh
  let L := inserted p
  obtain ⟨_,_,q,sa,sp,_,_,keep,_⟩ := inserted_updates p
  have x : L.head (old a) = G.head a := (old_arc p a).2
  have y : L.head (L.step (old a)) = G.head (c G a) := by
    change (inserted p).head ((inserted p).step _) = _
    rw [sa]; exact q
  have z : c L (old a) = old (d G a) := by
    unfold c L
    rw [sa,sp]
  have w : L.head (c L (old a)) = G.head (d G a) := by rw [z];exact (old_arc p _).2
  have neq : d G a ≠ a ∧ d G a ≠ c G a := by
    constructor <;> intro h <;> have e := congrArg G.head h <;> grind
  have last : L.head (d L (old a)) = G.head (G.step (d G a)) := by
    change L.head (L.step (c L (old a))) = _
    rw [z]
    change (inserted p).head ((inserted p).step _) = _
    rw [keep _ neq.1 neq.2]
    exact (old_arc p _).2
  have rem : [L.head (old a),L.head (L.step (old a)),L.head (c L (old a)),L.head (d L (old a))].Nodup := by
    rw [x,y,w,last]
    simp [not_or];grind
  have miss : ¬L.H (L.head (old a)) (L.head (c L (old a))) := by
    rw [x,w,show L = inserted p from rfl,inserted_adj]
    grind
  let j := diagonal rem miss
  have t := full (inserted_simple (inserted_simple simple p) j)
    (inserted_spherical (inserted_spherical sphere p) j) size order
  refine ⟨inserted j,t,two_preserve p j,?_⟩
  intro u v
  rw [inserted_adj j,x,w,show L = inserted p from rfl,inserted_adj p]
  exact or_assoc

end DFlat.Plane.Rotation.Fan
