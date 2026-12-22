import DFlat.Plane.Face

namespace DFlat.Plane
open Outside

/-- Split off the first selected occurrence without assuming distinct
values for elements of the ambient list. -/
private theorem locate {α : Type} {x : α} {xs ys : List α} (h : (x::xs).Sublist ys) :
    ∃ pre post, ys = pre ++ x :: post ∧ xs.Sublist post := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    rcases List.sublist_cons_iff.mp h with old|⟨l,e,h'⟩
    · obtain ⟨p,q,rfl,hq⟩ := ih old
      exact ⟨a::p,q,rfl,hq⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],ys,rfl,h'⟩

namespace Rotation
variable {n e f : Nat} {G : Rotation n e f} {xs : List (Dart e)}

/-- Mark the segment immediately after a through c. Close it with a
path in A. Its edge parity is a face cut by Euler's equality. Adding
the segment marker back to the face labels makes a label on darts
that cannot change anywhere along B. -/
theorem face_separates (sphere : G.Spherical) (face : G.Face xs)
    {A B : Fin (n+1) → Prop} (ca : Connected G.H A) (cb : Connected G.H B)
    (dis : ∀ v, A v → B v → False)
    {a b c d : Dart e} (sub : [a,b,c,d].Sublist xs)
    (ha : A (G.head a)) (hb : B (G.head b)) (hc : A (G.head c)) (hd : B (G.head d)) :
    False := by
  obtain ⟨root,cycle⟩ := face.closed_path
  have eq := (cycle.same b (sub.subset (by simp))).trans
    (cycle.same d (sub.subset (by simp))).symm
  obtain ⟨p,q,rfl,hs⟩ := locate sub
  obtain ⟨u,w,rfl,hw⟩ := locate hs
  obtain ⟨v,t,rfl,ht⟩ := locate hw
  have dt := List.singleton_sublist.mp ht
  let seg := u ++ b :: v ++ [c]
  have he : u ++ b :: (v ++ c :: t) = seg ++ t := by simp [seg]
  have path : G.Along a seg c := by
    apply Along.extract (a := root) (b := root) (pre := p) (post := t) (mid := u ++ b :: v)
    simpa only [List.append_assoc, List.cons_append] using cycle
  have nodup := face.1
  rw [he,List.nodup_append,List.nodup_cons,List.nodup_append] at nodup
  have no_d : d ∉ seg := fun h => nodup.2.1.2.2.2 d h d dt rfl
  have yes_b : b ∈ seg := by simp [seg]
  obtain ⟨z,hz,hA⟩ := G.edge_set (ca _ _ ha hc)
  have even (i) : G.boundary (fun j => z j ^^ across (mark seg) j) i = false := by
    rw [G.boundary_add,hz,path.ends nodup.2.1.2.1,Bool.xor_self]
  obtain ⟨labels,cut⟩ := G.even_is_cut sphere _ even
  let paint := fun x => labels (G.face x) ^^ mark seg x
  have edge (x) (h : B (G.tail x)) : paint x = paint (rev x) := by
    have q := congrFun cut x.1
    unfold Rotation.cut at q
    rw [across_rev _ x,across_rev _ x,hA x (fun k => dis _ k h),Bool.false_xor] at q
    have fact : ∀ i j k l : Bool, (i ^^ j) = (k ^^ l) → (i ^^ k) = (j ^^ l) := by decide
    exact fact _ _ _ _ q
  have around (x) (h : B (G.tail x)) : paint x = paint (G.step (rev x)) := by
    have h' : B (G.head (rev x)) := by simpa [head]
    have na : rev x ≠ a := fun e => dis _ ha (e ▸ h')
    have nc : rev x ≠ c := fun e => dis _ hc (e ▸ h')
    rw [edge x h]
    unfold paint
    rw [G.stays,← path.stable _ na nc]
  have same := G.propagate edge around (cb _ _ hb hd) (rev b) (rev d) rfl rfl
  rw [edge _ hb,edge _ hd,rev_rev,rev_rev] at same
  simp [paint,eq,mark,no_d,yes_b] at same

/-- Any single face of a connected spherical rotation system has
nonalternating order for disjoint connected vertex sets. -/
theorem diskOrder (sphere : G.Spherical) (face : G.Face xs) :
    DiskOrder G.H (xs.map G.arc) := by
  intro A B ca cb dis a b c d h ha hb hc hd
  obtain ⟨l,hs,eq⟩ := List.sublist_map_iff.mp h
  obtain _|⟨u,_|⟨v,_|⟨w,_|⟨z,_|⟨_,_⟩⟩⟩⟩⟩ := l <;> simp only [List.map_cons,List.map_nil,
    List.cons.injEq, List.cons_ne_nil,reduceCtorEq,and_false] at eq
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
  exact face_separates sphere face ca cb dis hs ha hb hc hd

end Rotation
end DFlat.Plane
