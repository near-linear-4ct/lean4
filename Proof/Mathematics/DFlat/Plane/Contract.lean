import DFlat.Plane.BulkLabels

/-! Contract an edge of a triangulated sphere, allowing parallel edges.
The two incident faces become digons. All other faces remain triangles.
There is no simplicity assumption on the output. -/
namespace DFlat.Plane.Rotation.Contract
open Cut Outside

variable {n e f : Nat} {G : Rotation n e f}
theorem sides {i j : Dart e} (eq : i.1 = j.1) : i = j ∨ i = rev j := by
  obtain ⟨x,b⟩ := i
  obtain ⟨y,c⟩ := j
  change x = y at eq
  subst y
  cases b <;> cases c <;> simp [rev]

/-- All original edges except the one contracted survive. The only
collision of old labels is the pair deliberately identified. -/
theorem shrink (t : G.Triangulated) (a : Dart e) :
    ∃ m, ∃ R : Rotation (n-1) m f, ∃ q : Fin (n+1) → Fin (n-1+1),
      R.Spherical ∧ m+1=e ∧ q (G.tail a) = q (G.head a) ∧
      (∀ i j, q i = q j → i = j ∨ (i = G.tail a ∧ j = G.head a) ∨
        (i = G.head a ∧ j = G.tail a)) ∧
      (∀ u v, G.H u v → q u ≠ q v → R.H (q u) (q v)) := by
  let kill := fun i : Fin e => i == a.1
  have m : Bulk.Matching G kill := by
    refine ⟨t,?_⟩
    intro x y left right same
    have eq : x.1 = y.1 := (beq_iff_eq.mp left).trans (beq_iff_eq.mp right).symm
    rcases sides eq with hit|hit
    · exact hit
    · exact False.elim (t.noLoop y (same.symm.trans (congrArg G.tail hit)))
  have single : Bulk.removed kill = [a.1] := by
    have mem : (Bulk.removed kill).Perm [a.1] :=
      (List.perm_ext_iff_of_nodup (show (Bulk.removed kill).Nodup from List.filter_sublist.nodup (List.nodup_finRange _))
        (show [a.1].Nodup by simp)).mpr (by simp [Bulk.removed,kill])
    exact List.perm_singleton.mp mem
  have ⟨vl,el,_,_⟩ := m.counts
  rw [single,List.length_singleton] at vl el
  obtain ⟨H,v,w,sphere,_,_,_,identify,adj⟩ := m.full
  let q := fun x => v.key (Bulk.rep G kill x)
  have fiber {x y} (eq : q x = q y) :
      x = y ∨ (x = G.tail a ∧ y = G.head a) ∨ (x = G.head a ∧ y = G.tail a) := by
    have rep := congrArg v.read eq
    unfold q at rep
    rw [v.read_key _ (m.represented x),v.read_key _ (m.represented y)] at rep
    rcases m.fibers rep with h|⟨d,hit,rfl,rfl⟩
    · exact .inl h
    rcases sides (show d.1 = a.1 from beq_iff_eq.mp hit) with rfl|h
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · rw [h];exact .inr (.inr ⟨rfl,by rw [head,rev_rev]⟩)
  have eq : n-1 = (Bulk.vertices G kill).length-1 := by omega
  rw [eq]
  exact ⟨_,H,q,sphere,el,identify a (by simp [kill]),fun _ _ h => fiber h,
    fun x y edge ne => (adj _ _).mpr ⟨x,y,edge,ne,rfl,rfl⟩⟩

#print axioms shrink
end DFlat.Plane.Rotation.Contract
