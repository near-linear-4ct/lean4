import RamPeelTree

/-! The physical endpoints and a designated root determine the edge
orientation, even when the witnesses use different depths. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute

theorem TreeAt.unique {N m : ℕ} {T U : Tree N m} {s : State}
    (p : TreeAt T s) (q : TreeAt U s) (root : T.root = U.root) :
    T.child = U.child ∧ T.parent = U.parent := by
  have orientations (i : Fin m) :
      (T.child i = U.child i ∧ T.parent i = U.parent i) ∨
        (T.child i = U.parent i ∧ T.parent i = U.child i) := by
    have left : p.left i = q.left i :=
      Fin.ext (Option.some.inj ((p.edgeData i).1.symm.trans (q.edgeData i).1))
    have right : p.right i = q.right i :=
      Fin.ext (Option.some.inj ((p.edgeData i).2.symm.trans (q.edgeData i).2))
    rcases p.orientation i with ⟨pa,pb⟩ | ⟨pa,pb⟩ <;>
      rcases q.orientation i with ⟨qa,qb⟩ | ⟨qa,qb⟩
    · exact .inl ⟨pb.symm.trans (right.trans qb),pa.symm.trans (left.trans qa)⟩
    · exact .inr ⟨pb.symm.trans (right.trans qb),pa.symm.trans (left.trans qa)⟩
    · exact .inr ⟨pa.symm.trans (left.trans qa),pb.symm.trans (right.trans qb)⟩
    · exact .inl ⟨pa.symm.trans (left.trans qa),pb.symm.trans (right.trans qb)⟩
  have descend (k : ℕ) : ∀ i : Fin m, T.depth (T.child i) = k →
      ¬ (T.child i = U.parent i ∧ T.parent i = U.child i) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro i depth ⟨reverseChild,reverseParent⟩
      have nonroot : T.parent i ≠ T.root := fun eq =>
        U.root_not_child i ((reverseParent.symm.trans eq).trans root)
      obtain ⟨j, upstream⟩ := (T.parent_live i).resolve_left nonroot
      rcases orientations j with ⟨child, _⟩ | reverse
      · have same : j = i :=
          U.child_injective ((child.symm.trans upstream).trans reverseParent)
        subst j
        exact T.parent_ne_child i upstream.symm
      · have below : T.depth (T.child j) < k := by rw [upstream, ← depth]; exact T.decreases i
        exact ih _ below j rfl reverse
  have same (i : Fin m) : T.child i = U.child i ∧ T.parent i = U.parent i :=
    (orientations i).resolve_right (descend _ i rfl)
  exact ⟨funext (fun i => (same i).1),funext (fun i => (same i).2)⟩

end DFlat.Ram.Peel
