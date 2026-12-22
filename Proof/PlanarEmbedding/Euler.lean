module

public import EulerCount
import all GraphMinor.LRPlanarity.ContourWord
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Euler's formula for the actual face permutation of a valid
nonalternating contour of a connected simple graph with an edge. -/

@[expose] public section
namespace DFlat.Ram.PortEuler
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.ContourWord GraphMinor.LRPlanarity.SearchTree

variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {order : ContourOrder n} {r : Fin n}

theorem single_root (dfs : T.IsDFS G) (conn : G.Connected) : ∃ r, roots T = [r] := by
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨r,root,path⟩ := exists_root_ancestor dfs v
  have climb {u w : Fin n} (e : G.Adj u w) (m : T.Ancestor r w) : T.Ancestor r u := by
    rcases dfs.2.2 u w e with a|a
    · rcases ancestor_total m a with h|h
      · exact h
      · rw [eq_of_ancestor_root h root]
        exact ancestor_refl _
    · exact ancestor_trans m a
  have all (u : Fin n) : T.Ancestor r u := by
    obtain ⟨p⟩ := conn.preconnected u v
    induction p with
    | nil => exact path
    | cons e _ ih => exact climb e (ih path)
  have unique (u) (m : u ∈ roots T) : r = u := eq_of_ancestor_root (all u) (mem_roots.mp m)
  have existsRoot : r ∈ roots T := mem_roots.mpr root
  have nd : (roots T).Nodup := by unfold roots; exact Finset.sort_nodup _ _
  refine ⟨r,?_⟩
  cases eq : roots T with
  | nil => rw [eq] at existsRoot; contradiction
  | cons u us =>
    rw [eq] at nd unique
    have eq := unique u (.head _)
    subst u
    have empty : us = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun w m => (List.nodup_cons.mp nd).1 ((unique w (.tail _ m)).symm ▸ m)
    rw [empty]

def classify (dfs : T.IsDFS G) : Fin n ⊕ Back T G → Option G.edgeSet
  | .inl u =>
    match h : T.parent u with
    | none => none
    | some v => some ⟨s(u,v),G.mem_edgeSet.mpr (dfs.2.1 v u h).1.symm⟩
  | .inr b => some ⟨s(b.val.1,b.val.2),G.mem_edgeSet.mpr b.property.1⟩

private theorem encode_inj (dfs : T.IsDFS G) (one : roots T = [r]) :
    Function.Injective (classify dfs) := by
  have root (u) (e : T.parent u = none) : u = r := by
    have m := mem_roots.mpr e
    rwa [one,List.mem_singleton] at m
  have diff (u : Fin n) (b : Back T G) :
      classify dfs (.inl u) ≠ classify dfs (.inr b) := by
    simp only [classify]
    split
    · simp
    · rename_i v pv
      intro e
      have eq := Sym2.eq_iff.mp (congrArg Subtype.val (Option.some.inj e))
      rcases eq with ⟨e,g⟩|⟨e,g⟩
      · exact b.property.2.2.2 (by rw [← e,← g];exact pv)
      · have h := (dfs.2.1 _ _ pv).2
        rw [e,g] at h
        have := b.property.2.2.1
        omega
  rintro (x|x) (y|y)
  · simp only [classify]
    split <;> split
    · rename_i a b
      exact fun _ => congrArg _ ((root x a).trans (root y b).symm)
    · simp
    · simp
    · rename_i u a v b
      intro e
      rcases Sym2.eq_iff.mp (congrArg Subtype.val (Option.some.inj e)) with ⟨p,_⟩|⟨p,q⟩
      · exact congrArg _ p
      · subst y
        subst v
        have := (dfs.2.1 _ _ a).2
        have := (dfs.2.1 _ _ b).2
        omega
  · exact fun e => False.elim (diff x y e)
  · exact fun e => False.elim (diff y x e.symm)
  · intro e
    simp only [classify] at e
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (Option.some.inj e)) with ⟨p,q⟩|⟨p,q⟩
    · exact congrArg _ (Subtype.ext (Prod.ext p q))
    · have h := x.property.2.2.1
      rw [p,q] at h
      have := y.property.2.2.1
      omega

private theorem encode_all (dfs : T.IsDFS G) (one : roots T = [r]) :
    Function.Surjective (classify dfs) := by
  have up {u v : Fin n} (e : G.Adj u v) (m : T.Ancestor v u) :
      ∃ i, classify dfs i = some ⟨s(u,v),G.mem_edgeSet.mpr e⟩ := by
    by_cases p : T.parent u = some v
    · exact ⟨.inl u,by rw [classify];split <;> grind⟩
    · exact ⟨.inr ⟨(u,v),e,m,depth_lt_of_ancestor dfs m e.ne.symm,p⟩,rfl⟩
  rintro (_|⟨z,e⟩)
  · have t : T.parent r = none := mem_roots.mp (by simp [one])
    exact ⟨.inl r,by rw [classify];split <;> grind⟩
  induction z using Sym2.inductionOn with
  | mk x y =>
    have a := G.mem_edgeSet.mp e
    rcases dfs.2.2 x y a with p|p
    · obtain ⟨i,h⟩ := up a.symm p
      exact ⟨i,h.trans (congrArg some (Subtype.ext Sym2.eq_swap))⟩
    · exact up a p

theorem edge_count (dfs : T.IsDFS G) (one : roots T = [r]) :
    n + Nat.card (Back T G) = Nat.card G.edgeSet + 1 := by
  classical
  let e := Equiv.ofBijective _ ⟨encode_inj dfs one,encode_all dfs one⟩
  have count := Nat.card_congr e
  rw [Nat.card_sum,Nat.card_fin,Nat.card_eq_fintype_card (α := Option G.edgeSet),
    Fintype.card_option,← Nat.card_eq_fintype_card] at count
  exact count

theorem euler (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (conn : G.Connected) (nontrivial : Nonempty (Dart G))
    (na : Nonalternating (contourWord T order)) :
    n + Nat.card (Faces dfs ok) = Nat.card G.edgeSet + 2 := by
  obtain ⟨r,one⟩ := single_root dfs conn
  rw [face_count dfs ok one nontrivial na,← Nat.add_assoc,edge_count dfs one]

end DFlat.Ram.PortEuler
