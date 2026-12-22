import DFlat.Plane.RestrictMap

/-! Each ambient dart can be read at most once when following all the
first-return turns of a restricted rotation. -/
namespace DFlat.Plane
namespace Restrict

variable {α : Type} {p : α → α} {keep : α → Prop} {x y : α}

/-- A first-return search with its number of reads. The dart where the
search stops is included in the count. -/
inductive SeekCost (p : α → α) (keep : α → Prop) : α → α → Nat → Prop
  | found {a} : keep a → SeekCost p keep a a 1
  | pass {a b n} : ¬keep a → SeekCost p keep (p a) b n → SeekCost p keep a b (n+1)

theorem Seek.exists_cost (h : Seek p keep x y) : ∃ n, SeekCost p keep x y n := by
  induction h with
  | found kept => exact ⟨1,.found kept⟩
  | pass skipped _ ih =>
    obtain ⟨n,cost⟩ := ih
    exact ⟨n+1,.pass skipped cost⟩

/-- A read at index zero follows a kept dart. A later read follows a
discarded dart in the same search. -/
private inductive ReadAt (p : α → α) (keep : α → Prop) (a : α) : Nat → α → Prop
  | first : keep a → ReadAt p keep a 0 (p a)
  | later {i x} : ReadAt p keep a i x → ¬keep x → ReadAt p keep a (i+1) (p x)

/-- The kept predecessor and read index are both determined by the dart. -/
private theorem ReadAt.unique {a b : α} {i j : Nat} (injective : ∀ {u v}, p u = p v → u = v)
    (left : ReadAt p keep a i x) (right : ReadAt p keep b j y) (eq : x = y) :
    a = b ∧ i = j := by
  induction left generalizing b j y with
  | first kept =>
    cases right with
    | first => exact ⟨injective eq,rfl⟩
    | later _ skipped => exact (skipped (injective eq ▸ kept)).elim
  | later _ skipped ih =>
    cases right with
    | first kept => exact (skipped ((injective eq).symm ▸ kept)).elim
    | later prev _ =>
      obtain ⟨rfl,rfl⟩ := ih prev (injective eq)
      exact ⟨rfl,rfl⟩

private theorem SeekCost.trace {a : α} {j n : Nat}
    (cost : SeekCost p keep x y n) (start : ReadAt p keep a j x) :
    ∃ xs : List α, xs.length = n ∧
      ∀ i (hi : i < xs.length), ReadAt p keep a (j+i) xs[i] := by
  induction cost generalizing j with
  | @found x _ =>
    refine ⟨[x],rfl,?_⟩
    intro i hi
    have eq : i = 0 := by simpa using hi
    subst i
    simpa only [Nat.add_zero,List.getElem_cons_zero] using start
  | @pass x y n skipped _ ih =>
    obtain ⟨xs,len,reads⟩ := ih (.later start skipped)
    refine ⟨x::xs,by rw [List.length_cons,len],?_⟩
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero,List.getElem_cons_zero] using start
    | succ i =>
      have hj : i < xs.length := Nat.lt_of_succ_lt_succ hi
      rw [List.getElem_cons_succ,show j + (i+1) = (j+1) + i by omega]
      exact reads i hj

end Restrict

namespace Rotation.Restriction
open Restrict
variable {n m e f k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}

/-- The restricted step searches read at most the number of ambient darts
in total, counting each final surviving dart. -/
theorem skip_cost (r : G.Restriction H v keep) :
    ∃ steps : Dart k → Nat,
      (∀ a, SeekCost G.around (fun d => keep d.1)
        (G.step (r.lift a)) (r.lift (H.step a)) (steps a)) ∧
      ((dirs (List.finRange k)).map steps).sum ≤ 2*e := by
  have costs (a : Dart k) := (r.step a).exists_cost
  let steps := fun a => (costs a).choose
  have cost (a : Dart k) := (costs a).choose_spec
  refine ⟨steps,cost,?_⟩
  let prev := fun a => r.lift (rev a)
  have start (a : Dart k) :
      ReadAt G.around (fun d => keep d.1) (prev a) 0 (G.step (r.lift a)) := by
    have eq : G.around (prev a) = G.step (r.lift a) := by simp [prev,around]
    exact eq ▸ ReadAt.first (r.lift_mem (rev a))
  have traces (a : Dart k) := (cost a).trace (start a)
  let trace := fun a => (traces a).choose
  have len (a : Dart k) : (trace a).length = steps a := (traces a).choose_spec.1
  have read (a : Dart k) (i) (hi : i < (trace a).length) :
      ReadAt G.around (fun d => keep d.1) (prev a) i (trace a)[i] := by
    simpa only [Nat.zero_add,trace] using (traces a).choose_spec.2 i hi
  have ar_inj {u w : Dart e} (eq : G.around u = G.around w) : u = w := by
    have rev_eq : rev u = rev w := G.injective _ _ eq
    simpa only [rev_rev] using congrArg rev rev_eq
  have distinct (a : Dart k) : (trace a).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    exact ((read a i hi).unique ar_inj (read a j hj) eq).2
  have disjoint (a b : Dart k) (ne : a ≠ b) :
      ∀ x ∈ trace a, ∀ y ∈ trace b, x ≠ y := by
    rintro x hx y hy rfl
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j,hj,eq'⟩ := List.mem_iff_getElem.mp hy
    have same := ((read a i hi).unique ar_inj (read b j hj) (eq.trans eq'.symm)).1
    have rev_eq : rev a = rev b := r.lift_inj same
    exact ne (by simpa only [rev_rev] using congrArg rev rev_eq)
  let all := dirs (List.finRange k)
  have nodup : (all.flatMap trace).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => distinct a,?_⟩
    exact (dirs_nodup (List.nodup_finRange k)).imp (fun ne => disjoint _ _ ne)
  have le := nodup.length_le_of_subset (l₂:=dirs (List.finRange e)) (fun x _ => dirs_mem x)
  have darts (xs : List (Fin e)) : (dirs xs).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [dirs,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  rw [List.length_flatMap,List.map_congr_left (fun a _ => len a),darts,List.length_finRange] at le
  exact le

end Rotation.Restriction
end DFlat.Plane
