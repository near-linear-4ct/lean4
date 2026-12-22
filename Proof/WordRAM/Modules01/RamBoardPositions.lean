import RamFaceSeek
import RamPieceNumber
import RamChildGroups
import DFlat.Plane.CellInstall

/-! Identify the local board face and the drop position from the
incident ring's original vertex names. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Restrict Plane.Tile Physical

variable {n e f m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {root : Fin (n+1)} {D : Domains n ds} {c : Part n ds}
    {cuts : ∀ i : Label ds, Cut G root i.val} {v : Fin (m+1) → Fin (n+1)}
    {keep : Fin e → Prop} {r : G.Restriction H v keep}

private theorem polygon_distance {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind)
    (delta : ℕ) (hd : delta < rim kind) (start : ℕ) (hstart : start < rim kind) :
    SeekCost H.step (fun d => H.tail d = H.tail (b.dart ((start+delta)%rim kind)))
      (b.dart start) (b.dart ((start+delta)%rim kind)) (delta+1) := by
  have pos : 0 < rim kind := Nat.zero_lt_of_lt hstart
  induction delta generalizing start with
  | zero =>
      simp only [Nat.add_zero,Nat.mod_eq_of_lt hstart]
      exact .found rfl
  | succ delta ih =>
      have neq : start ≠ (start+(delta+1))%rim kind := by
        by_cases h : start+(delta+1) < rim kind
        · rw [Nat.mod_eq_of_lt h]; omega
        · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h),Nat.mod_eq_of_lt (by omega)]
          omega
      have miss : ¬ H.tail (b.dart start) = H.tail (b.dart ((start+(delta+1))%rim kind)) :=
        fun h => neq (b.simple start _ hstart (Nat.mod_lt _ pos) h)
      refine .pass miss ?_
      rw [b.next start hstart]
      have hit := ih (Nat.lt_of_succ_lt hd) (successor kind start) (Nat.mod_lt _ pos)
      rwa [successor,Nat.mod_add_mod,show start+1+delta = start+(delta+1) by omega] at hit

theorem polygon_find {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind)
    {a z : ℕ} (ha : a < rim kind) (hz : z < rim kind) :
    ∃ steps ≤ rim kind,
      SeekCost H.step (fun d => H.tail d = H.tail (b.dart z)) (b.dart a) (b.dart z) steps ∧
      (a = 0 → steps = z+1) := by
  let delta := if a ≤ z then z-a else rim kind-a+z
  have small : delta < rim kind := by dsimp [delta]; split <;> omega
  have final : (a+delta)%rim kind = z := by
    dsimp [delta]
    split
    · rw [show a+(z-a) = z by omega,Nat.mod_eq_of_lt hz]
    · rw [show a+(rim kind-a+z) = rim kind+z by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hz]
  refine ⟨delta+1,small,?_,?_⟩
  · simpa only [final] using polygon_distance b delta small a ha
  · intro eq
    simp [delta,eq]

theorem polygon_drop {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind)
    {z : ℕ} (hz : z < rim kind) (drop : H.tail (b.dart z) ≠ H.tail (b.dart 0))
    (nonadj : ¬ H.H (H.tail (b.dart 0)) (H.tail (b.dart z))) : 3 ≤ z+1 ∧ z+1 < rim kind := by
  have h0 : z ≠ 0 := fun h => drop (by rw [h])
  have h1 : z ≠ 1 := by
    intro eq
    have more : 1 < rim kind := by omega
    apply nonadj
    refine ⟨b.dart 0,rfl,?_⟩
    rw [← H.follows,b.next _ (by omega),successor,show 0+1 = 1 from rfl,Nat.mod_eq_of_lt more,eq]
  have endZ : z+1 ≠ rim kind := by
    intro eq
    apply nonadj
    have adjacent : H.H (H.tail (b.dart z)) (H.tail (b.dart 0)) := by
      refine ⟨b.dart z,rfl,?_⟩
      rw [← H.follows,b.next _ hz,successor,eq,Nat.mod_self]
    obtain ⟨d,left,right⟩ := adjacent
    exact ⟨rev d,right,by simpa only [rev_rev] using left⟩
  omega

structure CellRows {placement : Placement G c} (t : CellLayout placement r cuts)
    (q : Requests placement) (ids : List (Fin ds.length)) where
  ordering : t.board.Ordering
  length : ordering.rings.length = ids.length
  onFace : ∀ j : Fin ids.length,
    let i := ringAt ds (ids.get j)
    BoundaryFace r i.val (pieceSide c (cuts i)) (ordering.rings.get (Fin.cast length.symm j))
  drop : Fin (l+1) → Nat
  dropAt : ∀ j : Fin ids.length,
    let i := ringAt ds (ids.get j)
    let face := ordering.rings.get (Fin.cast length.symm j)
    match q.drop i with
    | none => drop face = 0
    | some y => drop face ≠ 0 ∧ v (H.tail ((t.board.poly face).dart (drop face-1))) = y
  dropValid : ∀ j, drop j = 0 ∨ (hub (t.board.kind j) = false ∧ 3 ≤ drop j ∧ drop j < rim (t.board.kind j))
  elsewhere : ∀ j ∉ ordering.rings, drop j = 0

theorem cell_rows {placement : Placement G c} (t : CellLayout placement r cuts)
    (q : Requests placement) (faces : CellFaces D c cuts r)
    (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    (ids : List (Fin ds.length)) (unique : ids.Nodup) (ringInj : Function.Injective (ringAt ds))
    (exhaustive : ∀ i : Label ds, IncidentRing c i ↔ ∃ j ∈ ids, ringAt ds j = i) :
    Nonempty (CellRows t q ids) := by
  classical
  let findFace (i : Fin ids.length) := (faces.exposed (ringAt ds (ids.get i))
    ((exhaustive _).mpr ⟨ids.get i,ids.get_mem i,rfl⟩)).choose
  let rings := List.ofFn findFace
  have length : rings.length = ids.length := by simp [rings]
  have atRing (j : Fin ids.length) :
      BoundaryFace r (ringAt ds (ids.get j)).val (pieceSide c (cuts (ringAt ds (ids.get j))))
        (rings.get (Fin.cast length.symm j)) := by
    have incident : IncidentRing c (ringAt ds (ids.get j)) :=
      (exhaustive _).mpr ⟨ids.get j,ids.get_mem j,rfl⟩
    have eq : rings.get (Fin.cast length.symm j) = findFace j := by
      simp only [rings,List.get_eq_getElem,List.getElem_ofFn,Fin.val_cast]
    rw [eq]
    exact (faces.exposed _ incident).choose_spec
  have inj : Function.Injective (fun j : Fin ids.length => rings.get (Fin.cast length.symm j)) := by
    intro i j eq
    by_contra h
    exact faces.distinct _ _ (fun a => h (unique.get_inj_iff.mp (ringInj a))) _ _
      (atRing i) (atRing j) eq
  have nodup : rings.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j eq
    have same := inj (a₁:=Fin.cast length i) (a₂:=Fin.cast length j) (by simpa using eq)
    exact Fin.ext (congrArg (fun z : Fin ids.length => z.val) same)
  have cover (j) (nontri : t.board.kind j ≠ 0) : j ∈ rings := by
    obtain ⟨a,ha,hj,_,_⟩ := (t.aligned j).resolve_left (fun old => nontri old.2)
    obtain ⟨i,mem,eq⟩ := (exhaustive a).mp ha
    obtain ⟨f,hf,hit⟩ := List.mem_iff_getElem.mp mem
    let p : Fin ids.length := ⟨f,hf⟩
    have index : ringAt ds (ids.get p) = a := (congrArg (ringAt ds) hit).trans eq
    have jAt : BoundaryFace r (ringAt ds (ids.get p)).val
        (pieceSide c (cuts (ringAt ds (ids.get p)))) j := index.symm ▸ hj
    rw [jAt.unique (atRing p)]
    exact List.get_mem _ _
  let order : t.board.Ordering := ⟨rings,nodup,cover⟩
  have witness (i : Fin ids.length) :
      ∃ d, (match q.drop (ringAt ds (ids.get i)) with
        | none => d = 0
        | some y => d ≠ 0 ∧ v (H.tail ((t.board.poly (rings.get (Fin.cast length.symm i))).dart (d-1))) = y) ∧
        (d = 0 ∨ (hub (t.board.kind (rings.get (Fin.cast length.symm i))) = false ∧
          3 ≤ d ∧ d < rim (t.board.kind (rings.get (Fin.cast length.symm i))))) := by
    let label := ringAt ds (ids.get i)
    let face := rings.get (Fin.cast length.symm i)
    have found := t.atRing faces (atRing i)
    cases h : q.drop label with
    | none => exact ⟨0,rfl,.inl rfl⟩
    | some y =>
      have valid := (q.valid label y h).2
      obtain ⟨z,hz,eq⟩ := (t.vertices (atRing i) y).mp valid.2.1
      have drop : H.tail ((t.board.poly face).dart z) ≠ H.tail ((t.board.poly face).dart 0) :=
        fun equal => valid.2.2.1 (eq.symm.trans ((congrArg v equal).trans found.2))
      have nonadj : ¬ H.H (H.tail ((t.board.poly face).dart 0)) (H.tail ((t.board.poly face).dart z)) := by
        intro edge
        have e := (adj _ _).mp edge
        exact valid.2.2.2 (by rwa [found.2,eq] at e)
      have loc := polygon_drop (t.board.poly face) hz drop nonadj
      have hhub : hub (t.board.kind face) = false := (congrArg hub found.1).trans valid.1
      refine ⟨z+1,?_,.inr ⟨hhub,loc⟩⟩
      simpa only [label,h,Nat.add_sub_cancel] using And.intro (show z+1 ≠ 0 by omega) eq
  let drop (j : Fin (l+1)) : ℕ :=
    if h : ∃ i : Fin ids.length, rings.get (Fin.cast length.symm i) = j then
      (witness h.choose).choose else 0
  have atDrop (i : Fin ids.length) : drop (rings.get (Fin.cast length.symm i)) = (witness i).choose := by
    have hit : ∃ j : Fin ids.length, rings.get (Fin.cast length.symm j) =
        rings.get (Fin.cast length.symm i) := ⟨i,rfl⟩
    change (if h : ∃ j, rings.get (Fin.cast length.symm j) = rings.get (Fin.cast length.symm i) then
      (witness h.choose).choose else 0) = (witness i).choose
    rw [dite_eq_left hit]
    exact congrArg (fun j : Fin ids.length => (witness j).choose) (inj hit.choose_spec)
  refine ⟨⟨order,length,atRing,drop,?_,?_,?_⟩⟩
  · intro i
    change (match q.drop (ringAt ds (ids.get i)) with
      | none => drop (rings.get (Fin.cast length.symm i)) = 0
      | some y => drop (rings.get (Fin.cast length.symm i)) ≠ 0 ∧
        v (H.tail ((t.board.poly (rings.get (Fin.cast length.symm i))).dart
          (drop (rings.get (Fin.cast length.symm i))-1))) = y)
    rw [atDrop]
    exact (witness i).choose_spec.1
  · intro j
    by_cases hit : ∃ i : Fin ids.length, rings.get (Fin.cast length.symm i) = j
    · obtain ⟨i,rfl⟩ := hit
      rw [atDrop]
      exact (witness i).choose_spec.2
    · exact .inl (dite_eq_right hit)
  · intro j miss
    exact dite_eq_right (fun ⟨i,eq⟩ => miss (eq ▸ List.get_mem rings (Fin.cast length.symm i)))

end DFlat.Ram.Peel
