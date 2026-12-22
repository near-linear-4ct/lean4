import RamDegrees
import RamNeighbor
import DFlat.Cycles.Find

/-! Starting at the representative in array 224, the incident darts of
a vertex are enumerated in the order stored in array 220. Array 223
gives the number of entries in this traversal. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation

variable {n m f : ℕ} {s : State} {R : Rotation n m f}

/-- Every vertex has a recorded outgoing dart. -/
def Representatives (s : State) (R : Rotation n m f) : Prop :=
  ∀ x, ∃ d, R.tail d = x ∧ (s.arrs 224)[x.val]? = some (idx d)

namespace RowTraversal

/-- Take successive darts in the vertex rotation, beginning with `d`. -/
def darts (R : Rotation n m f) (d : Plane.Dart m) : ℕ → List (Plane.Dart m)
  | 0 => []
  | k + 1 => d :: darts R (Neighbor.next R d) k

@[simp] theorem length (d : Plane.Dart m) (k : ℕ) : (darts R d k).length = k := by
  induction k generalizing d with
  | zero => rfl
  | succ _ ih => simp [darts, ih]

theorem get (d : Plane.Dart m) {k i : ℕ} (hi : i < k) :
    (darts R d k)[i]? = some ((Neighbor.next R)^[i] d) := by
  induction k generalizing d i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [darts, Function.iterate_succ_apply] using
        ih (Neighbor.next R d) (Nat.lt_of_succ_lt_succ hi)

theorem append_next (d : Plane.Dart m) (k : ℕ) :
    darts R d (k + 1) = darts R d k ++ [(Neighbor.next R)^[k] d] := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    change d :: darts R (Neighbor.next R d) (k + 1) =
      (d :: darts R (Neighbor.next R d) k) ++ [(Neighbor.next R)^[k+1] d]
    rw [ih, Function.iterate_succ_apply]
    rfl

private theorem nodup_snoc {l : List (Plane.Dart m)} {a : Plane.Dart m}
    (nd : l.Nodup) (fresh : a ∉ l.toFinset) : (l ++ [a]).Nodup := by
  refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
  intro b hb c hc eq
  simp only [List.mem_singleton] at hc
  exact fresh (List.mem_toFinset.mpr ((eq.trans hc) ▸ hb))

private theorem toFinset_snoc (l : List (Plane.Dart m)) (a : Plane.Dart m) :
    (l ++ [a]).toFinset = insert a l.toFinset := by
  ext b
  simp

private theorem proper_prefix (d : Plane.Dart m) (k : ℕ)
    (hk : k < Sparse.degree R (R.tail d)) :
    Neighbor.Prefix R d ((Neighbor.next R)^[k] d) (darts R d k).toFinset ∧
      (darts R d k).Nodup := by
  induction k with
  | zero => exact ⟨Neighbor.Prefix.start R d, List.nodup_nil⟩
  | succ k ih =>
    obtain ⟨before, nd⟩ := ih (by omega)
    have card : (darts R d k).toFinset.card = k := by
      rw [List.toFinset_card_of_nodup nd, length]
    have continues : Neighbor.next R ((Neighbor.next R)^[k] d) ≠ d := by
      intro stop
      have full := congrArg Finset.card (before.complete stop)
      rw [Finset.card_insert_of_notMem before.fresh, card] at full
      change k + 1 = Sparse.degree R (R.tail d) at full
      omega
    rw [append_next, toFinset_snoc, Function.iterate_succ_apply']
    exact ⟨before.progress continues, nodup_snoc nd before.fresh⟩

theorem full (d : Plane.Dart m) :
    let k := Sparse.degree R (R.tail d)
    (darts R d k).Nodup ∧
      (∀ a, a ∈ darts R d k ↔ R.tail a = R.tail d) ∧
      (Neighbor.next R)^[k] d = d := by
  dsimp only
  have pos := (Neighbor.Prefix.start R d).size
  rw [Finset.card_empty, Nat.zero_add] at pos
  let k := Sparse.degree R (R.tail d) - 1
  have count : k + 1 = Sparse.degree R (R.tail d) := by dsimp [k]; omega
  obtain ⟨before, nd⟩ := proper_prefix (R := R) d k (by omega)
  have card : (darts R d k).toFinset.card = k := by
    rw [List.toFinset_card_of_nodup nd, length]
  have stop : Neighbor.next R ((Neighbor.next R)^[k] d) = d := by
    by_contra ne
    have more := (before.progress ne).size
    rw [Finset.card_insert_of_notMem before.fresh, card] at more
    omega
  rw [← count, append_next, Function.iterate_succ_apply', stop]
  refine ⟨nodup_snoc nd before.fresh, ?_, rfl⟩
  intro a
  have vertices := before.complete stop
  rw [← List.mem_toFinset, toFinset_snoc, vertices]
  simp

end RowTraversal

private theorem graph_degree (tri : R.Triangulated) (x : Fin (n+1))
    (row : List (Plane.Dart m)) (nd : row.Nodup)
    (mem : ∀ d, d ∈ row ↔ R.tail d = x) : row.length = tri.graph.degree x := by
  have heads : (row.map R.head).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    exact ne (tri.unique a b (((mem a).mp ha).trans ((mem b).mp hb).symm) eq)
  have same (y : Fin (n+1)) : y ∈ row.map R.head ↔ y ∈ tri.graph.nb x := by
    simp only [List.mem_map, tri.adjacency, H, Plane.adj, mem, head]
  rw [DFlat.Charge.Graph.degree, ← List.length_map (f := R.head) (as := row)]
  exact Nat.le_antisymm
    (heads.length_le_of_subset (fun _ h => (same _).mp h))
    ((tri.graph.simple x).length_le_of_subset (fun _ h => (same _).mpr h))

private noncomputable def representative (rep : Representatives s R) (x : Fin (n+1)) :
    Plane.Dart m :=
  Classical.choose (rep x)

private theorem representative_tail (rep : Representatives s R) (x : Fin (n+1)) :
    R.tail (representative rep x) = x :=
  (Classical.choose_spec (rep x)).1

/-- The incident rows in the physical vertex-rotation order. -/
noncomputable def ramRows (rep : Representatives s R) : R.Rows where
  incident x := RowTraversal.darts R (representative rep x) (Sparse.degree R x)
  mem x d := by
    have spec := (RowTraversal.full (R := R) (representative rep x)).2.1 d
    rwa [representative_tail] at spec
  size tri x := by
    have spec := (RowTraversal.full (R := R) (representative rep x))
    rw [representative_tail] at spec
    exact graph_degree tri x _ spec.1 spec.2.1

theorem ramRows_nodup (rep : Representatives s R) (x : Fin (n+1)) :
    ((ramRows rep).incident x).Nodup := by
  have spec := (RowTraversal.full (R := R) (representative rep x)).1
  rwa [representative_tail] at spec

theorem ramRows_length (rep : Representatives s R) (deg : Degrees s R) (x : Fin (n+1)) :
    (s.arrs 223)[x.val]? = some ((ramRows rep).incident x).length := by
  simpa [ramRows] using deg x

theorem ramRows_start (rep : Representatives s R) (x : Fin (n+1)) :
    (s.arrs 224)[x.val]? = (((ramRows rep).incident x)[0]?).map idx := by
  have pos := (Neighbor.Prefix.start R (representative rep x)).size
  rw [representative_tail, Finset.card_empty] at pos
  change (s.arrs 224)[x.val]? =
    ((RowTraversal.darts R (representative rep x) (Sparse.degree R x))[0]?).map idx
  rw [RowTraversal.get _ (by omega : 0 < Sparse.degree R x)]
  exact (Classical.choose_spec (rep x)).2

/-- Successive entries of a row are linked by array 220. -/
theorem ramRows_next (rep : Representatives s R) (arr : Arrays s R)
    (x : Fin (n+1)) {i : ℕ} (hi : i + 1 < ((ramRows rep).incident x).length) :
    let row := (ramRows rep).incident x
    (s.arrs 220)[idx (getElem row i (by change i < ((ramRows rep).incident x).length; omega))]? =
      (row[i+1]?).map idx := by
  dsimp only
  have bound : i + 1 < Sparse.degree R x := by simpa [ramRows] using hi
  have lt : i < Sparse.degree R x := by omega
  have current := RowTraversal.get (R := R) (representative rep x) lt
  have successor := RowTraversal.get (R := R) (representative rep x) bound
  change ((ramRows rep).incident x)[i]? = _ at current
  change ((ramRows rep).incident x)[i+1]? = _ at successor
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at current
  rw [current, successor, Function.iterate_succ_apply']
  exact (arr _).1

theorem ramRows_next_get (rep : Representatives s R) (arr : Arrays s R)
    (x : Fin (n+1)) {i : ℕ} (hi : i + 1 < ((ramRows rep).incident x).length) :
    let row := (ramRows rep).incident x
    (s.arrs 220)[idx (getElem row i (by change i < ((ramRows rep).incident x).length; omega))]? =
      some (idx (getElem row (i+1) hi)) := by
  simpa only [List.getElem?_eq_getElem hi, Option.map_some] using ramRows_next rep arr x hi

/-- The last entry is linked to the stored representative by array 220. -/
theorem ramRows_wrap (rep : Representatives s R) (arr : Arrays s R)
    (x : Fin (n+1)) {i : ℕ} (hi : i + 1 = ((ramRows rep).incident x).length) :
    let row := (ramRows rep).incident x
    (s.arrs 220)[idx (getElem row i (by change i < ((ramRows rep).incident x).length; omega))]? =
      (s.arrs 224)[x.val]? := by
  dsimp only
  have bound : i + 1 = Sparse.degree R x := by simpa [ramRows] using hi
  have lt : i < Sparse.degree R x := by omega
  have current := RowTraversal.get (R := R) (representative rep x) lt
  change ((ramRows rep).incident x)[i]? = _ at current
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at current
  have closed := (RowTraversal.full (R := R) (representative rep x)).2.2
  rw [representative_tail, ← bound, Function.iterate_succ_apply'] at closed
  rw [current, (arr _).1]
  change some (idx (Neighbor.next R ((Neighbor.next R)^[i] (representative rep x)))) = _
  rw [closed]
  exact (Classical.choose_spec (rep x)).2.symm

/-- Array 36 or 37 gives the head of an incident dart, according to its direction. -/
theorem ramRows_head (rep : Representatives s R) (ends : Endpoints s R)
    (x : Fin (n+1)) {i : ℕ} (hi : i < ((ramRows rep).incident x).length) :
    let d := ((ramRows rep).incident x)[i]
    (s.arrs (if d.2 then 36 else 37))[d.1.val]? = some (R.head d).val := by
  dsimp only
  let d := ((ramRows rep).incident x)[i]
  have read := ends.2 (rev d)
  change (s.arrs (if !d.2 then 37 else 36))[d.1.val]? = some (R.head d).val at read
  change (s.arrs (if d.2 then 36 else 37))[d.1.val]? = _
  cases bit : d.2 <;> simpa [bit] using read

end DFlat.Ram.Physical
