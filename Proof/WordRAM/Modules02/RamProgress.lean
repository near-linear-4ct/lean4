import RamRound

/-! A fixed-width list of placement records, including the exact
boundary order and any auxiliary fields needed after filtering. -/
namespace DFlat.Ram.Batch
open Simultaneous GraphMinor.Compute Physical Physical.KempeGraph Outside Plane
variable {α : Type} {K N M w : ℕ}

structure Format (α : Type) (N K : ℕ) where
  kind : α → Fin K
  ring : α → List (Fin N)
  row : α → Fin 40 → ℕ

structure Stored (F : Format α N K) (xs : List α) (s : State) : Prop where
  count : s.regs 455 = xs.length
  cap : 40*xs.length ≤ (s.arrs 403).length
  data : ∀ i : Fin xs.length, ∀ j : Fin 40,
    (s.arrs 403)[40*i.val+j.val]? = some (F.row (xs.get i) j)

structure Conforms (F : Format α N K) (k : Fin K → ℕ) (w : ℕ) (x : α) : Prop where
  kind : F.row x 0 = (F.kind x).val
  len : F.row x 1 = (F.ring x).length
  size : (F.ring x).length = k (F.kind x)
  vertices : ∀ j : Fin (F.ring x).length, ∀ y : Fin 40, y.val = 2+j.val →
    F.row x y = ((F.ring x).get j).val
  fits : ∀ y, F.row x y < 2^w

variable {F : Format α N K} {xs : List α} {k : Fin K → ℕ} {s u : State}

theorem Stored.rows (h : Stored F xs s) (small : ∀ i, k i ≤ 18)
    (shape : ∀ x ∈ xs, Conforms F k w x) :
    Rows s (F.kind ∘ xs.get) (F.ring ∘ xs.get) := by
  have sh (i : Fin xs.length) := shape _ (xs.get_mem i)
  constructor
  · intro i;exact (h.data i 0).trans (congrArg some (sh i).kind)
  · intro i;exact (h.data i 1).trans (congrArg some (sh i).len)
  · intro i j
    change Fin (F.ring (xs.get i)).length at j
    have lim : (F.ring (xs.get i)).length ≤ 18 := (sh i).size.trans_le (small _)
    let y : Fin 40 := ⟨2+j.val,by omega⟩
    rw [Nat.add_assoc]
    exact (h.data i y).trans (congrArg some ((sh i).vertices j y rfl))

theorem Stored.keep (h : Stored F xs s) (count : u.regs 455 = xs.length)
    (data : u.arrs 403 = s.arrs 403) : Stored F xs u :=
  ⟨count,by rw [data];exact h.cap,by rw [data];exact h.data⟩

/-- A compact sublist has the same physical layout, with each retained
record unchanged. -/
theorem subrows (rowIds : List (Fin xs.length))
    (cap : 40*rowIds.length ≤ (s.arrs 403).length)
    (count : s.regs 455 = rowIds.length)
    (data : ∀ i : Fin rowIds.length, ∀ j : Fin 40,
      (s.arrs 403)[40*i.val+j.val]? = some (F.row (xs.get (rowIds.get i)) j)) :
    Stored F (rowIds.map xs.get) s := by
  refine ⟨by rwa [List.length_map],by rwa [List.length_map],?_⟩
  intro i j
  let ix : Fin rowIds.length := ⟨i.val,by simpa using i.isLt⟩
  simpa [ix] using data ix j

theorem projected {l : List (Fin xs.length)} (sub : l.Sublist (List.finRange xs.length)) :
    (l.map xs.get).Sublist xs := by
  simpa using sub.map xs.get

theorem selected_sublist (q : Fin M → Request) (N : ℕ) :
    (Vote.accepted q N).Sublist (List.finRange M) :=
  List.filter_sublist.trans List.filter_sublist

theorem same_indices (q : Fin M → Request) (N : ℕ) :
    (List.finRange M).filter (fun i => decide (i ∈ Vote.accepted q N)) = Vote.accepted q N := by
  have sub := selected_sublist q N
  have hs := sub.filter (fun i => decide (i ∈ Vote.accepted q N))
  rw [List.filter_eq_self.mpr (by intro x m;exact decide_eq_true m)] at hs
  apply (hs.eq_of_length_le _).symm
  apply (List.filter_sublist.nodup (List.nodup_finRange _)).length_le_of_subset
  exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

end DFlat.Ram.Batch
