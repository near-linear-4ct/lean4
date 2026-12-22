module

public import GraphMinor.Compute.Graph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Actual input words are n, m, offsets 0 through n, then 2m
neighbor indices. The rows are arbitrary permutations, with no repetition.
Only one array is on the machine. The row function is a proof witness. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor.Compute
variable {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → List ℕ

def entries (r : Rows n) := (List.ofFn r).flatten

def offset (r : Rows n) (i : ℕ) := ((List.ofFn r).take i).flatten.length

def offsets (r : Rows n) := List.ofFn (fun i : Fin (n+1) => offset r i.val)

def encode (r : Rows n) : List ℕ :=
  n :: ((entries r).length / 2) :: (offsets r ++ entries r)

def CSR (G : SimpleGraph (Fin n)) (x : List ℕ) : Prop :=
  ∃ r, IsAdjListFamily G r ∧ encode r = x

/-- Slice the single input buffer at the offsets stored in it. -/
def decodeRow (x : List ℕ) (i : ℕ) : List ℕ :=
  let n := x[0]?.getD 0
  let lo := x[i+2]?.getD 0
  let hi := x[i+3]?.getD 0
  ((x.drop (n+3)).drop lo).take (hi-lo)

theorem offset_zero (r : Rows n) : offset r 0 = 0 := by simp [offset]
theorem offset_last (r : Rows n) : offset r n = (entries r).length := by
  simp [offset,entries,List.take_of_length_le]

theorem offset_step (r : Rows n) (i : Fin n) :
    offset r (i.val+1) = offset r i.val + (r i).length := by
  have hi : i.val < (List.ofFn r).length := by simp
  unfold offset
  rw [List.take_succ_eq_append_getElem hi,List.flatten_append,List.length_append]
  simp

theorem offset_mono (r : Rows n) : Monotone (offset r) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < n
  · rw [offset_step r ⟨i,h⟩]; exact Nat.le_add_right _ _
  · simp [offset,List.take_of_length_le (show (List.ofFn r).length ≤ i by simp; omega),
      List.take_of_length_le (show (List.ofFn r).length ≤ i+1 by simp; omega)]

theorem offset_read (r : Rows n) (i : ℕ) (hi : i ≤ n) :
    (encode r)[i+2]? = some (offset r i) := by
  have h : i < (offsets r).length := by simp [offsets]; omega
  change (offsets r ++ entries r)[i]? = _
  rw [List.getElem?_append_left h,List.getElem?_eq_getElem h]
  exact congrArg some (List.getElem_ofFn (f := fun j : Fin (n+1) => offset r j.val) h)

theorem entries_read (r : Rows n) : (encode r).drop (n+3) = entries r := by
  change (offsets r ++ entries r).drop (n+1) = _
  have h : (offsets r).length = n+1 := List.length_ofFn
  exact h ▸ (List.drop_left (l₁ := offsets r) (l₂ := entries r))

theorem row_read (r : Rows n) (i : Fin n) : decodeRow (encode r) i = r i := by
  unfold decodeRow
  have head : (encode r)[0]? = some n := rfl
  rw [head,offset_read r i i.isLt.le,show i.val+3 = i.val+1+2 from rfl,
      offset_read r (i.val+1) i.isLt,offset_step]
  simp only [Option.getD_some,entries_read,Nat.add_sub_cancel_left]
  let l := List.ofFn r
  have hi : i.val < l.length := by simp [l]
  have eq : entries r = (l.take i).flatten ++ (r i ++ (l.drop (i.val+1)).flatten) := by
    have t := congrArg List.flatten (List.take_append_drop i.val l)
    rw [List.flatten_append,List.drop_eq_getElem_cons hi,List.flatten_cons] at t
    simpa [entries,l] using t.symm
  rw [eq]
  change (((l.take i).flatten ++ _).drop (l.take i).flatten.length).take _ = _
  rw [List.drop_left,List.take_left]

theorem CSR.rows {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) :
    IsAdjListFamily G (fun i => decodeRow x i.val) := by
  obtain ⟨r,p,rfl⟩ := h
  have eq : (fun i : Fin n => decodeRow (encode r) i.val) = r := funext (row_read r)
  rw [eq]
  exact p

theorem CSR.order {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) :
    x[0]? = some n := by obtain ⟨_,_,rfl⟩ := h; rfl

theorem CSR.unique_order {m : ℕ} {G : SimpleGraph (Fin n)} {F : SimpleGraph (Fin m)}
    {x : List ℕ} (h : CSR G x) (k : CSR F x) : n = m :=
  Option.some.inj (h.order.symm.trans k.order)

theorem CSR.unique {G F : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) (k : CSR F x) : G = F := by
  apply SimpleGraph.ext
  exact funext fun u => funext fun v => propext
    (((h.rows u).2.2.2 v).symm.trans ((k.rows u).2.2.2 v))

noncomputable def canonical (G : SimpleGraph (Fin n)) : Rows n := by
  classical
  exact fun i => (G.neighborFinset i).toList.map Fin.val

theorem canonical_valid (G : SimpleGraph (Fin n)) : IsAdjListFamily G (canonical G) := by
  classical
  intro u
  unfold canonical
  refine ⟨?_,List.Nodup.map Fin.val_injective (Finset.nodup_toList _),?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact v.isLt
  · rw [List.length_map,Finset.length_toList,G.card_neighborFinset_eq_degree]
    simpa using (SimpleGraph.degree_lt_card_verts (G := G) u).le
  · intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,eq⟩
      obtain rfl := Fin.val_injective eq
      exact (G.mem_neighborFinset u _).mp (Finset.mem_toList.mp hw)
    · exact fun e => ⟨v,Finset.mem_toList.mpr ((G.mem_neighborFinset u _).mpr e),rfl⟩

theorem CSR.exists_encoding (G : SimpleGraph (Fin n)) : ∃ x, CSR G x :=
  ⟨_,canonical G,canonical_valid G,rfl⟩

theorem entries_length {G : SimpleGraph (Fin n)} {r : Rows n} (h : IsAdjListFamily G r) :
    (entries r).length = 2 * Nat.card G.edgeSet := by
  classical
  have eq : List.length ∘ r = fun i => G.degree i := by
    funext i
    have k := canonical_valid G
    have perm : (r i).Perm (canonical G i) := by
      apply (List.perm_ext_iff_of_nodup (h i).2.1 (k i).2.1).mpr
      intro x
      by_cases hx : x < n
      · exact ((h i).2.2.2 ⟨x,hx⟩).trans ((k i).2.2.2 ⟨x,hx⟩).symm
      · exact iff_of_false (fun m => hx ((h i).1 x m)) (fun m => hx ((k i).1 x m))
    simpa [canonical] using perm.length_eq
  rw [entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,eq,
    G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card,Nat.card_eq_fintype_card]

theorem CSR.edge_header {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) :
    x[1]? = some (Nat.card G.edgeSet) := by
  obtain ⟨r,p,rfl⟩ := h
  change some ((entries r).length / 2) = _
  rw [entries_length p]
  congr 1
  omega

theorem CSR.length {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x) :
    x.length = n + 3 + 2 * Nat.card G.edgeSet := by
  obtain ⟨r,p,rfl⟩ := h
  simp only [encode,offsets,List.length_cons,List.length_append,List.length_ofFn,entries_length p]
  omega

theorem CSR.linear_of_sparse {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x)
    (sparse : Nat.card G.edgeSet ≤ 3 * n) : x.length ≤ 7 * (n+1) := by
  rw [h.length]; omega

theorem entries_bound {G : SimpleGraph (Fin n)} {r : Rows n} (h : IsAdjListFamily G r) :
    (entries r).length ≤ n*n := by
  rw [entries,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  calc
    _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum (fun i _ => (h i).2.2.1)
    _ = _ := by simp

theorem CSR.fits {G : SimpleGraph (Fin n)} {x : List ℕ} (h : CSR G x)
    {w : ℕ} (hw : wordSize 2 n ≤ w) :
    x.length < 2^w ∧ ∀ a ∈ x, a < 2^w := by
  have bound : (n+2)*(n+2) < 2^w := Nat.lt_of_lt_of_le
    (sq_lt_two_pow_wordSize (by decide : 2 ≤ 2)) (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2] at bound
  obtain ⟨r,p,rfl⟩ := h
  have size := entries_bound p
  refine ⟨?_,?_⟩
  · simp only [encode,List.length_cons,List.length_append,offsets,List.length_ofFn]
    omega
  · intro a m
    simp only [encode,List.mem_cons,List.mem_append] at m
    rcases m with rfl|rfl|m|m
    · omega
    · omega
    · unfold offsets at m
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      have := offset_mono r (show i.val ≤ n by omega)
      rw [offset_last] at this
      omega
    · obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp m
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      have := (p i).1 a ha
      omega

/-- Representation lemma for the three arrays expected by GraphMinor.
It describes the target state of a future timed decoder. -/
theorem split_arrays {G : SimpleGraph (Fin n)} {r : Rows n} (h : IsAdjListFamily G r)
    {s : State} {a b d : Arr}
    (start : s.arrs a = List.ofFn (fun i : Fin n => offset r i.val))
    (stop : s.arrs b = List.ofFn (fun i : Fin n => offset r (i.val+1)))
    (data : s.arrs d = entries r) : IsAdjList G a b d r s := by
  refine ⟨⟨by rw [start,List.length_ofFn],by rw [stop,List.length_ofFn],?_⟩,h⟩
  intro i
  have le := offset_mono r i.isLt
  rw [offset_last] at le
  have diff := offset_step r i
  refine ⟨offset r i.val,offset r (i.val+1),?_⟩
  unfold IsListAt
  rw [start,stop]
  rw [← data] at le
  change offset r (i.val+1) ≤ (s.arrs d).length at le
  refine ⟨by simp,by simp,le,by omega,?_,?_,by omega,?_⟩
  · rw [List.getElem_ofFn]
  · rw [List.getElem_ofFn]
  · intro k hk
    have row := row_read r i
    unfold decodeRow at row
    rw [show (encode r)[0]? = some n from rfl,offset_read r i i.isLt.le,
      show i.val+3 = i.val+1+2 from rfl, offset_read r (i.val+1) i.isLt,offset_step] at row
    simp only [Option.getD_some,entries_read,Nat.add_sub_cancel_left] at row
    rw [← data] at row
    have eq := congrArg (fun l => l[k]?) row
    simp only [List.getElem?_take,List.getElem?_drop,ite_eq_left hk,
      List.getElem?_eq_getElem (show offset r i.val+k < (s.arrs d).length by omega),
      List.getElem?_eq_getElem hk] at eq
    exact Option.some.inj eq

end DFlat.Ram
