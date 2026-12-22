module

public import ComponentIndex

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute

variable {n : ℕ} (R : Fin n → Fin n) (r : Rows n)

def shift (b : Fin n) (i : ℕ) := start R r b.val + i
def position (v : Fin n) := base R (R v).val + index R v
def address (v : Fin n) (j : ℕ) :=
  shift R r (R v) (size R (R v) + 3 + (localOffset R r v+j))

def Matches (L A : List ℕ) (i : ℕ) := A[i]? = L[i]?
def Preserves (L A B : List ℕ) := ∀ i, Matches L A i → Matches L B i

def Headers (v : Fin n) (A : List ℕ) :=
  Matches (packed R r) A (shift R r (R v) 0) ∧
  Matches (packed R r) A (shift R r (R v) 1) ∧
  Matches (packed R r) A (shift R r (R v) (index R v + 2)) ∧
  Matches (packed R r) A (shift R r (R v) (size R (R v)+2))

def Placed (v : Fin n) (A : List ℕ) :=
  Headers R r v A ∧ ∀ j < (r v).length, Matches (packed R r) A (address R r v j)

structure Written (v : Fin n) (t : State) : Prop where
  inverseWord : Matches (inverse R) (t.arrs 310) (position R v)
  csr : Placed R r v (t.arrs 311)

theorem packed_cell (b : Fin n) (active : size R b ≠ 0)
    (i : ℕ) (h : i < size R b + 3 + degreeSum R r n b) :
    (packed R r)[shift R r b i]? = (encode (rows R r b))[i]? := by
  have t := read_block (block R r) b i (by rw [block_length R r active];exact h)
  exact t.trans (by rw [block,ite_eq_right active])

theorem header_cells (v : Fin n) :
    (packed R r)[shift R r (R v) 0]? = some (size R (R v)) ∧
    (packed R r)[shift R r (R v) 1]? = some (degreeSum R r n (R v) / 2) ∧
    (packed R r)[shift R r (R v) (index R v+2)]? = some (localOffset R r v) ∧
    (packed R r)[shift R r (R v) (size R (R v)+2)]? = some (degreeSum R r n (R v)) := by
  have e := packed_cell R r (R v) (block_active R v)
  have lt := local_lt R v
  refine ⟨e _ (by omega),?_,?_,?_⟩
  · rw [e _ (by omega),← rows_length]
    rfl
  · rw [e _ (by omega),offset_read _ _ lt.le,rows_offset]
  · rw [e _ (by omega),offset_read _ _ (Nat.le_refl _),offset_last,rows_length]

theorem entry_cell (v : Fin n) {j : ℕ} (hj : j < (r v).length) :
    (packed R r)[address R r v j]? = some (rename R (r v)[j]) := by
  have small := offset_le R r v
  rw [address,packed_cell _ _ _ (block_active R v) _ (by omega)]
  have eq := congrArg (fun l => l[localOffset R r v+j]?) (entries_read (rows R r (R v)))
  simp only [List.getElem?_drop] at eq
  exact eq.trans (rows_incidence _ _ _ _ hj)

variable {R r}

theorem Preserves.trans {L A B C} (p : Preserves L A B) (q : Preserves L B C) : Preserves L A C :=
  fun i h => q i (p i h)

theorem Preserves.headers {v A B} (p : Preserves (packed R r) A B) (m : Headers R r v A) :
    Headers R r v B := ⟨p _ m.1,p _ m.2.1,p _ m.2.2.1,p _ m.2.2.2⟩

theorem Preserves.placed {v A B} (p : Preserves (packed R r) A B) (m : Placed R r v A) :
    Placed R r v B := ⟨p.headers m.1,fun _ h => p _ (m.2 _ h)⟩

variable {L A : List ℕ} {i x : ℕ}

theorem put {i x} (len : A.length = L.length) (m : L[i]? = some x) :
    i < A.length ∧ Preserves L A (A.set i x) ∧ Matches L (A.set i x) i := by
  have lt : i < A.length := len ▸ (List.getElem?_eq_some_iff.mp m).choose
  have same : Matches L (A.set i x) i := (List.getElem?_set_self lt).trans m.symm
  refine ⟨lt,?_,same⟩
  intro j h
  by_cases eq : i = j
  · exact eq ▸ same
  · exact (List.getElem?_set_ne eq).trans h

theorem fit_index {L : List ℕ} (hx : L[i]? = some x) : i < L.length :=
  (List.getElem?_eq_some_iff.mp hx).choose

theorem packed_rows {a : State} (all : ∀ v, Written R r v a) (b : Fin n)
    (active : size R b ≠ 0) (i : ℕ) (hi : i < (block R r b).length) :
    (a.arrs 311)[shift R r b i]? = (encode (rows R r b))[i]? := by
  rw [block_length R r active] at hi
  rw [← packed_cell R r b active i hi]
  obtain ⟨z,hz⟩ := (show ∃ v, R v = b from
    ⟨vertex R b ⟨0,Nat.pos_of_ne_zero active⟩,vertex_mem _ _ _⟩)
  have head := (all z).csr.1
  unfold Headers at head
  rw [hz] at head
  obtain _|_|j := i
  · exact head.1
  · exact head.2.1
  rcases lt_trichotomy j (size R b) with lo|eq|gt
  · let u : Fin (size R b) := ⟨j,lo⟩
    have t := (all (vertex R b u)).csr.1.2.2.1
    rw [vertex_mem R b u,index_vertex R b u] at t
    exact t
  · subst j;exact head.2.2.2
  · let y := j - size R b - 1
    have bound : y < degreeSum R r n b := by unfold y;omega
    have find (y : ℕ) (l : List (Fin n)) (pos : y < (l.map r).flatten.length) :
        ∃ pre v post, l = pre ++ v::post ∧ (pre.map r).flatten.length ≤ y ∧
          y < (pre.map r).flatten.length + (r v).length := by
      clear bound hi gt
      induction l generalizing y with
      | nil => simp at pos
      | cons x l ih =>
        rw [List.map_cons,List.flatten_cons,List.length_append] at pos
        by_cases p : y < (r x).length
        · exact ⟨[],x,l,rfl,by simp,by simpa using p⟩
        obtain ⟨pre,v,post,e,h,q⟩ := ih (y - (r x).length) (by omega)
        exact ⟨x::pre,v,post,by rw [e];rfl,by rw [List.map_cons,List.flatten_cons,List.length_append];omega,
          by rw [List.map_cons,List.flatten_cons,List.length_append];omega⟩
    obtain ⟨pre,v,post,rel,lower,upper⟩ := find y (group R b) bound
    have member : v ∈ group R b := by rw [rel];exact List.mem_append_right _ (.head _)
    have rb := (mem_group _ _ _).mp member
    obtain ⟨after,preEqn⟩ := split R v
    rw [rb] at preEqn
    have nd := nd_group R b
    have preEq : pre = before R v.val b := by
      have idx (l t : List (Fin n)) (e : group R b = l ++ v::t) :
          (group R b).take ((group R b).idxOf v) = l := by
        rw [e] at nd ⊢
        have miss : v ∉ l := fun h => (List.nodup_append.mp nd).2.2 v h v (.head _) rfl
        rw [List.idxOf_append_of_notMem miss,List.idxOf_cons_self,Nat.add_zero,List.take_left]
      exact (idx _ _ rel).symm.trans (idx _ _ preEqn)
    have off : localOffset R r v = (pre.map r).flatten.length := by
      rw [preEq,localOffset,rb];rfl
    have t := (all v).csr.2 (y-localOffset R r v) (by omega)
    have whereAt : address R r v (y-localOffset R r v) = shift R r b (j+2) := by
      rw [address,rb]
      congr 1
      unfold y at *
      omega
    rw [whereAt] at t
    exact t

end DFlat.Ram.Parts
