module

public import Visits

/-! Target lists indexed by child and side. The active stack stores
at each strict ancestor the route to the current vertex. A descent
updates one slot and returning to the parent needs no stack write. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.LRPlanarity SearchTree Undo

variable {n : ℕ} [NeZero n] {T : Forest n} {G : SimpleGraph (Fin n)}
  {sign : Arc n → Color} {s : Search} {m : State} {u v : Fin n}

noncomputable def routeTo (T : Forest n) (b : Arc n) : Fin n := by
  classical
  exact if h : ∃ w, T.parent w = some b.2 ∧ T.Ancestor w b.1 then Classical.choose h else 0

theorem route_spec (T : Forest n) {b : Arc n} (h : T.BackEdge G b) :
    T.parent (routeTo T b) = some b.2 ∧ T.Ancestor (routeTo T b) b.1 := by
  have ok := exists_child_of_ancestor h.2.1 (ne_of_backEdge h)
  rw [routeTo,dite_eq_left ok]
  exact Classical.choose_spec ok

def Spine (T : Forest n) (v : Fin n) (a : List ℕ) :=
  ∀ x y, T.parent y = some x → T.Ancestor y v → a[x.val]? = some y.val

omit [NeZero n] in
theorem down (dfs : T.IsDFS G) (p : T.parent u = some v)
    {a : List ℕ} (size : a.length = n) (st : Spine T v a) :
    Spine T u (a.set v.val u.val) := by
  intro x y parent anc
  by_cases eq : x=v
  · subst x
    have same := child_unique dfs parent p anc (ancestor_refl _)
    rw [same,List.getElem?_set_self (by rw [size]; exact v.isLt)]
  have ne : y ≠ u := fun e => eq (Option.some.inj (parent.symm.trans (e.symm ▸ p)))
  rw [List.getElem?_set_ne (fun h => eq (Fin.ext h.symm))]
  exact st x y parent (ancestor_of_ancestor_child p anc ne)

omit [NeZero n] in
theorem up (p : T.parent u = some v) {a : List ℕ} (st : Spine T u a) :
    Spine T v a := fun x y edge anc => st x y edge (ancestor_trans anc (ancestor_of_parent p))

def tag (v : Fin n) (c : Color) := 2*v.val+bit c

omit [NeZero n] in
theorem tag_bound (v : Fin n) (c : Color) : tag v c < 2*n := by
  have := bit_le c
  unfold tag
  omega

omit [NeZero n] in
theorem tag_eq {v w : Fin n} {c d : Color} : tag v c = tag w d ↔ v = w ∧ c = d := by
  cases c <;> cases d <;> simp [tag,bit] <;> omega

noncomputable def keyAt (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color) (i : ℕ) :=
  let e := arcOfIdx n s i
  tag (routeTo (s.forest n) e) (sign e)

noncomputable def group (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color)
    (history : List ℕ) (k : ℕ) := (history.filter fun i => decide (keyAt n s sign i = k)).reverse

structure Table (M : ℕ) (s : Search) (sign : Arc n → Color) (history : List ℕ)
    (heads links : List ℕ) : Prop where
  hSize : heads.length = 2*n
  lSize : links.length = M
  bound : ∀ i ∈ history, i < M
  head : ∀ k < 2*n, heads[k]? = some (ptr (group n s sign history k))
  chain : ∀ k < 2*n, Chain (group n s sign history k) links

theorem Table.empty (M : ℕ) (s : Search) (sign : Arc n → Color) :
    Table M s sign [] (List.replicate (2*n) 0) (List.replicate M 0) :=
  ⟨List.length_replicate,List.length_replicate,by simp,
    fun k hk => by simp [hk,group,ptr],fun _ _ => by simp [group]⟩

theorem Table.push {M i : ℕ} {history heads links : List ℕ}
    (h : Table M s sign history heads links) (hi : i < M) (fresh : i ∉ history) :
    let k := keyAt n s sign i
    Table M s sign (history ++ [i]) (heads.set k (i+1))
      (links.set i (ptr (group n s sign history k))) := by
  let tag := keyAt n s sign i
  have step (j) : group n s sign (history ++ [i]) j =
      if tag = j then i::group n s sign history j else group n s sign history j := by
    by_cases eq : tag = j <;> simp [group,List.filter_append,← show tag = keyAt n s sign i from rfl,eq]
  have miss (j) : i ∉ group n s sign history j :=
    fun m => fresh (List.mem_filter.mp (List.mem_reverse.mp m)).1
  refine ⟨by rw [List.length_set,h.hSize],by rw [List.length_set,h.lSize],?_,?_,?_⟩
  · intro j m
    rcases List.mem_append.mp m with x|y
    · exact h.bound _ x
    · exact List.mem_singleton.mp y ▸ hi
  · intro j hj
    rw [step]
    split
    · rename_i eq
      subst j
      rw [List.getElem?_set_self (by rw [h.hSize];exact hj)]
      rfl
    · rename_i ne
      rw [List.getElem?_set_ne ne]
      exact h.head _ hj
  · intro j hj
    rw [step]
    split
    · rename_i eq
      subst j
      exact (h.chain _ hj).cons (by rw [h.lSize];exact hi) (miss _)
    · apply (h.chain _ hj).copy
      intro a m
      exact List.getElem?_set_ne (show i ≠ a from fun e => miss j (e.symm ▸ m))

theorem Table.fits {M : ℕ} {history heads links : List ℕ}
    (h : Table M s sign history heads links) (k : ℕ) :
    ptr (group n s sign history k) ≤ M := by
  apply ptr_bound
  exact fun i m => h.bound _ (List.mem_filter.mp (List.mem_reverse.mp m)).1

end DFlat.Ram.Flex
