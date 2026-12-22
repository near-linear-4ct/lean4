import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! Leaf peeling on a rooted tree whose edges have distinct child labels.
Other labels may be isolated. Degrees and sums are computed from the
remaining unoriented edges, but every non-root leaf is a child. -/

namespace DFlat.Ram.Peel

structure Tree (N m : ℕ) where
  root : Fin N
  parent : Fin m → Fin N
  child : Fin m → Fin N
  depth : Fin N → ℕ
  child_injective : Function.Injective child
  root_not_child : ∀ i, child i ≠ root
  parent_live : ∀ i, parent i = root ∨ ∃ j, child j = parent i
  decreases : ∀ i, depth (parent i) < depth (child i)

variable {N m : ℕ} (T : Tree N m) {R : Finset (Fin m)}

theorem Tree.parent_ne_child (i : Fin m) : T.parent i ≠ T.child i := by
  intro eq
  exact (Nat.lt_irrefl _) (eq ▸ T.decreases i)

theorem Tree.other_parent (i : Fin m) {a b : Fin N}
    (endpoints : (a = T.parent i ∧ b = T.child i) ∨ (a = T.child i ∧ b = T.parent i)) :
    (if a = T.child i then b else a) = T.parent i := by
  rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [T.parent_ne_child]

def incident (T : Tree N m) (R : Finset (Fin m)) (v : Fin N) : Finset (Fin m) :=
  R.filter (fun i => T.parent i = v ∨ T.child i = v)

def degree (T : Tree N m) (R : Finset (Fin m)) (v : Fin N) : ℕ :=
  (incident T R v).card

def weight (T : Tree N m) (R : Finset (Fin m)) (v : Fin N) : ℕ :=
  ∑ i ∈ incident T R v, (i.val+1)

def Leaf (T : Tree N m) (R : Finset (Fin m)) (v : Fin N) : Prop :=
  v ≠ T.root ∧ degree T R v = 1

instance (T : Tree N m) (R : Finset (Fin m)) (v : Fin N) :
    Decidable (Leaf T R v) := by unfold Leaf; infer_instance

/-- An edge can remain only while its parent's incoming edge remains,
unless that parent is the root. -/
def Closed (T : Tree N m) (R : Finset (Fin m)) : Prop :=
  ∀ i ∈ R, ∀ j, T.child j = T.parent i → j ∈ R

theorem incident_erase (R : Finset (Fin m)) (i : Fin m) (v : Fin N) :
    incident T (R.erase i) v = (incident T R v).erase i := by
  ext j
  simp [incident, and_assoc]

theorem degree_weight_erase {i : Fin m} (hi : i ∈ R) (v : Fin N) :
    let hit := T.parent i = v ∨ T.child i = v
    degree T (R.erase i) v = degree T R v - (if hit then 1 else 0) ∧
      weight T (R.erase i) v = weight T R v - (if hit then i.val+1 else 0) := by
  dsimp only
  unfold degree weight
  rw [incident_erase T]
  by_cases hit : T.parent i = v ∨ T.child i = v
  · have mem : i ∈ incident T R v := Finset.mem_filter.mpr ⟨hi,hit⟩
    have sum := Finset.sum_erase_add (incident T R v) (fun j => j.val+1) mem
    exact ⟨by rw [ite_eq_left hit,Finset.card_erase_of_mem mem],
      by rw [ite_eq_left hit]; omega⟩
  · have mem : i ∉ incident T R v := fun h => hit (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem mem,ite_eq_right hit,ite_eq_right hit]
    simp

theorem degree_weight_bound (v : Fin N) :
    degree T R v ≤ m ∧ weight T R v ≤ m*m := by
  have d : degree T R v ≤ m := by
    have := Finset.card_le_univ (incident T R v)
    simpa [degree] using this
  refine ⟨d, ?_⟩
  unfold weight
  calc
    _ ≤ ∑ _i ∈ incident T R v, m := Finset.sum_le_sum (fun i _ => i.isLt)
    _ = degree T R v * m := by simp [degree]
    _ ≤ m*m := Nat.mul_le_mul_right m d

private theorem incoming {v : Fin N} (closed : Closed T R) (nonroot : v ≠ T.root)
    {i : Fin m} (mem : i ∈ incident T R v) :
    ∃ j ∈ R, T.child j = v := by
  obtain ⟨hi, edge⟩ := Finset.mem_filter.mp mem
  rcases edge with parent | child
  · obtain root | ⟨j, hj⟩ := T.parent_live i
    · exact False.elim (nonroot (parent.symm.trans root))
    · exact ⟨j,closed i hi j hj,hj.trans parent⟩
  · exact ⟨i,hi,child⟩

theorem leaf_edge (closed : Closed T R) {v : Fin N} (leaf : Leaf T R v) :
    ∃ i ∈ R, T.child i = v ∧ incident T R v = {i} ∧ weight T R v = i.val+1 := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp leaf.2
  obtain ⟨i, hi, child⟩ := incoming T closed leaf.1
    (show w ∈ incident T R v by rw [hw]; exact Finset.mem_singleton_self _)
  have member : i ∈ incident T R v := Finset.mem_filter.mpr ⟨hi, .inr child⟩
  rw [hw, Finset.mem_singleton] at member
  subst w
  exact ⟨i,hi,child,hw,by simp [weight,hw]⟩

theorem leaf_recovers_edge (closed : Closed T R) {v : Fin N} (leaf : Leaf T R v) :
    ∃ i ∈ R, T.child i = v ∧ weight T R v - 1 = i.val := by
  obtain ⟨i,hi,eq,_,w⟩ := leaf_edge T closed leaf
  exact ⟨i,hi,eq,by rw [w]; simp⟩

theorem exists_leaf (nonempty : R.Nonempty) : ∃ v, Leaf T R v := by
  obtain ⟨i,hi,maximal⟩ := R.exists_max_image (T.depth ∘ T.child) nonempty
  have only : incident T R (T.child i) = {i} := by
    ext j
    simp only [incident,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hj,parent | child⟩
      · have increasing := T.decreases j
        rw [parent] at increasing
        exact False.elim (Nat.not_lt_of_ge (maximal j hj) increasing)
      · exact T.child_injective child
    · rintro rfl
      exact ⟨hi,.inr rfl⟩
  exact ⟨T.child i,T.root_not_child i, by simp [degree,only]⟩

theorem leaf_parent_not_leaf (closed : Closed T R) {i : Fin m} (live : i ∈ R) :
    ¬ Leaf T R (T.parent i) := by
  intro leaf
  obtain ⟨j,_,child,only,_⟩ := leaf_edge T closed leaf
  have mem : i ∈ incident T R (T.parent i) := Finset.mem_filter.mpr ⟨live,.inl rfl⟩
  rw [only,Finset.mem_singleton] at mem
  subst j
  exact T.parent_ne_child i child.symm

theorem leaf_child_single (closed : Closed T R) {i : Fin m} (leaf : Leaf T R (T.child i)) :
    incident T R (T.child i) = {i} := by
  obtain ⟨j,_,eq,only,_⟩ := leaf_edge T closed leaf
  rw [T.child_injective eq] at only
  exact only

theorem closed_erase (closed : Closed T R) {i : Fin m}
    (leaf : Leaf T R (T.child i)) : Closed T (R.erase i) := by
  intro a ha j eq
  obtain ⟨notI, old⟩ := Finset.mem_erase.mp ha
  refine Finset.mem_erase.mpr ⟨?_,closed a old j eq⟩
  intro same
  subst i
  have h : a ∈ incident T R (T.child j) := Finset.mem_filter.mpr ⟨old,.inl eq.symm⟩
  rw [leaf_child_single T closed leaf, Finset.mem_singleton] at h
  exact notI h

structure Status (N m : ℕ) where
  remaining : Finset (Fin m)
  pending : List (Fin N)
  output : List (Fin m)

structure Valid (T : Tree N m) (p : Status N m) : Prop where
  closed : Closed T p.remaining
  pending_nodup : p.pending.Nodup
  pending_spec : ∀ v, v ∈ p.pending ↔ Leaf T p.remaining v
  output_nodup : p.output.Nodup
  output_spec : ∀ i, i ∈ p.output ↔ i ∉ p.remaining
  order : p.output.Pairwise (fun a b => T.child a ≠ T.parent b)

def initialQueue (T : Tree N m) : List (Fin N) :=
  (List.finRange N).filter (fun v => decide (Leaf T Finset.univ v))

def initial (T : Tree N m) : Status N m := ⟨Finset.univ, initialQueue T, []⟩

theorem initial_valid : Valid T (initial T) := by
  refine ⟨fun _ _ _ _ => Finset.mem_univ _, (List.nodup_finRange _).filter _, ?_,
    List.nodup_nil, ?_, List.Pairwise.nil⟩
  · intro v
    simp [initial,initialQueue]
  · intro i
    simp [initial]

/-- Remove the identified edge, and enqueue its parent only if it just
became a non-root leaf. -/
def pop (T : Tree N m) (p : Status N m) (i : Fin m) (rest : List (Fin N)) : Status N m :=
  let remaining := p.remaining.erase i
  ⟨remaining,
    if Leaf T remaining (T.parent i) then rest ++ [T.parent i] else rest,
    p.output ++ [i]⟩

private theorem nodup_snoc {α : Type} {l : List α} {x : α} (nd : l.Nodup) (fresh : x ∉ l) :
    (l ++ [x]).Nodup := by
  refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
  intro a ha b hb eq
  have bx : b = x := List.mem_singleton.mp hb
  exact fresh ((eq.trans bx) ▸ ha)

theorem Valid.queue_nonempty {p : Status N m} (h : Valid T p) (nonempty : p.remaining.Nonempty) :
    p.pending ≠ [] := by
  obtain ⟨v, leaf⟩ := exists_leaf T nonempty
  exact fun eq => List.not_mem_nil (eq ▸ (h.pending_spec v).mpr leaf)

theorem Valid.pending_empty_iff {p : Status N m} (h : Valid T p) :
    p.pending = [] ↔ p.remaining = ∅ := by
  constructor
  · intro empty
    by_contra nonempty
    exact h.queue_nonempty T (Finset.ne_empty_iff_nonempty.mp nonempty) empty
  · intro empty
    cases eq : p.pending with
    | nil => rfl
    | cons v vs =>
      have leaf := (h.pending_spec v).mp (eq.symm ▸ List.mem_cons_self)
      have one := leaf.2
      rw [empty] at one
      simp [degree, incident] at one

theorem Valid.head_edge {p : Status N m} (h : Valid T p) {v : Fin N} {rest : List (Fin N)}
    (front : p.pending = v :: rest) :
    ∃ i ∈ p.remaining, T.child i = v ∧ incident T p.remaining v = {i} ∧
      weight T p.remaining v = i.val+1 :=
  leaf_edge T h.closed ((h.pending_spec v).mp (front.symm ▸ List.mem_cons_self))

theorem Valid.pop {p : Status N m} (h : Valid T p) {i : Fin m} {v : Fin N}
    {rest : List (Fin N)} (front : p.pending = v :: rest)
    (live : i ∈ p.remaining) (child : T.child i = v) : Valid T (pop T p i rest) := by
  let S := p.remaining.erase i
  have leaf : Leaf T p.remaining v := (h.pending_spec v).mp (front.symm ▸ List.mem_cons_self)
  have leafC : Leaf T p.remaining (T.child i) := child.symm ▸ leaf
  have childOff : ¬ Leaf T S v := by
    have eq := (degree_weight_erase T live v).1
    change degree T S v = _ at eq
    rw [ite_eq_left (.inr child)] at eq
    intro inQueue
    have one := inQueue.2
    rw [eq,leaf.2] at one
    contradiction
  have noParent : ¬ Leaf T p.remaining (T.parent i) := leaf_parent_not_leaf T h.closed live
  have dist : T.parent i ≠ v := child ▸ T.parent_ne_child i
  have nd : (v :: rest).Nodup := front ▸ h.pending_nodup
  have freshV : v ∉ rest := (List.nodup_cons.mp nd).1
  have parentAbsent : T.parent i ∉ rest := by
    intro mem
    exact noParent ((h.pending_spec _).mp (front.symm ▸ List.mem_cons_of_mem _ mem))
  have tail_iff (x : Fin N) (nx : x ≠ v) : x ∈ rest ↔ Leaf T p.remaining x := by
    rw [← h.pending_spec, front]
    simp [nx]
  have unaffected (x : Fin N) (noP : x ≠ T.parent i) (noV : x ≠ v) :
      Leaf T S x ↔ Leaf T p.remaining x := by
    have eq := (degree_weight_erase T live x).1
    have no : ¬ (T.parent i = x ∨ T.child i = x) := by simp [child, Ne.symm noP, Ne.symm noV]
    rw [ite_eq_right no, Nat.sub_zero] at eq
    simp only [Leaf, S, eq]
  have freshI : i ∉ p.output := fun mem => (h.output_spec i).mp mem live
  refine ⟨closed_erase T h.closed leafC, ?_, ?_, nodup_snoc h.output_nodup freshI, ?_, ?_⟩
  · change (if Leaf T S (T.parent i) then rest ++ [T.parent i] else rest).Nodup
    split
    · exact nodup_snoc (List.nodup_cons.mp nd).2 parentAbsent
    · exact (List.nodup_cons.mp nd).2
  · intro x
    change x ∈ (if Leaf T S (T.parent i) then rest ++ [T.parent i] else rest) ↔ Leaf T S x
    by_cases px : x = T.parent i
    · subst x
      by_cases l : Leaf T S (T.parent i) <;> simp [l,parentAbsent]
    · by_cases vx : x = v
      · subst x
        by_cases l : Leaf T S (T.parent i) <;> simp [l,childOff,freshV,px]
      · by_cases l : Leaf T S (T.parent i) <;>
          simp [l,px,unaffected x px vx,tail_iff x vx]
  · intro j
    change j ∈ p.output ++ [i] ↔ j ∉ p.remaining.erase i
    by_cases same : j = i <;> simp [same,h.output_spec]
  · change (p.output ++ [i]).Pairwise (fun a b => T.child a ≠ T.parent b)
    rw [List.pairwise_append]
    refine ⟨h.order,by simp,?_⟩
    intro a ha b hb eq
    have bi := List.mem_singleton.mp hb
    subst b
    exact (h.output_spec a).mp ha (h.closed i live a eq)

/-- The physical FIFO can keep its consumed prefix in place. The labels
ever written to it are exactly the processed children followed by the live queue. -/
theorem Valid.queue_history_nodup {p : Status N m} (h : Valid T p) :
    ((p.output.map T.child) ++ p.pending).Nodup := by
  rw [List.nodup_append]
  refine ⟨h.output_nodup.map T.child_injective,h.pending_nodup,?_⟩
  intro x hx y hy eq
  subst y
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,same,_,_⟩ := leaf_edge T h.closed ((h.pending_spec _).mp hy)
  exact (h.output_spec i).mp hi (T.child_injective same ▸ hj)

theorem Valid.queue_capacity {p : Status N m} (h : Valid T p) :
    p.output.length + p.pending.length ≤ N := by
  have length := (h.queue_history_nodup T).length_le_of_subset (l₂ := List.finRange N)
    (fun _ _ => List.mem_finRange _)
  simpa using length

theorem Valid.output_length {p : Status N m} (h : Valid T p) :
    p.output.length + p.remaining.card = m := by
  have complement : p.output.toFinset = p.remainingᶜ := by
    ext i
    simp [h.output_spec]
  rw [← List.toFinset_card_of_nodup h.output_nodup, complement, Finset.card_compl, Fintype.card_fin]
  have bound : p.remaining.card ≤ m := by simpa using Finset.card_le_univ p.remaining
  omega

theorem Valid.child_first {p : Status N m} (h : Valid T p) (i j : Fin p.output.length)
    (edge : T.parent (p.output.get i) = T.child (p.output.get j)) : i.val < j.val := by
  by_contra! no
  rcases Nat.lt_or_eq_of_le no with lt | eq
  · have order := List.pairwise_iff_getElem.mp h.order j.val i.val j.isLt i.isLt lt
    exact order edge.symm
  · have same : j = i := Fin.ext eq
    subst j
    exact T.parent_ne_child _ edge

inductive Step (T : Tree N m) : Status N m → Status N m → Prop where
  | leaf {p : Status N m} {v : Fin N} {rest : List (Fin N)} {i : Fin m}
      (front : p.pending = v :: rest) (live : i ∈ p.remaining) (child : T.child i = v) :
      Step T p (pop T p i rest)

theorem finish (p : Status N m) (valid : Valid T p) :
    ∃ q, Relation.ReflTransGen (Step T) p q ∧ Valid T q ∧ q.remaining = ∅ := by
  by_cases empty : p.remaining = ∅
  · exact ⟨p,.refl,valid,empty⟩
  have pending := valid.queue_nonempty T (Finset.ne_empty_iff_nonempty.mp empty)
  cases front : p.pending with
  | nil => exact False.elim (pending front)
  | cons v rest =>
    obtain ⟨i,live,child,_,_⟩ := valid.head_edge T front
    have next := valid.pop T front live child
    obtain ⟨q,run,ok,stop⟩ := finish (pop T p i rest) next
    exact ⟨q,(Relation.ReflTransGen.single (.leaf front live child)).trans run,ok,stop⟩
termination_by p.remaining.card
decreasing_by
  exact Finset.card_erase_lt_of_mem live

theorem Valid.output_perm {p : Status N m} (h : Valid T p) (empty : p.remaining = ∅) :
    p.output.Perm (List.finRange m) := by
  apply (List.perm_ext_iff_of_nodup h.output_nodup (List.nodup_finRange _)).mpr
  intro i
  simp [h.output_spec,empty]

theorem peel_order :
    ∃ p, Relation.ReflTransGen (Step T) (initial T) p ∧
      p.output.Perm (List.finRange m) ∧
      ∀ i j : Fin p.output.length,
        T.parent (p.output.get i) = T.child (p.output.get j) → i.val < j.val := by
  obtain ⟨p,run,h,empty⟩ := finish T (initial T) (initial_valid T)
  exact ⟨p,run,h.output_perm T empty,h.child_first T⟩

end DFlat.Ram.Peel
