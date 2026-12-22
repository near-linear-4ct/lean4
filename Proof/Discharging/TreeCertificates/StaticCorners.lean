import DFlat.Cartwheel.MinorProgram

namespace DFlat.Cartwheel.Minor
open Rules Rules.Wheel Flow

/-- Sparse binary table keyed by natural numbers, reading low bits first.
A value at a node stores the remaining key zero. -/

inductive Index (α : Type) where
  | nil
  | node (zero : Option α) (even odd : Index α)
  deriving Repr, DecidableEq

variable {α : Type}

def Index.get (key : Nat) (t : Index α) : Option α :=
  match t with
  | .nil => none
  | .node z e o =>
    if key = 0 then z
    else if key % 2 = 0 then get (key / 2) e else get (key / 2) o
termination_by structural t

def Index.alter (key : Nat) (f : Option α → Option α) (t : Index α) : Index α :=
  let (z,e,o) := match t with | .nil => (none,.nil,.nil) | .node z e o => (z,e,o)
  if key = 0 then .node (f z) e o
  else if key % 2 = 0 then .node z (alter (key / 2) f e) o else .node z e (alter (key / 2) f o)
termination_by key

theorem Index.get_alter (i j : Nat) (f : Option α → Option α) (t : Index α) :
    (t.alter i f).get j = if i = j then f (t.get j) else t.get j := by
  induction i using Nat.strongRecOn generalizing j t with
  | ind i ih =>
    rw [Index.alter.eq_def]
    by_cases hi : i = 0
    · subst i
      cases t <;> by_cases hj : j = 0 <;>
        simp [Index.get, hj, eq_comm] <;>
        split <;> simp [Index.get]
    · by_cases hj : j = 0
      · subst j
        cases t <;> simp [Index.get, hi] <;>
          split <;> simp [Index.get]
      · by_cases he : i % 2 = 0 <;> by_cases hj' : j % 2 = 0 <;>
          cases t <;>
          simp only [hi, he, hj', hj, Index.get, ↓reduceIte] <;>
          try rw [ih (i/2) (by omega)] <;>
          first | (congr 1; apply propext; omega) | rw [ite_eq_right (show i ≠ j by omega)]
        all_goals rw [ite_eq_right (show i ≠ j by omega)]

abbrev Candidate := Nat × Nat × Nat

def degreeClass (k : Nat) := if 5 ≤ k && k ≤ 8 then k else 9

theorem triples_degreeClass (d i k : Nat) :
    Fan.triples d i (degreeClass k) = Fan.triples d i k := by
  unfold Fan.triples
  suffices Fan.front (degreeClass k) = Fan.front k by rw [this]
  by_cases h : 5 ≤ k ∧ k ≤ 8
  · simp [degreeClass,h]
  · have not5 : k ≠ 5 := by omega
    have not6 : k ≠ 6 := by omega
    have not7 : k ≠ 7 := by omega
    have not8 : k ≠ 8 := by omega
    simp [degreeClass,h]
    unfold Fan.front
    split <;> simp_all

def addCandidates (back : Bool) (i k : Nat) (tri : Triples) :
    List (Nat × Nat × Candidate) :=
  tri.map fun (a,b,c) => if back then (a,c,i,k,b) else (a,b,i,k,c)

def applicable (word : List Nat) (p : Candidate) : Bool :=
  p.1 == 0 || degreeClass (word[p.1-1]?.getD 9) == p.2.1

def choose (word : List Nat) (a b : Nat) (xs : List (Nat × Nat × Candidate)) :=
  xs.findSome? fun p =>
    if p.1 == a && p.2.1 == b && applicable word p.2.2 then some p.2.2.2.2 else none

private theorem choose_add (word : List Nat) (a b : Nat) (back : Bool)
    (i k : Nat) (tri : Triples) :
    choose word a b (addCandidates back i k tri) =
      if applicable word (i,k,0) then corner tri a b back else none := by
  by_cases h : applicable word (i,k,0)
  · induction tri with
    | nil => simp [choose,addCandidates,corner,h]
    | cons p tri ih =>
      obtain ⟨x,y,z⟩ := p
      unfold applicable at h
      cases back <;> by_cases hx : x = a <;> by_cases hy : y = b <;> by_cases hz : z = b <;>
        simp_all [choose,addCandidates,corner,applicable]
  · unfold applicable at h
    simp [choose,addCandidates,List.findSome?_map,Function.comp_def,applicable,h]
    cases back <;> simp_all

private theorem choose_append (word : List Nat) (a b : Nat)
    (xs ys : List (Nat × Nat × Candidate)) :
    choose word a b (xs ++ ys) = (choose word a b xs).or (choose word a b ys) := by
  simp [choose, List.findSome?_append]

def templateCandidates (d : Nat) (back : Bool) :=
  addCandidates back 0 0 (fan 0 (rim d)) ++
    (rim d).flatMap fun i =>
      [5,6,7,8,9].flatMap fun k => addCandidates back i k (Fan.triples d i k)

private theorem choose_spoke (word : List Nat) (a b : Nat) (back : Bool)
    {i d : Nat} (hi : i ≠ 0) :
    choose word a b ([5,6,7,8,9].flatMap fun k => addCandidates back i k (Fan.triples d i k)) =
      corner (Fan.triples d i (word[i-1]?.getD 9)) a b back := by
  rw [← triples_degreeClass]
  generalize hh : degreeClass (word[i-1]?.getD 9) = k
  have hk : k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by
    rw [← hh]
    unfold degreeClass
    split
    · rename_i h
      have h' := Bool.and_eq_true_iff.mp h
      simp at h'
      omega
    · omega
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [List.flatMap_cons,choose_append,choose_add,applicable,hi,hh]

private theorem corner_append (u v : Triples) (a b : Nat) (back : Bool) :
    corner (u ++ v) a b back = (corner u a b back).or (corner v a b back) := by
  simp [corner,List.findSome?_append]

private theorem choose_template (word : List Nat) (a b : Nat) (back : Bool) :
    choose word a b (templateCandidates word.length back) =
      corner (Fan.triangles word) a b back := by
  simp only [templateCandidates,Fan.triangles,choose_append,choose_add,corner_append]
  change (corner _ a b back).or _ = (corner _ a b back).or _
  congr 1
  generalize he : rim word.length = rimLabels
  have nonzero : ∀ i ∈ rimLabels, i ≠ 0 := by
    rw [← he]
    intro i hi
    unfold rim at hi
    simp at hi
    omega
  clear he
  induction rimLabels with
  | nil => rfl
  | cons i rimLabels ih =>
    have hs := choose_spoke word a b back (d := word.length) (nonzero i (by simp))
    simp only [List.flatMap_cons, choose_append,corner_append] at hs ⊢
    rw [hs]
    congr 1
    exact ih (fun j hj => nonzero j (by simp [hj]))

abbrev CornerCandidates := Index (Index (List Candidate))

def indexCandidates (xs : List (Nat × Nat × Candidate)) : CornerCandidates :=
  xs.foldr (fun (a,b,p) t =>
    t.alter a fun row => some ((row.getD .nil).alter b fun rest => some (p::rest.getD []))) .nil

def cornerChoices (t : CornerCandidates) (a b : Nat) : List Candidate :=
  ((t.get a).bind (Index.get b)).getD []

private theorem cornerChoices_alter (t : CornerCandidates) (a b a' b' : Nat) (p : Candidate) :
    cornerChoices (t.alter a' fun row =>
      some ((row.getD .nil).alter b' fun rest => some (p::rest.getD []))) a b =
      if a' = a ∧ b' = b then p :: cornerChoices t a b else cornerChoices t a b := by
  simp only [cornerChoices, Index.get_alter]
  split
  · next eq =>
    by_cases hb : b'=b <;> cases t.get a <;> simp [eq,hb,Option.getD, Index.get_alter, Index.get]
  · next eq => simp [eq]

theorem indexChoices (word : List Nat) (a b : Nat) (xs : List (Nat × Nat × Candidate)) :
    (cornerChoices (indexCandidates xs) a b).findSome?
      (fun p => if applicable word p then some p.2.2 else none) = choose word a b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a',b',p⟩ := x
    change (cornerChoices ((indexCandidates xs).alter a' _) a b).findSome? _ = _
    rw [cornerChoices_alter]
    by_cases h : a'=a ∧ b'=b <;> simp [h, choose, List.findSome?_cons] at ih ⊢
    all_goals rw [ih]

def compiledCornerTable (d : Nat) (back : Bool) :=
  indexCandidates (templateCandidates d back)

def compiledCorner (word : List Nat) (a b : Nat) (back : Bool) :=
  (cornerChoices (compiledCornerTable word.length back) a b).findSome?
    (fun p => if applicable word p then some p.2.2 else none)

theorem compiledCorner_eq (word : List Nat) (a b : Nat) (back : Bool) :
    compiledCorner word a b back = corner (Fan.triangles word) a b back := by
  rw [compiledCorner,compiledCornerTable,indexChoices,choose_template]

end DFlat.Cartwheel.Minor
