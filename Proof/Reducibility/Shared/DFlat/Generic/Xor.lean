import DFlat.Generic.Frontier

/-! A short algebraic proof that the local equations suffice for a vertex
coloring. Bit vectors in this file index edges or vertices, not assignments.
A row combination witnesses every equality of linear forms used below. -/
namespace DFlat.Trit

def form (l : Vec) := l.foldr (fun i m => 2^i ^^^ m) 0
def lin (f : Values) (n mask : Nat) :=
  (List.range n).foldr (fun i x => (if mask.testBit i then f i else 0) ^^^ x) 0

variable {f : Values} {n i x : Nat}

private theorem swap_xor (x y z : Nat) :
    (x ^^^ (y ^^^ z)) = (y ^^^ (x ^^^ z)) := by
  rw [← Nat.xor_assoc,Nat.xor_comm x y,Nat.xor_assoc]

theorem lin_add (f : Values) (n a b : Nat) :
    lin f n (a ^^^ b) = lin f n a ^^^ lin f n b := by
  unfold lin
  generalize List.range n = is
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.foldr_cons,ih,List.foldr_cons,List.foldr_cons,Nat.testBit_xor]
    cases a.testBit i <;> cases b.testBit i <;>
      simp [Nat.xor_assoc,swap_xor]
    rw [← Nat.xor_assoc (f i) (f i), Nat.xor_self, Nat.zero_xor]

theorem lin_zero (f : Values) (n : Nat) : lin f n 0 = 0 := by
  have h := lin_add f n 0 0
  simpa using h

theorem lin_one (f : Values) (h : i<n) : lin f n (2^i) = f i := by
  unfold lin
  have aux (xs : List Nat) (hn : xs.Nodup) :
      xs.foldr (fun j x => (if (2^i : Nat).testBit j then f j else 0) ^^^ x) 0 =
        if i ∈ xs then f i else 0 := by
    induction xs with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hn
      rw [List.foldr_cons,ih hn.2,Nat.testBit_two_pow]
      by_cases e : i=a
      · subst i; simp [hn.1]
      · simp [e]
  rw [aux _ List.nodup_range]
  simp [h]

theorem lin_lt (h : ∀ i, i < n → f i < 4) (x : Nat) : lin f n x < 4 := by
  unfold lin
  have hl : ∀ i ∈ List.range n, f i < 4 := fun i a => h i (List.mem_range.mp a)
  generalize List.range n = l at *
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons]
    refine Nat.xor_lt_two_pow (n:=2) ?_ (ih (fun k h => hl k (List.mem_cons_of_mem _ h)))
    split
    · exact hl _ List.mem_cons_self
    · decide

def values (f : Values) (i : Nat) := f i + 1

theorem lin_form {xs : Vec} (h : ∀ i ∈ xs, i<n) :
    lin (values f) n (form xs) = sum f xs := by
  induction xs with
  | nil => exact lin_zero _ _
  | cons i xs ih =>
    change lin _ _ (2^i ^^^ form xs) = _
    rw [lin_add, lin_one _ (h _ List.mem_cons_self), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rfl

/-- A step in a certificate may copy a row already known to have XOR
zero or add it to the current combination. Invalid row IDs contribute 0. -/
def combine (r : Rules) (js : Vec) : Nat :=
  js.foldr (fun i x => form (r[i]?.getD []) ^^^ x) 0

theorem combine_zero {r : Rules} (h : satisfies r f)
    (hr : ∀ l ∈ r, ∀ i ∈ l, i<n) (js : Vec) :
    lin (values f) n (combine r js) = 0 := by
  induction js with
  | nil => exact lin_zero _ _
  | cons j js ih =>
    change lin _ _ (form (r[j]?.getD []) ^^^ combine r js) = 0
    rw [lin_add,ih,Nat.xor_zero]
    cases e : r[j]? with
    | none => exact lin_zero _ _
    | some l =>
      have hl := List.mem_of_getElem? e
      rw [Option.getD_some,lin_form (hr _ hl),h _ hl]

/-- Paths from vertex 0 along the first r-1 boundary edges. -/
def boundaryMasks (keys : Vec) := (keys.map fun i => (2:Nat)^i).scanl (· ^^^ ·) 0

theorem lin_scan (f : Values) (n z : Nat) (l : Vec) :
    (l.scanl (· ^^^ ·) z).map (lin f n) =
      (l.map (lin f n)).scanl (· ^^^ ·) (lin f n z) := by
  induction l generalizing z with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.scanl_cons,ih,lin_add]

theorem boundary_eval {keys : Vec} (h : ∀ i ∈ keys, i<n) (f : Values) :
    (boundaryMasks keys).map (lin (values f) n) =
      (keys.map (values f)).scanl (· ^^^ ·) 0 := by
  unfold boundaryMasks
  rw [lin_scan,List.map_map,lin_zero]
  have e : (keys.map (lin (values f) n ∘ fun i => (2:Nat)^i)) = keys.map (values f) :=
    List.map_congr_left fun i hi => lin_one _ (h i hi)
  rw [e]

end DFlat.Trit
