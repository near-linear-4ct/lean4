import DFlat.Simultaneous.Lookup

/-! Search by boundary positions. The search sees colors and the equality
relations of component labels. Actual label numbers are used only to
turn the selected position bits into a request. -/
namespace DFlat.Simultaneous.FirstPattern
open Outside

structure Key where
  colors : List Color
  equality : Fin 3 → List Bool

structure Pattern where
  partition : Fin 3
  bits : List Bool
  deriving DecidableEq

def positions (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i,j)

theorem mem_positions {n i j : Nat} : (i,j) ∈ positions n ↔ i < n ∧ j < n := by
  simp only [positions,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    exact ⟨ha,hb⟩
  · exact fun ⟨hi,hj⟩ => ⟨i,hi,j,hj,rfl,rfl⟩

theorem positions_length (n : Nat) : (positions n).length = n*n := by
  have rows (l : List Nat) :
      (l.flatMap fun i => (List.range n).map fun j => (i,j)).length = l.length*n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa [positions] using rows (List.range n)

/-- Rows and columns both follow boundary order. Each partition has one
row-major vector of equality bits. -/
def Key.ofLists (colors : List Color) (labels : Fin 3 → List Nat) : Key :=
  ⟨colors,fun t => (positions colors.length).map fun (i,j) => (labels t)[i]? == (labels t)[j]?⟩

@[simp] theorem Key.equality_length (colors : List Color) (labels : Fin 3 → List Nat) (t : Fin 3) :
    ((Key.ofLists colors labels).equality t).length = colors.length*colors.length := by
  simp [Key.ofLists,positions_length]

def Pattern.bit (p : Pattern) (i : Nat) : Bool := p.bits[i]?.getD false

def Pattern.changed (p : Pattern) (colors : List Color) : List Color :=
  List.zipWith (fun x b => if b then swap p.partition x else x) colors p.bits

def Pattern.compatible (p : Pattern) (key : Key) : Bool :=
  (List.zipWith (fun (i,j) same => !same || (p.bit i == p.bit j))
    (positions key.colors.length) (key.equality p.partition)).all id

theorem compatible_ofLists (p : Pattern) (colors : List Color) (labels : Fin 3 → List Nat) :
    p.compatible (Key.ofLists colors labels) = true ↔
      ∀ i < colors.length, ∀ j < colors.length,
        (labels p.partition)[i]? = (labels p.partition)[j]? → p.bit i = p.bit j := by
  simp only [Pattern.compatible,Key.ofLists,List.zipWith_map_right,List.zipWith_self,
    List.all_map,List.all_eq_true,Function.comp_apply,id_eq]
  constructor
  · intro h i hi j hj eq
    have a := h (i,j) (mem_positions.mpr ⟨hi,hj⟩)
    simpa [eq] using a
  · rintro h ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_positions.mp hij
    by_cases e : (labels p.partition)[i]? = (labels p.partition)[j]?
    · simp [e,h i hi j hj e]
    · simp [e]

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    let tail := vectors n
    (tail.map (false :: ·)) ++ (tail.map (true :: ·))

theorem mem_vectors {n : Nat} {bits : List Bool} : bits ∈ vectors n ↔ bits.length = n := by
  induction n generalizing bits with
  | zero => simp [vectors]
  | succ n ih =>
    cases bits with
    | nil => simp [vectors]
    | cons b bits => cases b <;> simp [vectors,ih]

theorem vectors_length (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [vectors,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

def candidates (n : Nat) : List Pattern :=
  ([0,1,2] : List (Fin 3)).flatMap fun t => (vectors n).map fun bits => ⟨t,bits⟩

theorem mem_candidates {n : Nat} {p : Pattern} : p ∈ candidates n ↔ p.bits.length = n := by
  constructor
  · intro h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨bits,hbits,rfl⟩ := List.mem_map.mp h
    exact mem_vectors.mp hbits
  · intro h
    refine List.mem_flatMap.mpr ⟨p.partition,?_,List.mem_map.mpr ⟨p.bits,mem_vectors.mpr h,rfl⟩⟩
    have t : p.partition = 0 ∨ p.partition = 1 ∨ p.partition = 2 := by omega
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using t

theorem candidates_size (n : Nat) : (candidates n).length = 3 * 2^n := by
  simp only [candidates,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,vectors_length,List.length_nil]
  omega

theorem candidates_bounded {n : Nat} (short : n ≤ 18) : (candidates n).length ≤ factor := by
  rw [candidates_size]
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) short)

def succeeds (key : Key) (test : List Color → Bool) (p : Pattern) : Bool :=
  p.compatible key && test (p.changed key.colors)

/-- In each partition, use lexicographic order of position bits with false
before true. Oversize inputs are rejected before enumeration. -/
def select (key : Key) (test : List Color → Bool) : Option Pattern :=
  if key.colors.length ≤ 18 then (candidates key.colors.length).find? (succeeds key test) else none

theorem select_first {key : Key} {test : List Color → Bool} {p : Pattern}
    (h : select key test = some p) :
    succeeds key test p = true ∧
      ∃ pre post, candidates key.colors.length = pre ++ p :: post ∧
        ∀ a ∈ pre, succeeds key test a = false := by
  unfold select at h
  split at h
  · simpa using List.find?_eq_some_iff_append.mp h
  · contradiction

/-- Equal keys give the same partition and position bits when the tests
agree on boundary words of the input length. -/
theorem select_congr {key key' : Key} (sameKey : key = key') {test test' : List Color → Bool}
    (sameTest : ∀ xs, xs.length = key.colors.length → test xs = test' xs) :
    select key test = select key' test' := by
  subst key'
  unfold select
  split
  · rw [← List.head?_filter,← List.head?_filter]
    congr 1
    apply List.filter_congr
    intro p hp
    have long : (p.changed key.colors).length = key.colors.length := by
      simp [Pattern.changed,mem_candidates.mp hp]
    unfold succeeds
    rw [sameTest _ long]
  · rfl

def Pattern.prescriptions (p : Pattern) (labels : Fin 3 → List Nat) : List (Nat × Bool) :=
  (labels p.partition).zip p.bits

/-- Use the first boundary occurrence of each label. Compatible bits
assign the same value at every other occurrence of that label. -/
def toRequest (labels : Fin 3 → List Nat) (p : Pattern) : Request :=
  ⟨p.partition,distinct (labels p.partition),fun a => p.bit ((labels p.partition).idxOf a)⟩

theorem want_at (p : Pattern) {colors : List Color} {labels : Fin 3 → List Nat}
    (ok : p.compatible (Key.ofLists colors labels) = true)
    (size : (labels p.partition).length = colors.length)
    {i : Nat} (hi : i < (labels p.partition).length) :
    (toRequest labels p).want (labels p.partition)[i] = p.bit i := by
  let l := labels p.partition
  let j := l.idxOf l[i]
  have hj : j < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have tag : l[j] = l[i] := List.getElem_idxOf hj
  have eq : l[j]? = l[i]? := by rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hi,tag]
  exact (compatible_ofLists p colors labels).mp ok j (size ▸ hj) i (size ▸ hi) eq

theorem prescriptions_eq (p : Pattern) {colors : List Color} {labels : Fin 3 → List Nat}
    (ok : p.compatible (Key.ofLists colors labels) = true)
    (size : (labels p.partition).length = colors.length) (bits : p.bits.length = colors.length) :
    p.prescriptions labels = (labels p.partition).map (fun a => (a,(toRequest labels p).want a)) := by
  apply List.ext_getElem (by simp [Pattern.prescriptions,size,bits])
  intro i hi hj
  have ix : i < (labels p.partition).length := by simpa using hj
  simp only [Pattern.prescriptions,List.getElem_zip,List.getElem_map,want_at p ok size ix]
  rw [Pattern.bit,List.getElem?_eq_getElem (show i < p.bits.length by omega)]
  rfl

variable {k : Nat} {H : Fin k → Fin k → Prop} {c : Fin k → Color}

def labelsOn (T : Tags H c) (border : List (Fin k)) (t : Fin 3) : List Nat :=
  border.map (T.label t)

def keyOn (T : Tags H c) (border : List (Fin k)) : Key :=
  Key.ofLists (border.map c) (labelsOn T border)

def request (T : Tags H c) (border : List (Fin k)) (test : List Color → Bool) : Option Request :=
  (select (keyOn T border) test).map (toRequest (labelsOn T border))

private theorem changed_eq (T : Tags H c) (border : List (Fin k)) (p : Pattern) (w : Picks)
    (size : p.bits.length = border.length)
    (atPos : ∀ i (hi : i < border.length), w (T.label p.partition border[i]) = p.bit i) :
    p.changed (border.map c) = border.map (move T p.partition w) := by
  apply List.ext_getElem (by simp [Pattern.changed,size])
  intro i hi hj
  have ix : i < border.length := by simpa using hj
  simp only [Pattern.changed,List.getElem_zipWith,List.getElem_map,move,atPos i ix]
  rw [Pattern.bit,List.getElem?_eq_getElem (show i < p.bits.length by rwa [size])]
  rfl

private theorem exists_candidate (T : Tags H c) (border : List (Fin k)) (test : List Color → Bool)
    (can : ∃ d, Kempe H c d ∧ test (border.map d) = true) :
    ∃ p ∈ candidates border.length, succeeds (keyOn T border) test p = true := by
  obtain ⟨d,hd,improves⟩ := can
  obtain ⟨t,w,rfl⟩ := move_complete T hd
  let p : Pattern := ⟨t,border.map fun x => w (T.label t x)⟩
  have size : p.bits.length = border.length := by simp [p]
  have bits (i : Nat) (hi : i < border.length) : p.bit i = w (T.label t border[i]) := by
    simp [p,Pattern.bit,List.getElem?_map,List.getElem?_eq_getElem hi]
  refine ⟨p,mem_candidates.mpr size,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply (compatible_ofLists p (border.map c) (labelsOn T border)).mpr
    simp only [List.length_map]
    intro i hi j hj eq
    have same : T.label t border[i] = T.label t border[j] := by
      simpa [p,labelsOn,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using eq
    rw [bits i hi,bits j hj,same]
  · rw [show (keyOn T border).colors = border.map c from rfl,
      changed_eq T border p w size (fun i hi => (bits i hi).symm)]
    exact improves

/-- A selected pattern determines the concrete request, including one
prescribed bit at each original boundary position. -/
theorem request_spec (T : Tags H c) (border : List (Fin k)) (test : List Color → Bool)
    (short : border.length ≤ 18)
    (can : ∃ d, Kempe H c d ∧ test (border.map d) = true) :
    ∃ p, select (keyOn T border) test = some p ∧ p.bits.length = border.length ∧
      let q := toRequest (labelsOn T border) p
      request T border test = some q ∧ q.partition = p.partition ∧
        q.scope = tagsOn T border q.partition ∧ q.scope.length ≤ 18 ∧
        passes T border test q = true ∧
        ∀ i (hi : i < border.length), q.want (T.label q.partition border[i]) = p.bit i := by
  obtain ⟨p,hp,good⟩ := exists_candidate T border test can
  have pick : select (keyOn T border) test =
      (candidates border.length).find? (succeeds (keyOn T border) test) := by
    simp [keyOn,Key.ofLists,select,short]
  cases h : select (keyOn T border) test with
  | none =>
    rw [pick] at h
    exact (List.find?_eq_none.mp h p hp good).elim
  | some q =>
    have result := h
    rw [pick] at result
    have len := mem_candidates.mp (List.mem_of_find?_eq_some result)
    have success : succeeds (keyOn T border) test q = true := List.find?_some result
    obtain ⟨compat,passesColor⟩ := Bool.and_eq_true_iff.mp success
    let r := toRequest (labelsOn T border) q
    have reads (i : Nat) (hi : i < border.length) :
        r.want (T.label q.partition border[i]) = q.bit i := by
      have hi' : i < (labelsOn T border q.partition).length := by simpa [labelsOn] using hi
      have atLabel := want_at q (colors := border.map c) compat (by simp [labelsOn]) hi'
      simpa only [labelsOn,List.getElem_map] using atLabel
    have small : r.scope.length ≤ 18 := by
      unfold r toRequest
      exact Nat.le_trans (length_distinct _) (by simpa [labelsOn] using short)
    refine ⟨q,rfl,len,?_,rfl,rfl,small,?_,reads⟩
    · simp [request,h]
    · change test (border.map (move T q.partition r.want)) = true
      rw [← changed_eq T border q r.want len reads]
      exact passesColor

end DFlat.Simultaneous.FirstPattern
