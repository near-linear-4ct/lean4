import DFlat.Simultaneous.Choice

/-! The incidence list of a component is all that is needed to choose
its new bit. The functional maps below specify read and write behavior.
The bounds count list entries visited, independently of map implementation. -/

namespace DFlat.Simultaneous
variable {α : Type} (q : α → Request)

def traffic (index : Nat → List α) : List Nat → Nat
  | [] => 0
  | i::todo => (index i).length + traffic index todo

theorem traffic_cons (a : α) (as : List α) (todo : List Nat) :
    traffic (fun i => incident q i (a::as)) todo =
      (todo.filter (q a).scope.contains).length + traffic (fun i => incident q i as) todo := by
  induction todo with
  | nil => rfl
  | cons i todo ih =>
    rw [traffic,ih,traffic]
    unfold incident
    by_cases h : i ∈ (q a).scope <;>
      simp only [List.filter_cons,List.contains_iff_mem,h,↓reduceIte,List.length_cons] <;> omega

theorem traffic_le (as : List α) (todo : List Nat) (nd : todo.Nodup)
    (short : ∀ a ∈ as, (q a).scope.length ≤ 18) :
    traffic (fun i => incident q i as) todo ≤ 18 * as.length := by
  induction as with
  | nil =>
    induction todo with
    | nil => exact Nat.le_refl _
    | cons i todo ih =>
      rw [traffic, show (incident q i []).length = 0 from rfl,Nat.zero_add]
      exact ih (List.nodup_cons.mp nd).2
  | cons a as ih =>
    have sub : (todo.filter (q a).scope.contains) ⊆ (q a).scope :=
      fun _ hm => List.contains_iff_mem.mp (List.mem_filter.mp hm).2
    have h := (nd.sublist List.filter_sublist).length_le_of_subset sub
    rw [traffic_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (18 * _)]
    exact Nat.add_le_add (Nat.le_trans h (short a (by simp))) (ih (by grind))

def assignedScore (w : Picks) (openBit p : Picks) : List Nat → Nat
  | [] => 1
  | i::is =>
    let rest := assignedScore w openBit p is
    if openBit i then rest else if p i = w i then 2 * rest else 0

def partialMass (openBit p : Picks) : List α → Nat
  | [] => 0
  | a::as => weight (q a) * assignedScore (q a).want openBit p (q a).scope +
      partialMass openBit p as

theorem partialMass_eq (todo : List Nat) (p : Picks) (as : List α) :
    partialMass q todo.contains p as = mass q todo p as := by
  have eq (w : Picks) (s : List Nat) : assignedScore w todo.contains p s = score w todo p s := by
    induction s with
    | nil => rfl
    | cons i s ih => simp only [assignedScore,score,List.contains_iff_mem,ih]
  induction as with
  | nil => rfl
  | cons a as ih => rw [partialMass,mass,eq,ih]

/-- The live counts of the two alternatives use only the incidences at i,
with at most 18 label reads per request per alternative. -/
def sparse (index : Nat → List α) : List Nat → Picks → Picks → Picks
  | [], _, p => p
  | i::todo, openBit, p =>
    let rest := setBit openBit i false
    let tally := fun b => partialMass q rest (setBit p i b) (index i)
    let pick := decide (tally false ≤ tally true)
    sparse index todo rest (setBit p i pick)

theorem sparse_eq (as : List α) (index : Nat → List α)
    (ok : ∀ i, index i = incident q i as) (todo : List Nat) (nd : todo.Nodup)
    (p : Picks) :
    sparse q index todo todo.contains p = chooseBits q as todo p := by
  induction todo generalizing p with
  | nil => rfl
  | cons i todo ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    have eq : setBit (i::todo).contains i false = todo.contains := by
      funext j
      by_cases h : j=i
      · subst j; simp [setBit,miss]
      · simp [setBit,h]
    rw [sparse,eq]
    simp only [ok,partialMass_eq]
    exact ih nd _

theorem sparse_survival (as : List α) (index : Nat → List α)
    (ok : ∀ i, index i = incident q i as)
    (short : ∀ a ∈ as, (q a).scope.length ≤ 18) :
    let todo := agenda q as
    let p := sparse q index todo todo.contains (fun _ => false)
    as.length ≤ 2^18 * (as.filter (fun a => accepts (q a) p)).length ∧
      traffic index todo ≤ 18 * as.length := by
  have nd : (agenda q as).Nodup := nodup_distinct _
  dsimp only
  rw [sparse_eq q as index ok _ nd]
  constructor
  · exact Nat.le_trans (mass_start q _ _ _
      (fun a ha i hi => mem_distinct.mpr (List.mem_flatMap.mpr ⟨a,ha,hi⟩)))
      (Nat.le_trans (chooseBits_mass q as (agenda q as) _) (mass_end q as _ short))
  · rw [funext ok]; exact traffic_le q as _ nd short

end DFlat.Simultaneous
