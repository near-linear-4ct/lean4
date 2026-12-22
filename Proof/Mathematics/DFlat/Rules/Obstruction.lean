import DFlat.Rules.Apply
import DFlat.Structure.Bounds

/-! Certificates of occurrence in a combined rule. A missing ring vertex
has image 0. At a cut vertex, keep a ring vertex to make the retained
neighbors consecutive. A single nonzero target label cannot be used twice. -/
namespace DFlat.Rules
open Trace Structure

structure PC where
  rule : Rule
  source : Nat
  target : Nat
  members : List Nat

def PC.Label (p : PC) (x : Nat) := 0 < x ∧ x ≤ p.rule.rows.length

def PC.Respects (p : PC) (d : Nat → Nat) :=
  ∀ i, (p.rule.row i).allows (d i)

structure Copy where
  labels : List Nat
  orders : List (List Nat)

def Copy.atV (m : Copy) (x : Nat) := (m.labels[x]?).getD 0
def Copy.order (m : Copy) (g : Patch) (x : Nat) := (m.orders[x-g.ring]?).getD []

def turns (l : List Nat) := l.zip (l.drop 1 ++ l.take 1)

def goodRow (g : Patch) (p : PC) (m : Copy) (x : Nat) : Prop :=
  let row := m.order g x
  row.Nodup ∧
  (∀ y, y ∈ row ↔ adjacent g x y) ∧
  (∀ y ∈ row, m.atV y ≠ 0 → m.atV y ∈ (p.rule.row (m.atV x)).ns) ∧
  (∀ t ∈ turns row, adjacent g t.1 t.2 ∧
    (m.atV t.1 ≠ 0 → m.atV t.2 ≠ 0 → p.rule.spin false (m.atV x) (m.atV t.1) = m.atV t.2)) ∧
  ((turns row).filter fun t => m.atV t.1 != 0 && m.atV t.2 == 0).length ≤ 1

structure Occurs (g : Patch) (p : PC) (d : Nat → Nat) (m : Copy) : Prop where
  labels : ∀ x, Internal g x → p.Label (m.atV x)
  injective : ∀ x y, Internal g x → Internal g y → m.atV x = m.atV y → x = y
  degree : ∀ x, Internal g x → d (m.atV x) = degree g x
  rotation : ∀ x, Internal g x → goodRow g p m x

variable {g : Patch} {p : PC} {d : Nat → Nat} {m : Copy}

theorem Occurs.edge (c : Occurs g p d m) {x y : Nat}
    (hx : Internal g x) (hy : Internal g y) (e : adjacent g x y) :
    m.atV y ∈ (p.rule.row (m.atV x)).ns :=
  (c.rotation x hx).2.2.1 y (((c.rotation x hx).2.1 y).mpr e)
    (Nat.ne_of_gt (c.labels y hy).1)

def rowTest (g : Patch) (p : PC) (m : Copy) (x : Nat) :=
  let row := m.order g x
  distinct row &&
  ((row.all fun y => (neighbors g x).contains y) &&
  (((neighbors g x).all fun y => row.contains y) &&
  ((row.all fun y => m.atV y == 0 || (p.rule.row (m.atV x)).ns.contains (m.atV y)) &&
  (((turns row).all fun t => (neighbors g t.1).contains t.2 &&
    (m.atV t.1 == 0 || m.atV t.2 == 0 ||
      p.rule.spin false (m.atV x) (m.atV t.1) == m.atV t.2)) &&
   decide (((turns row).filter fun t => m.atV t.1 != 0 && m.atV t.2 == 0).length ≤ 1)))))

theorem row_sound {x : Nat} (h : rowTest g p m x = true) : goodRow g p m x := by
  simp only [rowTest,List.all_eq_true,Bool.and_eq_true,distinct_iff,List.contains_iff_mem,
    mem_neighbors,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨nd,a,b,c,e,k⟩ := h
  refine ⟨nd,fun y => ⟨a y,b y⟩,fun y hy hne => (c y hy).resolve_left hne,?_,k⟩
  exact fun t ht => ⟨(e t ht).1,fun x y => (e t ht).2.resolve_left (by
    rintro (h|h)
    · exact x h
    · exact y h)⟩

def copyTest (g : Patch) (p : PC) (r : Nat → Row) (m : Copy) :=
  (vertices g).all fun x =>
    let v := m.atV x
    (0 < v && v ≤ p.rule.rows.length) &&
    (((vertices g).all fun y => m.atV y != v || y == x) &&
    ((0 < degree g x && (r v).lo == degree g x && (r v).hi == degree g x) &&
       rowTest g p m x))

theorem copy_sound {r : Nat → Row} (ok : copyTest g p r m = true)
    (degreeOK : ∀ i, (r i).allows (d i)) : Occurs g p d m := by
  simp only [copyTest,List.all_eq_true,Bool.and_eq_true,mem_vertices,decide_eq_true_eq,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
  refine ⟨fun x h => (ok x h).1,?_,?_,fun x h => row_sound (ok x h).2.2.2⟩
  · exact fun x y hx hy e => ((ok y hy).2.1 x hx).resolve_left (fun ne => ne e)
  · intro x h
    have t := degreeOK (m.atV x)
    unfold Row.allows at t
    have := (ok x h).2.2.1
    omega

inductive Cover where
  | leaf (i : Fin 8202) (m : Copy)
  | split (v : Nat) (a b : Cover)

def narrow (r : Nat → Row) (v k : Nat) (x : Nat) : Row :=
  if x == v then ⟨k,k,(r x).ns⟩ else r x

def Cover.check (entries : Fin 8202 → Patch) (p : PC) : Cover → (Nat → Row) → Bool
  | .leaf i m, r => copyTest (entries i) p r m
  | .split v a b, r =>
      ((r v).lo == 5 && (r v).hi == 6) &&
      (a.check entries p (narrow r v 5) && b.check entries p (narrow r v 6))

def Blocked (entries : Fin 8202 → Patch) (p : PC) : Prop :=
  ∀ d, p.Respects d → ∃ i m, Occurs (entries i) p d m

theorem Cover.sound {entries : Fin 8202 → Patch} {c : Cover}
    (ok : c.check entries p p.rule.row = true) : Blocked entries p := by
  intro d hd
  -- use the same invariant after fixing an interval to a single value
  suffices ∀ (r : Nat → Row), c.check entries p r = true →
      (∀ i, (r i).allows (d i)) → ∃ i m, Occurs (entries i) p d m by
    exact this _ ok hd
  clear ok
  induction c with
  | leaf i m => exact fun r t f => ⟨i,m,copy_sound (r := r) t f⟩
  | split v a b ia ib =>
    intro r t f
    simp only [check,Bool.and_eq_true,beq_iff_eq] at t
    have k : d v = 5 ∨ d v = 6 := by
      have z := f v
      unfold Row.allows at z
      omega
    have h : ∀ j, (narrow r v (d v) j).allows (d j) := by
      intro j
      by_cases e : j = v
      · simp [narrow,e,Row.allows]
      · simp [narrow,e,f]
    rcases k with e|e
    · rw [e] at h
      exact ia _ t.2.1 h
    · rw [e] at h
      exact ib _ t.2.2 h

end DFlat.Rules
