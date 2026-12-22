import DFlat.Rules.Glued
import DFlat.Structure.Immersion

/-! Finite checks on ordered stars used to identify missing ring slots.
Local injectivity does not imply injectivity of the complete patch. -/
namespace DFlat.Rules
open Plane Structure Trace Rotation
namespace Star
abbrev Rows := List (List Nat)

def row (g : Patch) (rs : Rows) (i : Nat) := (rs[i-g.ring]?).getD []
def step (g : Patch) (rs : Rows) (i j k : Nat) : Bool :=
  (turns (row g rs i)).contains (j,k)

/-- Neighboring stars that prescribe the same corner. -/
def link (g : Patch) (rs : Rows) (k i j : Nat) :=
  (step g rs i j k && step g rs j k i) || (step g rs j i k && step g rs i k j)

def reach (g : Patch) (rs : Rows) (k i j : Nat) : Nat → Bool
  | 0 => i == j
  | n+1 => i == j || (insideNeighbors g k).any (fun b =>
      link g rs k i b && reach g rs k b j n)

def slot (g : Patch) (rs : Rows) (i j : Nat) : Bool :=
  if g.ring ≤ j then
    (row g rs i).any fun k => step g rs i j k && (row g rs j).contains k
  else
    (insideNeighbors g j).all fun b => reach g rs j i b 3

def orient (g : Patch) (rs : Rows) (back : Bool) (x : Spoke) : List Spoke → Bool
  | [] => true
  | y::l =>
    let z := if x.2 = y.2 then y.1 else y.2
    (if back then step g rs x.1 x.2 z else step g rs x.1 z x.2) &&
      orient g rs back y l

def check (g : Patch) (rs : Rows) (a : Spoke) (l : List Spoke) : Bool :=
  ((vertices g).all fun i =>
    let ns := row g rs i
    (ns.length == degree g i) && (ns.any fun j => g.ring ≤ j) &&
      ns.all (fun j => j < g.ring+g.inner && slot g rs i j)) &&
  (orient g rs false a (l++[a]) || orient g rs true a (l++[a]))

variable {n e f : Nat} {G : Plane.Rotation n e f}
  {g : Patch} {rs : Rows} {u : Nat → Fin (n+1)} {i j k : Nat}

structure Local (t : G.Triangulated) (g : Patch) (rs : Rows)
    (u : Nat → Fin (n+1)) (f : Nat → Nat → Fin (n+1)) : Prop where
  order : ∀ i, Internal g i → ∀ j, j ∈ row g rs i ↔ adjacent g i j
  agree : ∀ i, Internal g i → ∀ j, Internal g j → f i j = u j
  perm : ∀ i, Internal g i → ((row g rs i).map (f i)).Perm (t.graph.nb (u i))
  spin : ∀ i, Internal g i → ∀ j k, step g rs i j k = true → Turn G (u i) (f i j) (f i k)

namespace Local
variable {t : G.Triangulated} {F : Nat → Nat → Fin (n+1)} (m : Local t g rs u F)
  {a : Spoke} {l : List Spoke}
include m

private theorem across (hi : Internal g i) (hj : Internal g j)
    (first : step g rs i j k = true) (second : step g rs j k i = true) :
    F i k = F j k := by
  have ij := m.spin i hi j k first
  have ji := m.spin j hj k i second
  rw [m.agree i hi j hj] at ij
  rw [m.agree j hj i hi] at ji
  exact Turn.prev t ((ij.rotate t).rotate t) ji

private theorem joined (hi : Internal g i) (hj : Internal g j)
    (h : link g rs k i j = true) : F i k = F j k := by
  simp only [link,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.elim (fun p => m.across hi hj p.1 p.2) (fun p => (m.across hj hi p.1 p.2).symm)

private theorem propagate {r} (hi : Internal g i) (h : reach g rs k i j r = true) :
    F i k = F j k := by
  induction r generalizing i with
  | zero => rw [show i=j by simpa [reach] using h]
  | succ r ih =>
    simp only [reach,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at h
    rcases h with rfl | ⟨b,mb,l,rem⟩
    · rfl
    have hb := (mem_inside.mp mb).2
    exact (m.joined hi hb l).trans (ih hb rem)

omit m in
theorem slot_ok (h : check g rs a l = true)
    (hi : Internal g i) (hj : j ∈ row g rs i) :
    j < g.ring+g.inner ∧ slot g rs i j = true := by
  have p := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (mem_vertices.mpr hi)
  have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp p).2 j hj
  simpa using q

theorem reconcile (h : check g rs a l = true) :
    ∃ v : Nat → Fin (n+1), (∀ i, Internal g i → v i = u i) ∧
      ∀ i, Internal g i → ∀ k ∈ row g rs i, F i k = v k := by
  classical
  have existsAt (k : Nat) : ∃ z, (Internal g k → z = u k) ∧
      ∀ i, Internal g i → k ∈ row g rs i → F i k = z := by
    by_cases hk : Internal g k
    · exact ⟨u k,fun _ => rfl,fun i hi _ => m.agree i hi k hk⟩
    by_cases j : ∃ i, Internal g i ∧ k ∈ row g rs i
    · obtain ⟨i,hi,r⟩ := j
      obtain ⟨b,s⟩ := slot_ok h hi r
      have lo : ¬g.ring ≤ k := fun ge => hk ⟨ge,b⟩
      rw [slot,ite_eq_right lo] at s
      refine ⟨F i k,fun hi => (hk hi).elim,?_⟩
      intro j hj rj
      exact (m.propagate hi (List.all_eq_true.mp s j
        (mem_inside.mpr ⟨((m.order _ hj _).mp rj).symm,hj⟩))).symm
    · exact ⟨u k,fun _ => rfl,fun i hi r => (j ⟨i,hi,r⟩).elim⟩
  exact ⟨fun k => (existsAt k).choose,fun k => (existsAt k).choose_spec.1,
    fun i hi k r => (existsAt k).choose_spec.2 i hi r⟩
end Local
end Star
end DFlat.Rules
