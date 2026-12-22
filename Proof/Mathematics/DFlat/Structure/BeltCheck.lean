import DFlat.Structure.Belt

namespace DFlat.Structure
open Trace Outside

abbrev Schedule := Spoke × List Spoke

namespace Belt
def isLinked (g : Patch) (x : Spoke) : Bool :=
  (g.ring ≤ x.1 && x.1 < g.ring + g.inner) &&
  (x.2 < g.ring && (neighbors g x.1).contains x.2)

def turn (g : Patch) (x : Spoke) : List Spoke → Bool
  | [] => true
  | y::ys =>
    (if x.2 = y.2 then (neighbors g x.1).contains y.1
     else x.1 == y.1 && (neighbors g x.2).contains y.2) && turn g y ys

def unique : List Spoke → Bool
  | [] => true
  | x::xs => !xs.contains x && unique xs

theorem turn_iff {g : Patch} {s : Spoke} {l : List Spoke} :
    turn g s l = true ↔ consecutive g s l := by
  induction l generalizing s with
  | nil => simp [turn,consecutive]
  | cons y ys ih =>
    by_cases e : s.2 = y.2 <;> simp [turn,consecutive,e,ih,mem_neighbors]

theorem unique_iff {l : List Spoke} : unique l = true ↔ l.Nodup := by
  induction l <;> simp_all [unique]

def check (g : Patch) (w : Schedule) :=
  let xs := w.2 ++ [w.1]
  (0 < g.ring) && (xs.all (isLinked g) && (unique xs &&
    (turn g w.1 xs && sides w.1 xs == chain 0 (List.range' 1 (g.ring-1)) 0)))

theorem sound {g : Patch} {w : Schedule} (ok : check g w = true) : Belt g w.1 w.2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,isLinked,
    List.contains_iff_mem,mem_neighbors,unique_iff,turn_iff,beq_iff_eq] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩

def tests : List Patch → List Schedule → Bool
  | [], [] => true
  | p::ps, w::ws => check p w && tests ps ws
  | _, _ => false

structure Covers (ps : List Patch) (ws : List Schedule) : Prop where
  length : ps.length = ws.length
  valid : ∀ (i : Nat) (hp : i < ps.length) (hw : i < ws.length),
    Belt ps[i] ws[i].1 ws[i].2

theorem tests_sound {ps : List Patch} {ws : List Schedule}
    (h : tests ps ws = true) : Covers ps ws := by
  induction ps generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨rfl, by simp⟩
    | cons => simp [tests] at h
  | cons p ps ih =>
    cases ws with
    | nil => simp [tests] at h
    | cons w ws =>
      simp only [tests,Bool.and_eq_true] at h
      have tail := ih h.2
      refine ⟨by simp [tail.length],?_⟩
      intro i hp hw
      cases i with
      | zero => exact sound h.1
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact tail.valid i _ _

theorem Covers.append {ps qs : List Patch} {ws xs : List Schedule}
    (a : Covers ps ws) (b : Covers qs xs) : Covers (ps ++ qs) (ws ++ xs) := by
  refine ⟨by simp [a.length,b.length],?_⟩
  intro i hp hw
  by_cases h : i < ps.length
  · have hw' : i < ws.length := a.length ▸ h
    rw [List.getElem_append_left h,List.getElem_append_left hw']
    exact a.valid i h hw'
  · have h' := Nat.le_of_not_lt h
    have hw' : ws.length ≤ i := a.length ▸ h'
    rw [List.getElem_append_right h', List.getElem_append_right hw']
    simp only [a.length]
    exact b.valid _ _ _

end Belt
end DFlat.Structure
