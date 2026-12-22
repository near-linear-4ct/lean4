import DFlat.Cartwheel.Patterns

namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def listed (w : List Nat) := simple11.contains w || deep11.contains w

def reaches (w : List Nat) : Nat → Bool
  | 0 => listed w
  | k+1 => listed w || reaches (roll w) k

theorem complete11 : (words 11 5).all (fun w => reaches w 10) = true := by decide +kernel

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v : Nat → Fin (n+1)}

def Index (i : Nat) := if i = 0 then 0 else if i = 11 then 1 else i+1

def Arranged (t : G.Triangulated) (x : Fin (n+1)) (v : Nat → Fin (n+1)) :=
  v 0 = x ∧ ((Wheel.rim 11).map v).Perm (t.graph.nb x) ∧
  ∀ p ∈ turns (Wheel.rim 11), Turn G x (v p.1) (v p.2)

theorem roll_map {α : Type} (v : Nat → α) :
    (Wheel.rim 11).map (v ∘ Index) = roll ((Wheel.rim 11).map v) := by
  rw [← List.map_map,show (Wheel.rim 11).map Index = roll (Wheel.rim 11) by decide]
  simp only [roll,List.map_append,List.map_drop,List.map_take]

theorem Arranged.rotate (h : Arranged t x v) : Arranged t x (v ∘ Index) := by
  refine ⟨h.1,?_,?_⟩
  · rw [roll_map]
    exact (List.perm_append_comm.trans (by rw [List.take_append_drop])).trans h.2.1
  · intro p hp
    have ok : (turns (Wheel.rim 11)).all (fun p =>
        (turns (Wheel.rim 11)).contains (Index p.1,Index p.2)) = true := by decide +kernel
    exact h.2.2 _ (List.contains_iff_mem.mp (List.all_eq_true.mp ok p hp))

theorem classified {k} (h : Arranged t x v)
    (yes : reaches ((Wheel.rim 11).map (stamp t ∘ v)) k = true) :
    ∃ w, Arranged t x w ∧
      (((Wheel.rim 11).map (stamp t ∘ w)) ∈ simple11 ∨
       ((Wheel.rim 11).map (stamp t ∘ w)) ∈ deep11) := by
  induction k generalizing v with
  | zero =>
    exact ⟨v,h,by simpa [reaches,listed] using yes⟩
  | succ k ih =>
    rw [reaches,Bool.or_eq_true] at yes
    rcases yes with yes|yes
    · exact ⟨v,h,by simpa [listed] using yes⟩
    · rw [← roll_map] at yes
      exact ih h.rotate yes

end DFlat.Cartwheel
