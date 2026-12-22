import Grouped
import NineSafe
import DFlat.Cartwheel.TenPieces

namespace DFlat.Cartwheel.Tree
open Plane Rules Rules.Rotation Structure Wheel

variable {n e f d : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v : Nat → Fin (n+1)} {w : List Nat}

private theorem turns_checked (hd : d = 9 ∨ d = 10) (i : Nat) (hi : i ∈ rim d) :
    (Fan.prev d i,i) ∈ turns (rim d) ∧ (i,Fan.succ d i) ∈ turns (rim d) ∧
    Fan.prev d i ∈ rim d ∧ Fan.succ d i ∈ rim d := by
  have q : (rim d).all (fun i => (turns (rim d)).contains (Fan.prev d i,i) &&
      ((turns (rim d)).contains (i,Fan.succ d i) &&
       ((rim d).contains (Fan.prev d i) && (rim d).contains (Fan.succ d i)))) = true := by
    rcases hd with rfl|rfl <;> decide +kernel
  simpa only [Bool.and_eq_true,List.contains_iff_mem] using List.all_eq_true.mp q i hi

theorem at_letter {i : Nat} (eq : (rim d).map (stamp t ∘ v) = w) (m : i ∈ rim d) :
    letter w i = stamp t (v i) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp m
  rw [← eq,letter,List.getElem?_map]
  simp [Wheel.rim,List.getElem?_range' (step:=1) hj]

private theorem sum_le {s : Nat} {l : List Nat} {amount : Nat → Int}
    (good : ∀ i ∈ l, amount i ≤ (localCap w i : Int) ∧
      amount i ≤ (sum s (compileRow (Flow.flow w i)) : Int)) :
    (l.map amount).sum ≤ (upperTotal s (l.map (row w)) : Int) := by
  induction l with
  | nil => simp [upperTotal]
  | cons a l ih =>
    have ⟨l₁,l₂⟩ := good a (.head _)
    have u := ih (fun i hi => good i (.tail _ hi))
    simp only [List.map_cons,List.sum_cons,row,upperTotal,Int.natCast_add]
    apply Int.add_le_add _ u
    rw [Nat.min_def]
    split <;> assumption

def Excluded (w : List Nat) : Prop :=
  ∀ (n e f d : Nat) {G : Plane.Rotation n e f} (t : G.Triangulated) {x : Fin (n+1)}
    {v : Nat → Fin (n+1)}, (d = 9 ∨ d = 10) → t.graph.degree x = d → v 0 = x →
    ((rim d).map v).Perm (t.graph.nb x) →
    (∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2)) →
    (rim d).map (stamp t ∘ v) = w →
    0 ≤ t.graph.finalCharge (phi t) x → found G (t.graph.Ball x 2)

theorem excluded {cs : Clauses} (safe : Safe w cs) {code : Nat}
    (certificate : passes w cs code = true) : Excluded w := by
  intro n e f d G t x v hd deg root perm spin word pos
  apply Classical.byContradiction
  intro no
  have large : 9 ≤ t.graph.degree x := by omega
  have low (i) (hi : i ∈ rim d) : 5 ≤ t.graph.degree (v i) :=
    neighbor_min t no _ ((t.adjacency x _).mp (perm.mem_iff.mp (List.mem_map_of_mem hi)))
  obtain ⟨F,agree,angles⟩ := Fan.extend t hd deg root perm spin low word
  have len : w.length = d := by rw [← word,List.length_map,rim,List.length_range']
  have same (i) (hi : i ∈ rim d) : F i = v i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    exact agree _ (by omega)
  have map : (rim w.length).map (stamp t ∘ F) = w := by
    rw [len,← word]
    apply List.map_congr_left
    intro j hj
    simp [same _ hj]
  have center := (agree 0 (Nat.zero_le _)).trans root
  let values := fun j => max 5 (stamp t (F j))
  have alive : Conclusions values cs :=
    safe t (deg.trans len.symm) center map angles no
  unfold passes at certificate
  obtain ⟨stop,z⟩ := Option.isSome_iff_exists.mp certificate
  obtain ⟨s,valid,bound⟩ := run_sound (f:=values)
    (fun j => Nat.le_max_left _ _) (fun j => by unfold values stamp; omega)
    (by simp [obey]) alive z
  have good (i) (m : i ∈ rim d) :
      phi t (v i) x ≤ (localCap w i : Int) ∧
      phi t (v i) x ≤ (sum s (compileRow (Flow.flow w i)) : Int) := by
    constructor
    · have ⟨L,R,A,B⟩ := turns_checked hd i m
      rw [localCap,len,at_letter word A,at_letter word m,at_letter word B]
      exact bounded_at t large no _ _ _ (spin _ L) (spin _ R)
    · have b : i ≤ w.length := by
        obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp m
        omega
      have h := Flow.estimate_max t (by rw [center];exact large) map angles b
      rw [same _ m,center] at h
      exact Int.le_trans h (Int.ofNat_le.mpr (upper valid _))
  have total := sum_le (amount:=fun i => phi t (v i) x) good
  have outgoing : ((rim d).map (fun i => phi t x (v i))).sum = 0 := by
    have aux (l : List Nat) : (l.map (fun i => phi t x (v i))).sum = 0 := by
      induction l with
      | nil => simp
      | cons y ys ih => rw [List.map_cons,List.sum_cons,ih,no_send t large,Int.zero_add]
    exact aux _
  rw [cyclic_charge perm,outgoing] at pos
  have size : (rim d).length = d := by simp [rim]
  rw [size] at pos
  rw [table,len] at bound
  omega

theorem pack {ws : List (List Nat)} {cs : List Clauses}
    (safe : cs.length = ws.length ∧ ∀ p ∈ ws.zip cs, Safe p.1 p.2)
    (cert : Certified (ws.zip cs)) :
    ∀ w ∈ ws, Excluded w := by
  intro w m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  have len : j < (ws.zip cs).length := by simp [safe.1,hj]
  have hm := List.getElem_mem (l:=ws.zip cs) len
  obtain ⟨z,ok⟩ := cert _ hm
  have h := excluded (safe.2 _ hm) ok
  simpa only [List.getElem_zip] using h

theorem packCons {ws : List (List Nat)} {ps : List (List (List Nat))}
    (a : ∀ w ∈ ws, Excluded w) (b : ∀ w ∈ ps.flatten, Excluded w) :
    ∀ w ∈ (ws::ps).flatten, Excluded w := by
  intro w h
  exact (List.mem_append.mp h).elim (a w) (b w)

theorem packNil : ∀ w ∈ ([] : List (List (List Nat))).flatten, Excluded w := by simp
end DFlat.Cartwheel.Tree
