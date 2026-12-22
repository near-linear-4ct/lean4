import MiddleGrouped
import NineSafe
import DFlat.Cartwheel.TenBlocks
import DFlat.Cartwheel.MinorFan

namespace DFlat.Cartwheel.Tree
open Plane Rules Rules.Rotation Structure Wheel

abbrev Price := List Nat → Nat → List Flow.Charge

def accounts (ip op : Price) (w : List Nat) : Ledger :=
  (rim w.length).map fun i => (compileRow (ip w i),payment (op w i))

def PricesCorrect (ip op : Price) : Prop :=
  ∀ {n e f : Nat} {G : Plane.Rotation n e f} (t : G.Triangulated)
    {x : Fin (n+1)} {F : Nat → Fin (n+1)} {w : List Nat} {i : Nat},
    (w.length = 7 ∨ w.length = 8) → t.graph.degree x = w.length → F 0 = x →
    (rim w.length).map (stamp t ∘ F) = w →
    (∀ p ∈ Fan.triangles w, Turn G (F p.1) (F p.2.1) (F p.2.2)) →
    (∀ y, t.graph.Ext x 2 y → 5 ≤ t.graph.degree y) → i ∈ rim w.length →
    phi t (F i) x ≤ (Flow.score (fun j => max 5 (stamp t (F j))) (ip w i) : Int) ∧
    (Flow.score (fun j => max 5 (stamp t (F j))) (op w i) : Int) ≤ phi t x (F i)

def Relevant {n e f : Nat} {G : Plane.Rotation n e f}
    (t : G.Triangulated) (x : Fin (n+1)) :=
  0 < t.graph.finalCharge (phi t) x ∨
    (0 ≤ t.graph.finalCharge (phi t) x ∧ ∀ y ∈ t.graph.nb x, t.graph.degree y ≤ 6)

def Impossible (w : List Nat) :=
  ∀ (n e f d : Nat) {G : Plane.Rotation n e f} (t : G.Triangulated) {x : Fin (n+1)}
    {v : Nat → Fin (n+1)}, (d=7 ∨ d=8) → t.graph.degree x = d → Numbering t x d v →
    (rim d).map (stamp t ∘ v) = w → Relevant t x → found G (t.graph.Ball x 2)

variable {w : List Nat} {ip op : Price}

theorem excludeNet {cs : Clauses} (correct : PricesCorrect ip op) (safe : Safe w cs)
    (proof : Valid (accounts ip op w) (target w) cs 0) : Impossible w := by
  intro n e f d G t x v hd deg numbering word rel
  apply Classical.byContradiction
  intro no
  obtain ⟨root,perm,spin⟩ := numbering
  have low (i) (hi : i ∈ rim d) : 5 ≤ t.graph.degree (v i) :=
    neighbor_min t no _ ((t.adjacency x _).mp (perm.mem_iff.mp (List.mem_map_of_mem hi)))
  obtain ⟨F,agree,angles⟩ := Minor.extend t hd deg root perm spin low word
  have len : w.length = d := by rw [← word,List.length_map,rim,List.length_range']
  have same (i) (hi : i ∈ rim d) : F i = v i := by
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
    exact agree _ (by omega)
  have letters : (rim w.length).map (stamp t ∘ F) = w := by
    rw [len,← word]
    apply List.map_congr_left
    intro j hj
    simp [same _ hj]
  have center := (agree 0 (Nat.zero_le _)).trans root
  let values := fun j => max 5 (stamp t (F j))
  have alive : Conclusions values cs := safe t (deg.trans len.symm) center letters angles no
  have lo : ∀ j, 5 ≤ values j := fun j => Nat.le_max_left _ _
  have hi : ∀ j, values j ≤ 9 := by intro j; unfold values stamp; omega
  obtain ⟨s,valid,bound⟩ := proof values lo hi (by simp [obey]) alive
  have good (i) (m : i ∈ rim d) :
      phi t (v i) x ≤ (Flow.score values (ip w i) : Int) ∧
      (Flow.score values (op w i) : Int) ≤ phi t x (v i) := by
    have h := correct t (by omega : w.length=7 ∨ w.length=8) (deg.trans len.symm)
      center letters angles (ext_min t no) (show i ∈ rim w.length by rwa [len])
    rw [same _ m] at h
    exact h
  have ub := net_le (xs:=rim d) (fun i => phi t (v i) x) (fun i => phi t x (v i))
    (ip w) (op w) lo hi valid (fun i m => (good i m).1)
    (fun i _ => lemma7_2_bound t _ _ no) (fun i m => (good i m).2)
  unfold Relevant at rel
  rw [cyclic_charge perm] at rel
  have size : (rim d).length = d := by simp [rim]
  rw [size] at rel
  rw [accounts,target,len] at bound
  rcases rel with p|⟨p,l⟩
  · split at bound <;> omega
  have small : w.all (· ≤ 6) = true := by
    rw [List.all_eq_true]
    intro a ma
    rw [← word] at ma
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp ma
    have k := l _ (perm.mem_iff.mp (List.mem_map_of_mem m))
    exact decide_eq_true (Nat.le_trans (Nat.min_le_left _ _) k)
  rw [ite_eq_left small] at bound
  omega

theorem netPack {ws : List (List Nat)} {cs : List Clauses}
    (correct : PricesCorrect ip op)
    (safe : cs.length = ws.length ∧ ∀ p ∈ ws.zip cs, Safe p.1 p.2)
    (cert : Complete (accounts ip op) (ws.zip cs)) :
    ∀ w ∈ ws, Impossible w := by
  intro w m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  have len : j < (ws.zip cs).length := by simp [safe.1,hj]
  have hm := List.getElem_mem (l:=ws.zip cs) len
  have h := excludeNet correct (safe.2 _ hm) (cert _ hm)
  simpa only [List.getElem_zip] using h

theorem netCons {ws : List (List Nat)} {ps : List (List (List Nat))}
    (a : ∀ w ∈ ws, Impossible w) (b : ∀ w ∈ ps.flatten, Impossible w) :
    ∀ w ∈ (ws::ps).flatten, Impossible w := by
  intro w h
  exact (List.mem_append.mp h).elim (a w) (b w)

theorem netNil : ∀ w ∈ ([] : List (List (List Nat))).flatten, Impossible w := by simp

end DFlat.Cartwheel.Tree
