import MiddlePacks
import DFlat.Flat.SingleChart
import SingleLink

namespace DFlat.Flat.Single
open Cartwheel Tree Rules Rules.Wheel Rules.Rotation Structure Plane Charge

variable {n e f d : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v F : Nat → Fin (n+1)} {l : List Nat}

private theorem pattern_at {i : Nat} (word : (rim d).map (t.graph.degree ∘ F) = l)
    (hi : 0 < i ∧ i ≤ d) : (l[i-1]?).getD 0 = t.graph.degree (F i) := by
  have lt : i-1 < (rim d).length := by simp [rim]; omega
  rw [← word,List.getElem?_map,List.getElem?_eq_getElem lt]
  simp [rim,Nat.add_sub_of_le hi.1]

private theorem realized (root : F 0 = x) (len : l.length = d) (deg : t.graph.degree x = d)
    (word : (rim d).map (t.graph.degree ∘ F) = l)
    (spin : ∀ p ∈ Fan.triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2))
    {b : Nat} (hit : Holds d b (t.graph.degree ∘ F)) : (State.mk l b).Realizes t x F := by
  refine ⟨root,len.trans deg.symm,?_,spin⟩
  intro i hi
  simp only [State.lo,State.hi,State.offset,len,Function.comp_apply]
  by_cases z : i=0
  · simp [z,root,deg]
  by_cases r : i ≤ d
  · simp [z,r,pattern_at word (show 0 < i ∧ i ≤ d by omega)]
  simp only [z,r,↓reduceIte]
  exact hit i (by omega) (by rw [← len]; exact hi)

/-- Only one chart is considered. There is no need to pick a canonical
rotation at later steps; Numbering handles that at the root. -/
theorem at_chart (t : G.Triangulated) (hd : d = 7 ∨ d = 8)
    (deg : t.graph.degree x = d) (cap : t.graph.capped x 2 8)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x)
    (high : ∃ u ∈ t.graph.nb x, 7 ≤ t.graph.degree u)
    (absent : ¬ found G (t.graph.Ball x 2))
    (numbered : Numbering t x d v) {ws : List (List Nat)} (all : Covered ws)
    (mem : (rim d).map (stamp t ∘ v) ∈ ws) :
    ∃ s ∈ states, ∃ F, s.Realizes t x F := by
  obtain ⟨root,perm,spin⟩ := numbered
  have allowed : eligible ((rim d).map (stamp t ∘ v)) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have bd := cap _ (.step (.self 1) (perm.mem_iff.mp (List.mem_map_of_mem hi)))
      exact decide_eq_true (Nat.le_trans (Nat.min_le_left _ _) bd)
    · obtain ⟨y,hy,dy⟩ := high
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hy)
      exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hi,
        decide_eq_true (show 7 ≤ stamp t (v i) by unfold stamp; omega)⟩
  generalize eq : (rim d).map (stamp t ∘ v) = w at mem allowed
  obtain ⟨cs,boxes,safe,solved,inside⟩ := all w mem allowed
  have low := ext_min t absent
  obtain ⟨F,cx,same,angles,range⟩ := chart hd deg root perm spin eq cap low
  have len : w.length = d := by rw [← eq,List.length_map,rim,List.length_range']
  have word : (rim w.length).map (stamp t ∘ F) = w := by
    rw [len,← eq]
    apply List.map_congr_left
    intro i hi
    rw [Function.comp_apply,same i hi]; rfl
  let values := t.graph.degree ∘ F
  have exactValues : (fun i => max 5 (stamp t (F i))) = values := by
    funext i; have := range i; unfold stamp values; simp only [Function.comp_apply]; omega
  have alive : Conclusions values cs := by
    rw [← exactValues]; exact safe t (deg.trans len.symm) cx word angles absent
  have lower : ∀ i, 5 ≤ values i := fun i => (range i).1
  have upper : ∀ i, values i ≤ 8 := fun i => (range i).2
  rcases solved values lower upper (seed_ok upper _) alive with ⟨s,ok,small⟩|⟨b,hb,hit⟩
  · let plus := fun i => phi t (v i) x
    let minus := fun i => phi t x (v i)
    have shape : w.length=7 ∨ w.length=8 := by omega
    have income (i) (hi : i ∈ rim d) :
        plus i ≤ (Flow.score values (Minor.income w i) : Int) := by
      rw [← exactValues]
      unfold plus
      rw [← same i hi]
      exact Minor.upper t shape (deg.trans len.symm) cx word angles low (by rwa [len])
    have bound (i) (hi : i ∈ rim d) : plus i ≤ 5 := lemma7_2_bound t _ _ absent
    have payment (i) (hi : i ∈ rim d) :
        (Flow.score values (Minor.payment w i) : Int) ≤ minus i := by
      rw [← exactValues]
      unfold minus
      rw [← same i hi]
      exact Minor.lower t shape (deg.trans len.symm) cx word angles low (by rwa [len])
    have le := net_le plus minus _ _ lower (fun i => Nat.le_trans (upper i) (by decide)) ok
      income bound payment
    have goal : ((rim d).map plus).sum - ((rim d).map minus).sum ≤ net s (ledger w) := by
      rw [ledger_eq,len]; exact le
    rw [cyclic_charge perm,rim,List.length_range'] at pos
    unfold plus minus rim at goal
    omega
  · have actual : (rim d).map (t.graph.degree ∘ F) = w := by
      rw [← word,len]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,stamp]
      exact (Nat.min_eq_left (Nat.le_trans (range i).2 (by decide))).symm
    rw [len] at hit
    exact ⟨_,inside b hb,F,realized cx len deg actual angles hit⟩

end DFlat.Flat.Single
