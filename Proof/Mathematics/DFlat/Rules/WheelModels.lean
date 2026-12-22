import DFlat.Rules.Wheel

namespace DFlat.Rules.Wheel
open Plane Rotation Charge
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x u y : Fin (n+1)} {d : Nat}

def rim (d : Nat) := List.range' 1 d

private theorem rim_mem {i : Nat} : i ∈ rim d ↔ 0 < i ∧ i ≤ d := by
  simp only [rim,List.mem_range']
  constructor
  · rintro ⟨j,h,eq⟩
    omega
  · intro h
    exact ⟨i-1,by omega,by omega⟩

theorem placed (t : G.Triangulated) (hu : t.graph.degree u = d) (hd : d=5 ∨ d=6) :
    ∃ v : Nat → Fin (n+1), v 0 = u ∧ ((rim d).map v).Perm (t.graph.nb u) ∧
      ∀ p ∈ turns (rim d), Turn G u (v p.1) (v p.2) := by
  have e : ∃ y, G.H u y := by
    change (t.graph.nb u).length = d at hu
    cases h : t.graph.nb u with
    | nil => simp [h] at hu; omega
    | cons y ys => exact ⟨y,(t.adjacency _ _).mp (by simp [h])⟩
  obtain ⟨y,hy⟩ := e
  let known := fun i : Nat => decide (i ≤ 1)
  let v := fun i : Nat => if i=0 then u else y
  have nd : (rim d).Nodup := by rcases hd with rfl|rfl <;> decide
  have len : (rim d).length = t.graph.degree u := by simp [rim,hu]
  have gap : ((turns (rim d)).filter fun p => known p.1 && !(known p.2)).length ≤ 1 := by
    unfold known; rcases hd with rfl|rfl <;> decide
  have next : ∀ p ∈ turns (rim d), known p.1 = true → known p.2 = true →
      Turn G u (v p.1) (v p.2) := by
    have no : ((turns (rim d)).all fun p => !(known p.1 && known p.2)) = true := by
      unfold known; rcases hd with rfl|rfl <;> decide
    intro p hp a b
    have := List.all_eq_true.mp no _ hp
    simp [a,b] at this
  have adj : ∀ i ∈ rim d, known i = true → G.H u (v i) := by
    intro i hi _
    have ne := Nat.ne_of_gt (rim_mem.mp hi).1
    simpa [v,ne] using hy
  obtain ⟨w,eq,perm,steps⟩ := expand t nd len ⟨1,rim_mem.mpr (by omega),rfl⟩ gap adj next
  exact ⟨w,eq _ (by rfl),perm,steps⟩

def signatures : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (signatures d).flatMap fun l => [5::l,6::l]

theorem mem_signatures {l : List Nat} (len : l.length = d)
    (bound : ∀ x ∈ l, x=5 ∨ x=6) : l ∈ signatures d := by
  subst d
  induction l with
  | nil => simp [signatures]
  | cons a l ih =>
    rw [List.length_cons,signatures]
    refine List.mem_flatMap.mpr ⟨l,ih (by grind),?_⟩
    rcases bound _ List.mem_cons_self with rfl|rfl <;> simp

def patterns (d : Nat) := ((signatures d).filter fun l => l.contains 5).map (d::·)

theorem one_wheel (base : t.graph.Near x 1 u) (hu : t.graph.degree u = d)
    (hd : d=5 ∨ d=6) (bound : ∀ z, t.graph.Near x 2 z → t.graph.degree z = 5 ∨ t.graph.degree z = 6)
    (five : ∃ y ∈ t.graph.nb u, t.graph.degree y = 5) :
    ∃ degs ∈ patterns d, ∃ v, Model t x v degs (fan 0 (rim d)) := by
  obtain ⟨v,hv,perm,spin⟩ := placed t hu hd
  let deg := t.graph.degree ∘ v
  have near (i) (hi : i ∈ rim d) : t.graph.Near x 2 (v i) :=
    .step base (perm.mem_iff.mp (List.mem_map_of_mem hi))
  have mem : (rim d).map deg ∈ signatures d := by
    apply mem_signatures (by simp [rim])
    intro z h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact bound _ (near i hi)
  obtain ⟨y,hy,dy⟩ := five
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hy)
  have f : 5 ∈ (rim d).map deg := List.mem_map.mpr ⟨i,hi,dy⟩
  refine ⟨d::(rim d).map deg,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨mem,List.contains_iff_mem.mpr f⟩,rfl⟩,v,?_,?_,?_⟩
  · intro j k h
    cases j with
    | zero => simpa [hv,hu] using h
    | succ j =>
      rw [List.getElem?_cons_succ,List.getElem?_map] at h
      obtain ⟨z,mem,eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨lt,atj⟩ := List.getElem?_eq_some_iff.mp mem
      have hz : z = j+1 := by rw [← atj]; simp [rim,Nat.add_comm]
      rw [hz] at eq; exact eq
  · intro j h
    by_cases eq : j=0
    · rw [eq,hv]; exact base.mono (by decide)
    · simp [rim] at h
      exact near _ (rim_mem.mpr (by omega))
  · exact fan_real t (by rw [hv]; exact spin)

def bridge : List Nat := [2,7,8,9,4,0]
def twins := fan 0 (rim 6) ++ fan 3 bridge

theorem two_wheels (h : ∀ z, t.graph.Near x 2 z → t.graph.degree z = 6) :
    ∃ w, Model t x w (List.replicate 10 6) twins := by
  obtain ⟨v,hv,perm,spin⟩ := placed t (h x (.self 2)) (.inr rfl)
  have one (i) (lo : 0 < i) (hi : i ≤ 6) : v i ∈ t.graph.nb x :=
    perm.mem_iff.mp (List.mem_map_of_mem (rim_mem.mpr ⟨lo,hi⟩))
  have first (i) (hi : i ≤ 6) : t.graph.Near x 1 (v i) := by
    by_cases e : i = 0
    · rw [e,hv]; exact .self _
    exact Graph.Near.one (one i (by omega) hi)
  have step₂ : Turn G (v 3) (v 0) (v 2) := by rw [hv]; exact (spin (2,3) (by decide)).rotate t
  have step₄ : Turn G (v 3) (v 4) (v 0) := by rw [hv]; exact ((spin (3,4) (by decide)).rotate t).rotate t
  let known := fun i : Nat => decide (i ≤ 6)
  have next : ∀ p ∈ turns bridge, known p.1 = true → known p.2 = true →
      Turn G (v 3) (v p.1) (v p.2) := by
    intro p hp a b
    have cells : ((turns bridge).all fun p => !(known p.1 && known p.2) ||
        p == (4,0) || p == (0,2)) = true := by unfold known; decide
    have := List.all_eq_true.mp cells _ hp
    simp [a,b] at this
    rcases this with rfl|rfl
    · exact step₄
    · exact step₂
  have adj : ∀ i ∈ bridge, known i = true → G.H (v 3) (v i) := by
    intro i hi k
    simp [bridge] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact step₂.again.choose_spec.edge
    · contradiction
    · contradiction
    · contradiction
    · exact step₄.edge
    · exact step₂.edge
  have size : bridge.length = t.graph.degree (v 3) :=
    (h _ ((first 3 (by decide)).mono (by decide))).symm
  obtain ⟨w,keep,pm,steps⟩ := expand t (by decide) size ⟨0,by decide,rfl⟩
    (by unfold known; decide) adj next
  have small (i) (hi : i ≤ 6) : w i = v i := keep _ (decide_eq_true hi)
  have near (i) (hi : i < 10) : t.graph.Near x 2 (w i) := by
    by_cases lo : i ≤ 6
    · rw [small _ lo]; exact (first _ lo).mono (by decide)
    have mem : i ∈ bridge := by simp [bridge]; omega
    exact .step (first _ (by decide : 3 ≤ 6)) (pm.mem_iff.mp (List.mem_map_of_mem mem))
  refine ⟨w,?_,fun i m => near i (by simpa using m),?_⟩
  · intro i d eq
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp eq
    rw [List.getElem_replicate] at eq
    simp at lt
    exact (h _ (near _ lt)).trans eq
  · intro p hp
    rcases List.mem_append.mp hp with left|right
    · refine fan_real t (i:=0) (r:=rim 6) (v:=w) ?_ p left
      intro q hq
      obtain ⟨l,r⟩ := List.of_mem_zip (show (q.1,q.2) ∈ _ from hq)
      have m : q.2 ∈ rim 6 := (List.mem_append.mp r).elim List.mem_of_mem_drop List.mem_of_mem_take
      rw [small _ (by decide : 0 ≤ 6),hv,small _ (rim_mem.mp l).2,small _ (rim_mem.mp m).2]
      exact spin q hq
    · refine fan_real t (i:=3) (r:=bridge) (v:=w) ?_ p right
      rw [small _ (by decide : 3 ≤ 6)]
      exact steps

end DFlat.Rules.Wheel
