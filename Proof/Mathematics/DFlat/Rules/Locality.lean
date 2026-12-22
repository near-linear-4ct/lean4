import DFlat.Rules.Transfer

/-! Lemma 6.4 with the local data made explicit. An extended ball
retains the ambient facial corners and the degrees truncated at nine.
The original degree of the center is used in the initial charge. -/
namespace DFlat.Rules
open Plane Rotation

namespace Locality

def close (r : Rule) (s i : Nat) :=
  i == s || (r.row s).ns.contains i ||
    (r.row s).ns.any (fun j => j != 0 && (r.row j).hi != 0 && (r.row j).hi ≤ 8 &&
      (r.row j).ns.contains i)

def bounded (r : Rule) :=
  (List.range' 1 r.rows.length).all fun i =>
    let z := r.row i
    ((0 < z.lo && z.lo ≤ 8) && z.hi ≤ 8) &&
      (z.ns.all (fun j => j ≤ r.rows.length)) && close r 1 i && close r 2 i

theorem all : rules.all bounded = true := by decide +kernel

variable {n e f : Nat} {M : Plane.Rotation n e f} {r : Rule} {i j : Nat}

private theorem row_valid (h : r.row i ≠ ⟨0,0,[]⟩) : i ∈ List.range' 1 r.rows.length := by
  by_cases z : i = 0
  · simp [Rule.row,z] at h
  by_cases t : i-1 < r.rows.length
  · exact List.mem_range'.mpr ⟨i-1,t,by omega⟩
  · simp [Rule.row,z,List.getElem?_eq_none (Nat.le_of_not_lt t)] at h

private theorem row_info (hr : r ∈ rules) (hi : i ∈ List.range' 1 r.rows.length) :
    (0 < (r.row i).lo ∧ (r.row i).lo ≤ 8) ∧ (r.row i).hi ≤ 8 ∧
    (∀ j ∈ (r.row i).ns, j ≤ r.rows.length) ∧
    close r 1 i = true ∧ close r 2 i = true := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp all _ hr) i hi
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using t

private theorem neighbor (hr : r ∈ rules) (hj : j ≠ 0) (m : j ∈ (r.row i).ns) :
    i ∈ List.range' 1 r.rows.length ∧ j ∈ List.range' 1 r.rows.length := by
  have h := row_valid (r:=r) (i:=i) (by intro eq; simp [eq] at m)
  have := (row_info hr h).2.2.1 _ m
  exact ⟨h,List.mem_range'.mpr ⟨j-1,by omega,by omega⟩⟩

private theorem both {ns : List Nat} (h : after j ns ≠ 0) :
    j ∈ ns ∧ after j ns ∈ ns := by
  induction ns with
  | nil => simp [after] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [after] at h
    | cons b bs =>
      rw [after] at h ⊢
      by_cases e : a = j
      · simp [e]
      · rw [ite_eq_right e] at h ⊢
        obtain ⟨l,r⟩ := ih h
        exact ⟨.tail _ l,.tail _ r⟩

private theorem spin_mem {b} (h : r.spin b i j ≠ 0) :
    j ∈ (r.row i).ns ∧ r.spin b i j ∈ (r.row i).ns := by
  let xs := if b then (r.row i).ns.reverse else (r.row i).ns
  have sub : xs ++ xs.take 1 ⊆ (r.row i).ns := by
    intro x hx
    have m : x ∈ xs := (List.mem_append.mp hx).elim id List.mem_of_mem_take
    cases b <;> simpa [xs] using m
  exact ⟨sub (both (ns:=xs ++ xs.take 1) h).1,sub (both (ns:=xs ++ xs.take 1) h).2⟩

variable {t : M.Triangulated} {u v : Fin (n+1)} {F : Nat → Fin (n+1)}

private theorem near (m : Match (frame t) u v r F) (s : Nat)
    (hi : i ∈ List.range' 1 r.rows.length) (h : close r s i = true) :
    t.graph.Ext (F s) 2 (F i) := by
  have ne : i ≠ 0 := by obtain ⟨_,_,h⟩ := List.mem_range'.mp hi; omega
  simp only [close,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,List.any_eq_true,
    Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  rcases h with (rfl|e)|⟨j,js,⟨⟨nj,pos⟩,cap⟩,ij⟩
  · exact .self _
  · exact .step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr (m.edge _ _ ne e))
  · have le : t.graph.degree (F j) ≤ 8 :=
      Nat.le_trans ((m.degree _).2.resolve_left pos) cap
    exact .step (.step (.self 0) (.inl rfl) ((t.adjacency _ _).mpr (m.edge _ _ nj js)))
      (.inr le) ((t.adjacency _ _).mpr (m.edge _ _ ne ij))

theorem image (hr : r ∈ rules) (m : Match (frame t) u v r F)
    (hi : i ∈ List.range' 1 r.rows.length) :
    t.graph.Ext u 2 (F i) ∧ t.graph.Ext v 2 (F i) := by
  have e := (row_info hr hi).2.2.2
  exact ⟨m.source ▸ near m 1 hi e.1,m.target ▸ near m 2 hi e.2⟩
noncomputable def view (t : M.Triangulated) (x : Fin (n+1)) : Frame (Fin (n+1)) := by
  classical
  let B := t.graph.Ext x 2
  exact {
    degree := fun u => if B u then min (t.graph.degree u) 9 else 0
    adj := fun u v => B u ∧ B v ∧ M.H u v
    turn := fun u v w => B u ∧ B v ∧ B w ∧ Turn M u v w
    next := fun a b => Turn.next t a.2.2.2 b.2.2.2
    prev := fun a b => Turn.prev t a.2.2.2 b.2.2.2
  }

private theorem clipped {x} (h : t.graph.Ext x 2 (F i)) (hr : r ∈ rules)
    (hi : i ∈ List.range' 1 r.rows.length) :
    (r.row i).allows ((view t x).degree (F i)) ↔ (r.row i).allows ((frame t).degree (F i)) := by
  have info := row_info hr hi
  simp only [view,h,ite_true,Row.allows,frame]
  omega

theorem match_iff {x} (atEnd : x = u ∨ x = v) (hr : r ∈ rules) :
    Match (view t x) u v r F ↔ Match (frame t) u v r F := by
  constructor
  · intro m
    have seen (i) (hi : i ∈ List.range' 1 r.rows.length) : t.graph.Ext x 2 (F i) := by
      apply Classical.byContradiction
      intro no
      have le := (m.degree i).1
      simp only [view,no,ite_false] at le
      exact Nat.not_le_of_lt (row_info hr hi).1.1 le
    refine ⟨m.source,m.target,?_,fun i j ne h => (m.edge i j ne h).2.2,?_⟩
    · intro i
      by_cases h : r.row i = ⟨0,0,[]⟩
      · simp [h,Row.allows]
      have hi := row_valid h
      exact (clipped (seen i hi) hr hi).mp (m.degree i)
    · intro b i j a c
      cases b
      · exact (m.face false i j a c).2.2.2
      · exact (m.face true i j a c).2.2.2
  · intro m
    have seen (i) (hi : i ∈ List.range' 1 r.rows.length) : t.graph.Ext x 2 (F i) := by
      have p := image hr m hi
      rcases atEnd with rfl|rfl
      · exact p.1
      · exact p.2
    refine ⟨m.source,m.target,?_,?_,?_⟩
    · intro i
      by_cases h : r.row i = ⟨0,0,[]⟩
      · simp [h,Row.allows]
      have hi := row_valid h
      exact (clipped (seen i hi) hr hi).mpr (m.degree i)
    · intro i j ne a
      have p := neighbor hr ne a
      exact ⟨seen i p.1,seen j p.2,m.edge i j ne a⟩
    · intro b i j nj ns
      obtain ⟨a,c⟩ := spin_mem ns
      have p := neighbor hr nj a
      have hi := seen i p.1
      have hj := seen j p.2
      have hk := seen _ (neighbor hr ns c).2
      cases b
      · exact ⟨hi,hj,hk,m.face false i j nj ns⟩
      · exact ⟨hi,hk,hj,m.face true i j nj ns⟩

noncomputable def localTransfer (t : M.Triangulated) (x u v : Fin (n+1)) : Int :=
  transfer rules (Applies (view t x) u v)

theorem amounts (t : M.Triangulated) {x u v} (atEnd : x = u ∨ x = v) :
    localTransfer t x u v = phi t u v := by
  unfold localTransfer phi transfer
  congr 2
  apply List.map_congr_left
  intro r hr
  have h : Applies (view t x) u v r ↔ Applies (frame t) u v r :=
    exists_congr fun _ => match_iff atEnd hr
  by_cases yes : Applies (view t x) u v r
  · exact (ite_eq_left yes).trans (ite_eq_left (h.mp yes)).symm
  · exact (ite_eq_right yes).trans (ite_eq_right (mt h.mpr yes)).symm

/-- Lemma 6.4. No charge computation outside the extended two-ball
occurs on the right-hand side. Center degree is retained exactly. -/
theorem charge (t : M.Triangulated) (x) :
    t.graph.finalCharge (phi t) x = t.graph.finalCharge (localTransfer t x) x := by
  unfold Charge.Graph.finalCharge
  have a (y) : t.graph.sent (phi t) y x = t.graph.sent (localTransfer t x) y x := by
    unfold Charge.Graph.sent
    rw [amounts t (.inr rfl)]
  have b (y) : t.graph.sent (phi t) x y = t.graph.sent (localTransfer t x) x y := by
    unfold Charge.Graph.sent
    rw [amounts t (.inl rfl)]
  simp only [a,b]

end Locality
end DFlat.Rules
