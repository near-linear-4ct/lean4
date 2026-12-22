import DFlat.Rules.SmallChargePay

/-! Summing the local packet inequalities around both sides of the hub. -/
namespace DFlat.Rules.SmallCharge
open Plane Rotation Classical
noncomputable section

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {u v : Fin (n+1)} {b : Bool}

private def late := rules.drop 13

private theorem late_targets : (late.all fun r => 7 ≤ (r.row 2).lo) = true := by decide +kernel

private theorem late_none (t : G.Triangulated) (small : Minor t v) :
    transfer late (fires t u v) = 0 := by
  have all : ∀ r ∈ late, ¬ fires t u v r := by
    rintro r h ⟨f,m⟩
    have high : 7 ≤ (r.row 2).lo := of_decide_eq_true (List.all_eq_true.mp late_targets _ h)
    have lo := m.low 2
    rw [m.target] at lo
    change (r.row 2).lo ≤ D t v at lo
    unfold Minor at small; omega
  generalize late = rs at *
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    unfold transfer at *
    simp only [List.map_cons,List.sum_cons,sent,ite_eq_right (all r List.mem_cons_self),Nat.zero_add]
    exact h

private theorem decompose (t : G.Triangulated) (u v : Fin (n+1)) :
    phi t u v = 2 * fee (fires t u v rule001) +
      nearPay t u false v + nearPay t u true v + farPay t u false v + farPay t u true v +
      (transfer late (fires t u v) : Int) := by
  have listEq : rules =
      [rule001,rule002_1,rule002_2,rule003_1,rule003_2,rule004_1,rule004_2,
       rule005_1,rule005_2,rule006_1,rule006_2,rule007_1,rule007_2] ++ late := rfl
  have one (r : Rule) (h : r.amount = 1) : (sent (fires t u v) r : Int) = fee (fires t u v r) := by
    unfold sent fee
    split <;> simp [h]
  have initial : (sent (fires t u v) rule001 : Int) = 2 * fee (fires t u v rule001) := by
    unfold sent fee
    split <;> simp [rule001]
  change (transfer rules (fires t u v) : Int) = _
  unfold transfer
  rw [listEq]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.natCast_add,Int.natCast_zero,initial,one rule002_1 rfl,one rule002_2 rfl,one rule003_1 rfl,
    one rule003_2 rfl,one rule004_1 rfl,one rule004_2 rfl,one rule005_1 rfl,one rule005_2 rfl,
    one rule006_1 rfl,one rule006_2 rfl,one rule007_1 rfl,one rule007_2 rfl,
    nearPay,farPay,two,three,four,five,six,seven,↓reduceIte,Bool.false_eq_true]
  omega

private theorem major {r : Rule} (hi : 7 ≤ (r.row 2).lo) (d : Minor t v) :
    fee (fires t u v r) = 0 := by
  apply ite_eq_right
  rintro ⟨F,m⟩
  have h := m.low 2
  rw [m.target] at h
  change (r.row 2).lo ≤ D t v at h
  unfold Minor at d
  omega

theorem intake (u : Fin (n+1)) (d : Minor t v) :
    phi t u v ≤ incoming t v false u + incoming t v true u := by
  have eq : fee (fires t u v rule001) ≤ fee (D t u = 5) := by
    have imp : fires t u v rule001 → D t u = 5 := by
      rintro ⟨F,m⟩
      rw [← m.source]
      exact m.exact 1 5 rfl rfl (by decide)
    unfold fee; split <;> split <;> grind
  rw [decompose,late_none t d]
  unfold nearPay farPay incoming
  rw [major (r:=two false) (by decide) d,major (r:=two true) (by decide) d,
    major (r:=six false) (by decide) d,major (r:=six true) (by decide) d,
    major (r:=seven false) (by decide) d,major (r:=seven true) (by decide) d]
  omega

theorem output (h : Clear t v) (adj : G.H v u) :
    2 * fee (D t v = 5) + nearPay t v false u + nearPay t v true u +
      farPay t v false u + farPay t v true u ≤ phi t v u := by
  have le : fee (D t v = 5) ≤ fee (fires t v u rule001) := by
    have imp := fun dv => one dv (h.low _ adj) adj
    unfold fee; split <;> split <;> grind
  rw [decompose]
  omega

private theorem permutation {α : Type} {l l' : List α} (p : l.Perm l') (f : α → Int) :
    (l.map f).sum = (l'.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

private theorem add {α : Type} (l : List α) (p q : α → Int) :
    (l.map (fun x => p x + q x)).sum = (l.map p).sum + (l.map q).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,
                       List.map_cons,List.sum_cons]; omega

private theorem mono {α : Type} (l : List α) (p q : α → Int) (le : ∀ x ∈ l, p x ≤ q x) :
    (l.map p).sum ≤ (l.map q).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    exact Int.add_le_add (le a List.mem_cons_self) (ih (fun _ h => le _ (List.mem_cons_of_mem _ h)))

private theorem as_neighbors (t : G.Triangulated) (v : Fin (n+1)) (p : Fin (n+1) → Int) :
    ((List.finRange (n+1)).map (fun u => if u ∈ t.graph.nb v then p u else 0)).sum =
      ((t.graph.nb v).map p).sum := by
  have eq (l : List (Fin (n+1))) :
      (l.map (fun u => if u ∈ t.graph.nb v then p u else 0)).sum =
      ((l.filter fun u => decide (u ∈ t.graph.nb v)).map p).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,ih]
      by_cases h : a ∈ t.graph.nb v <;> simp only [List.filter_cons,decide_eq_true_eq,h,↓reduceIte,List.map_cons,List.sum_cons,Int.zero_add]
  rw [eq]
  apply permutation
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).sublist List.filter_sublist) (t.graph.simple _)).mpr
  intro u; simp

private theorem next_perm (t : G.Triangulated) (v : Fin (n+1)) (b : Bool) :
    ∃ S : Fin (n+1) → Fin (n+1), (∀ u ∈ t.graph.nb v, Dir G b v u (S u)) ∧
      ((t.graph.nb v).map S).Perm (t.graph.nb v) := by
  have step (u) (h : u ∈ t.graph.nb v) : ∃ w, Dir G b v u w := by
    obtain ⟨a,ha,hu⟩ := (t.adjacency _ _).mp h
    cases b
    · exact ⟨_,a,ha,hu,rfl⟩
    · obtain ⟨p,rfl⟩ := G.surjective a
      exact ⟨_,rev p,(G.follows p).symm.trans ha,rfl,by rw [rev_rev]; exact hu⟩
  let S := fun u => if h : u ∈ t.graph.nb v then (step u h).choose else u
  have ok (u) (h : u ∈ t.graph.nb v) : Dir G b v u (S u) := by
    rw [show S u = (step u h).choose by unfold S; rw [dite_eq_left h]]
    exact (step u h).choose_spec
  have nd : ((t.graph.nb v).map S).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (t.graph.simple v)
    intro a c ha hc ne eq
    have e := ok a ha
    rw [eq] at e
    exact ne (e.prev t (ok c hc))
  have sub : (t.graph.nb v).map S ⊆ t.graph.nb v := by
    intro w hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (t.adjacency _ _).mpr (ok a ha).last
  refine ⟨S,ok,(List.perm_ext_iff_of_nodup nd (t.graph.simple v)).mpr ?_⟩
  intro a
  refine ⟨fun h => sub h,?_⟩
  intro ha
  apply Classical.byContradiction
  intro miss
  have le := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (l₂:=t.graph.nb v)
    (by intro z hz; rcases List.mem_cons.mp hz with rfl|h
        · exact ha
        · exact sub h)
  simp at le
  omega

private def sum (t : G.Triangulated) (v : Fin (n+1)) (p : Fin (n+1) → Int) :=
  ((t.graph.nb v).map p).sum

theorem balance (h : Clear t v) (dv : Minor t v) (b : Bool) :
    sum t v (incoming t v b) ≤ sum t v (nearPay t v b) + sum t v (farPay t v b) := by
  obtain ⟨S,step,perm⟩ := next_perm t v b
  have rotate (f : Fin (n+1) → Int) : sum t v (fun u => f (S u)) = sum t v f := by
    simpa only [List.map_map,Function.comp_def,sum] using permutation perm f
  have le : sum t v (incoming t v b) ≤ sum t v (fun u =>
      nearPay t v b (S u) + farPay t v b (S (S u))) := by
    apply mono
    intro u hu
    exact pointwise h dv (step u hu) (step _ ((t.adjacency _ _).mpr (step u hu).last))
  apply Int.le_trans le
  have eq := rotate (fun u => nearPay t v b u + farPay t v b (S u))
  rw [eq]
  have add' : sum t v (fun u => nearPay t v b u + farPay t v b (S u)) =
      sum t v (nearPay t v b) + sum t v (fun u => farPay t v b (S u)) := add _ _ _
  rw [add',rotate]
  exact Int.le_refl _

theorem nonpositive (h : Clear t v) (d : Minor t v) :
    t.graph.finalCharge (phi t) v ≤ 0 := by
  have route : (fun u => t.graph.sent (phi t) u v) =
      (fun u => if u ∈ t.graph.nb v then phi t u v else 0) := by
    funext u
    have iff' : v ∈ t.graph.nb u ↔ u ∈ t.graph.nb v := ⟨t.graph.sym,t.graph.sym⟩
    simp [Charge.Graph.sent,iff']
  rw [Charge.Graph.finalCharge,route,as_neighbors]
  have out : (fun u => t.graph.sent (phi t) v u) =
      (fun u => if u ∈ t.graph.nb v then phi t v u else 0) := rfl
  rw [out,as_neighbors]
  have a := mono (t.graph.nb v) (fun u => phi t u v)
    (fun u => incoming t v false u + incoming t v true u) (fun u _ => intake u d)
  have b := mono (t.graph.nb v)
    (fun u => 2 * fee (D t v = 5) + nearPay t v false u + nearPay t v true u +
      farPay t v false u + farPay t v true u)
    (phi t v) (fun u hu => output h ((t.adjacency _ _).mp hu))
  rw [add] at a
  rw [add,add,add,add] at b
  have init : ((t.graph.nb v).map (fun _ => 2 * fee (D t v = 5))).sum =
      10 * (6 - (t.graph.degree v : Int)) := by
    rw [List.map_const',List.sum_replicate_int]
    change (D t v : Int) * _ = 10 * (6 - (D t v : Int))
    rcases d with d|d <;> rw [d] <;> simp [fee]
  have left := balance h d false
  have right := balance h d true
  unfold sum at left right
  rw [init] at b
  omega
end
end DFlat.Rules.SmallCharge
