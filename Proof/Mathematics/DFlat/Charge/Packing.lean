import DFlat.Charge.Accounting

/-! The extraction in §6.3 with explicit constants. This proves the
counting implication of Theorem 6.5. Costs of data structures on a word
RAM are separate from the existence statements here. -/

namespace DFlat.Charge.Graph
open Classical
noncomputable section
variable {n : Nat} (G : Graph n)

private def remaining (x : Fin n) (k : Nat) (l : List (Fin n)) :=
  l.filter fun y => decide (¬G.Ext x (2*k+1) y)

/-- The actual selection rule of §6.3, removing the extended ball. -/
def greedy (G : Graph n) (k : Nat) (s : List (Fin n)) : List (Fin n) :=
  match s with
  | [] => []
  | x::l => x :: G.greedy k (G.remaining x k l)
termination_by s.length
decreasing_by
  have := List.length_filter_le (fun y => decide (¬G.Ext x (2*k+1) y)) l
  exact Nat.lt_succ_of_le this

def apart (A B : Fin n → Prop) : Prop :=
  ∀ x y, A x → B y → x ≠ y ∧ y ∉ G.nb x

theorem apart_sym {A B : Fin n → Prop} (h : G.apart A B) : G.apart B A := by
  intro y x hy hx
  have p := h x y hx hy
  exact ⟨Ne.symm p.1,fun e => p.2 (G.sym e)⟩

variable {G}
theorem greedy_pack (tr : G.LocalTriangles) (k D : Nat) (s : List (Fin n))
    (nd : s.Nodup) (bound : ∀ x ∈ s, G.degree x ≤ D) :
    G.greedy k s ⊆ s ∧
    (G.greedy k s).Pairwise (fun x y => G.apart (G.Ball x k) (G.Ball y k)) ∧
    s.length ≤ 5^(2*k+1) * D * (G.greedy k s).length := by
  induction s using (greedy.induct G k) with
  | case1 => simp [greedy]
  | case2 x l ih =>
    let rest := l.filter fun y => decide (¬G.Ext x (2*k+1) y)
    have sub : rest ⊆ x::l := fun _ h => .tail _ (List.mem_filter.mp h).1
    have nr : rest.Nodup := List.filter_sublist.nodup (List.nodup_cons.mp nd).2
    obtain ⟨incl,sep,card⟩ := ih nr (fun u hu => bound u (sub hu))
    rw [greedy]
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,sep⟩, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact .head _
      · exact sub (incl h)
    · intro y hy z t a b
      have miss : ¬G.Ext x (2*k+1) y := of_decide_eq_true (List.mem_filter.mp (incl hy)).2
      exact ⟨fun h => miss (touch a b (.inl h)),fun h => miss (touch a b (.inr h))⟩
    · have cover : x::l ⊆ G.extended x (2*k+1) ++ rest := by
        intro y hy
        rw [List.mem_append]
        rcases List.mem_cons.mp hy with rfl|h
        · exact .inl (mem_vertices.mpr (.self _))
        by_cases e : G.Ext x (2*k+1) y
        · exact .inl (mem_vertices.mpr e)
        · exact .inr (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
      have c := nd.length_le_of_subset cover
      have d := Nat.mul_le_mul_left (5^(2*k+1)) (bound x (.head _))
      have b := extended_bound tr x (2*k+1)
      rw [List.length_append] at c
      rw [List.length_cons (a := x) (as := G.greedy _ _),Nat.mul_succ,Nat.add_comm]
      exact Nat.le_trans c (Nat.add_le_add (Nat.le_trans (Nat.le_of_lt b) d) card)

/-- The constant multiplying the number of chosen centers. -/
def packingFactor : Nat := 5^25 * 8 + 5^12 * (1704 * (5^5 * 30))

def manyCenters (G : Graph n) (P : Fin n → Prop) (k : Nat) : Prop :=
  ∃ s : List (Fin n), (∀ x ∈ s, P x) ∧
    s.Pairwise (fun x y => G.apart (G.Ball x k) (G.Ball y k)) ∧
    n ≤ packingFactor * s.length

/-- No asymptotic case assumption about U is needed. Keep the larger
of the two explicit greedy packings. -/
theorem centers {T : Fin n → Int} (tr : G.LocalTriangles) (ub : G.upperBound T)
    (total : ((List.finRange n).map T).sum = 120) :
    G.manyCenters (G.U T) 2 ∨ G.manyCenters (G.W T) 12 := by
  have h := accounting tr ub total
  obtain ⟨su,pu,cu⟩ := greedy_pack tr 2 30 (vertices (G.U T)) (nodup_vertices _)
    (fun _ m => degreeU ub (mem_vertices.mp m))
  obtain ⟨sw,pw,cw⟩ := greedy_pack tr 12 8 (vertices (G.W T)) (nodup_vertices _)
    (fun _ m => degreeW (mem_vertices.mp m))
  by_cases cmp : (G.greedy 12 (vertices (G.W T))).length ≤ (G.greedy 2 (vertices (G.U T))).length
  · exact .inl ⟨_,fun _ m => mem_vertices.mp (su m),pu,by unfold packingFactor; omega⟩
  · exact .inr ⟨_,fun _ m => mem_vertices.mp (sw m),pw,by unfold packingFactor; omega⟩

variable {Obj : Type} (support : Obj → Fin n → Prop)

/-- The local statement includes a nonempty support, for otherwise a
single empty object could be counted repeatedly. -/
def contains (P : Obj → Prop) (A : Fin n → Prop) : Prop :=
  ∃ o, P o ∧ (∃ x, support o x) ∧ ∀ x, support o x → A x

/-- The three local premises from Theorem 6.5. Use C for cycles and D for
configurations. A degree requirement on the output must be included in
the respective predicate C or D if the local result provides it. -/
structure LocalObjects (G : Graph n) (T : Fin n → Int) (C D : Obj → Prop) : Prop where
  positive : ∀ v, 0 < T v → contains support (fun o => C o ∨ D o) (G.Ball v 2)
  high : ∀ v, 9 ≤ G.degree v → T v = 0 → contains support (fun o => C o ∨ D o) (G.Ball v 2)
  flat : ∀ v, G.degree v ≤ 8 → (∀ u, G.Near v 12 u → G.degree u ≤ 8 ∧ T u = 0) →
    contains support (fun o => C o ∨ D o) (G.Near v 12)

def linearFamily (G : Graph n) (P : Obj → Prop) : Prop :=
  ∃ l : List Obj, l.Nodup ∧ (∀ o ∈ l, P o) ∧
    l.Pairwise (fun a b => G.apart (support a) (support b)) ∧
    n ≤ 2 * packingFactor * l.length

variable {support}
private theorem pick {P : Obj → Prop} {k : Nat} {s : List (Fin n)}
    (sep : s.Pairwise (fun x y => G.apart (G.Ball x k) (G.Ball y k)))
    (hit : ∀ v ∈ s, contains support P (G.Ball v k)) :
    ∃ l : List Obj, l.length = s.length ∧
      (∀ o ∈ l, P o ∧ (∃ x, support o x) ∧
        ∃ v ∈ s, ∀ x, support o x → G.Ball v k x) ∧
      l.Pairwise (fun a b => G.apart (support a) (support b)) := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons v s ih =>
    obtain ⟨a,pa,na,ha⟩ := hit v (.head _)
    obtain ⟨h,rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨l,e,sub,pair⟩ := ih rest (fun u hu => hit u (.tail _ hu))
    refine ⟨a::l, by simp [e], ?_, List.pairwise_cons.mpr ⟨?_, pair⟩⟩
    · intro o ho
      rcases List.mem_cons.mp ho with rfl|mem
      · exact ⟨pa,na,v,.head _,ha⟩
      · obtain ⟨po,no,u,hu,ho⟩ := sub o mem
        exact ⟨po,no,u,.tail _ hu,ho⟩
    · intro o ho x y hx hy
      obtain ⟨_,_,u,hu,ho⟩ := sub o ho
      exact h u hu x y (ha x hx) (ho y hy)

private theorem twoKinds {C D : Obj → Prop} {k : Nat} {s : List (Fin n)}
    (sep : s.Pairwise (fun x y => G.apart (G.Ball x k) (G.Ball y k)))
    (hit : ∀ v ∈ s, contains support (fun o => C o ∨ D o) (G.Ball v k))
    (card : n ≤ packingFactor * s.length) :
    linearFamily support G C ∨ linearFamily support G D := by
  obtain ⟨l,e,h,pair⟩ := pick sep hit
  have nd : l.Nodup := by
    apply List.Pairwise.imp_of_mem _ pair
    intro a b ha _ hab eq
    subst b
    obtain ⟨x,hx⟩ := (h a ha).2.1
    exact (hab x x hx hx).1 rfl
  let p := fun o => decide (C o)
  have sum := (List.filter_append_perm p l).length_eq
  rw [List.length_append,e] at sum
  by_cases cmp : (l.filter (fun x => !p x)).length ≤ (l.filter p).length
  · refine .inl ⟨l.filter p,List.filter_sublist.nodup nd,?_,pair.filter p,?_⟩
    · intro o ho
      exact of_decide_eq_true (List.mem_filter.mp ho).2
    · unfold packingFactor at *; omega
  · refine .inr ⟨l.filter (fun x => !p x),List.filter_sublist.nodup nd,?_,pair.filter _,?_⟩
    · intro o ho
      obtain ⟨m,hm⟩ := List.mem_filter.mp ho
      exact (h o m).1.resolve_left (by simpa [p] using hm)
    · unfold packingFactor at *; omega

/-- The counting implication in §6.3. -/
theorem linear_of_local {C D : Obj → Prop} {φ : Fin n → Fin n → Int}
    (tr : G.LocalTriangles) (euler : G.degreeSum (List.finRange n) + 12 = 6 * n)
    (ub : G.upperBound (G.finalCharge φ)) (loc : LocalObjects support G (G.finalCharge φ) C D) :
    linearFamily support G C ∨ linearFamily support G D := by
  rcases centers tr ub (G.conservation φ euler) with ⟨s,h,sep,card⟩|⟨s,h,sep,card⟩
  · apply twoKinds sep _ card
    intro v m
    rcases h v m with p|⟨e,d⟩
    · exact loc.positive v p
    · exact loc.high v d e
  · apply twoKinds sep _ card
    intro v m
    have w := h v m
    obtain ⟨o,p,b,sub⟩ := loc.flat v (degreeW w) (fun u q => (w u q).symm)
    exact ⟨o,p,b,fun x hx => W_to_ball w (sub x hx)⟩

end
end DFlat.Charge.Graph
