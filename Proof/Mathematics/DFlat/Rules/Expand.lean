import DFlat.Rules.Obstruction
import DFlat.Rules.Cycle

/-! Completing a partially prescribed cyclic neighborhood. First match a
single known label and follow the host rotation. If the map disagreed at
another known label, each of the agreement and disagreement sets would
have an exit in the label cycle. Both exits must lead to unknown labels,
contradicting the one-gap condition. -/

namespace DFlat.Rules.Rotation
open Plane
variable {n e f : Nat} {G : Plane.Rotation n e f} {u x y : Fin (n+1)}
  {row : List Nat} {v : Nat → Fin (n+1)} {a b i : Nat}

private theorem successor (h : G.H u x) : ∃ y, Turn G u x y := by
  obtain ⟨d,du,dx⟩ := h
  exact ⟨_,d,du,dx,rfl⟩

private theorem predecessor (h : G.H u x) : ∃ y, Turn G u y x := by
  obtain ⟨d,du,dx⟩ := h
  obtain ⟨p,rfl⟩ := G.surjective d
  exact ⟨_,rev p,(G.follows p).symm.trans du,rfl,by rw [rev_rev]; exact dx⟩

private theorem backward_closed (t : G.Triangulated) {l : List (Fin (n+1))}
    (edge : G.H u x) (mem : x ∈ l)
    (step : ∀ y ∈ l, ∃ z ∈ l, Turn G u z y) : t.graph.degree u ≤ l.length := by
  obtain ⟨d,du,dx⟩ := edge
  apply (t.graph.simple u).length_le_of_subset
  intro y hy
  obtain ⟨q,qu,qy⟩ := (t.adjacency _ _).mp hy
  have path := G.rotation q d (qu.trans du.symm)
  suffices ∀ r, Orbit (fun a => G.step (rev a)) q r →
      G.tail r = u ∧ (G.head r ∈ l → G.head q ∈ l) by
    rw [← qy]
    exact (this d path).2 (show G.head d ∈ l by rw [Plane.Rotation.head,dx]; exact mem)
  intro r p
  induction p with
  | refl => exact ⟨qu,id⟩
  | @next s _ ih =>
    refine ⟨by simp [G.follows,ih.1],?_⟩
    intro h
    obtain ⟨z,hz,turn⟩ := step _ h
    have h' : Turn G u (G.head s) (G.head (G.step (rev s))) := ⟨s,ih.1,rfl,rfl⟩
    exact ih.2 (by rw [h'.prev t turn]; exact hz)

private def Line (G : Plane.Rotation n e f) (u : Fin (n+1))
    (v : Nat → Fin (n+1)) (l : List Nat) :=
  ∀ p ∈ l.zip l.tail, Turn G u (v p.1) (v p.2)

private theorem line_cons {l : List Nat} :
    Line G u v (a::b::l) ↔ Turn G u (v a) (v b) ∧ Line G u v (b::l) := by
  simp [Line]

private theorem line_congr {w : Nat → Fin (n+1)} (hv : Line G u v row)
    (eq : ∀ i ∈ row, w i = v i) : Line G u w row := by
  rintro ⟨i,j⟩ m
  obtain ⟨hi,hj⟩ := List.of_mem_zip m
  change Turn G u (w i) (w j)
  rw [eq i hi,eq j (List.mem_of_mem_tail hj)]
  exact hv _ m

private theorem linear (nd : row.Nodup) (mem : i ∈ row) (edge : G.H u x) :
    ∃ w : Nat → Fin (n+1), w i = x ∧
      (∀ j ∈ row, G.H u (w j)) ∧ Line G u w row := by
  induction row generalizing i x with
  | nil => simp at mem
  | cons a l ih =>
    cases l with
    | nil =>
      exact ⟨fun _ => x,rfl,fun _ _ => edge,by simp [Line]⟩
    | cons b l =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
      have set (z : Fin (n+1)) (w : Nat → Fin (n+1)) (m : Turn G u z (w b))
          (adj : ∀ j ∈ b::l, G.H u (w j)) (line : Line G u w (b::l))
          (known : (if i = a then z else w i) = x) :
          ∃ w : Nat → Fin (n+1), w i = x ∧
            (∀ j ∈ a::b::l, G.H u (w j)) ∧ Line G u w (a::b::l) := by
        let f := fun j => if j = a then z else w j
        have eq : ∀ j ∈ b::l, f j = w j := by
          intro j hj
          have ne : j ≠ a := by rintro rfl; contradiction
          simp [f,ne]
        refine ⟨f,known,?_,line_cons.mpr ⟨?_,line_congr line eq⟩⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|h
          · simpa [f] using m.edge
          · rw [eq j h]; exact adj j h
        · rw [eq b List.mem_cons_self]
          simpa [f] using m
      by_cases h : i = a
      · obtain ⟨y,turn⟩ := successor edge
        obtain ⟨w,he,adj,line⟩ := ih (i:=b) tail List.mem_cons_self turn.again.choose_spec.edge
        exact set x w (by rw [he]; exact turn) adj line (by simp [h])
      · obtain ⟨w,he,adj,line⟩ := ih tail ((List.mem_cons.mp mem).resolve_left h) edge
        obtain ⟨z,turn⟩ := predecessor (adj b List.mem_cons_self)
        exact set z w turn adj line (by simp [h,he])

private theorem injective_line (t : G.Triangulated)
    (len : row.length ≤ t.graph.degree u) (adj : ∀ j ∈ row, G.H u (v j))
    (line : Line G u v row) : (row.map v).Nodup := by
  induction row with
  | nil => simp
  | cons a l ih =>
    have tail : Line G u v l := by
      cases l with
      | nil => simp [Line]
      | cons b l => exact (line_cons.mp line).2
    have lt : l.length < t.graph.degree u := len
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (Nat.le_of_lt lt) (fun j hj => adj _ (List.mem_cons_of_mem _ hj)) tail⟩
    intro ha
    have bound : t.graph.degree u ≤ (l.map v).length := by
      apply backward_closed t (adj _ List.mem_cons_self) ha
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      have hz : j ∈ ((a::l).zip l).map Prod.snd := by
        rw [List.map_snd_zip (by simp)]
        exact hj
      obtain ⟨⟨i,r⟩,h,rfl⟩ := List.mem_map.mp hz
      refine ⟨v i,?_,line _ h⟩
      rcases List.mem_cons.mp (List.of_mem_zip h).1 with rfl|hi
      · exact ha
      · exact List.mem_map_of_mem hi
    rw [List.length_map] at bound
    omega

private theorem onto (t : G.Triangulated)
    (len : row.length = t.graph.degree u) (adj : ∀ j ∈ row, G.H u (v j))
    (line : Line G u v row) : (row.map v).Perm (t.graph.nb u) := by
  have nd := injective_line t (Nat.le_of_eq len) adj line
  have sub : row.map v ⊆ t.graph.nb u := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact (t.adjacency _ _).mpr (adj _ hj)
  apply (List.perm_ext_iff_of_nodup nd (t.graph.simple u)).mpr
  intro y
  refine ⟨fun h => sub h,?_⟩
  intro hy
  apply Classical.byContradiction
  intro no
  have le := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset (l₂:=t.graph.nb u)
    (by intro z hz; rcases List.mem_cons.mp hz with rfl|h
        · exact hy
        · exact sub h)
  rw [List.length_cons,List.length_map,len] at le
  exact Nat.lt_irrefl _ le

private theorem close_last (t : G.Triangulated) (line : Line G u v (a::row))
    (target : Turn G u x (v b)) (mem : x ∈ (a::row).map v)
    (no : v b ∉ row.map v) :
    ∀ p ∈ (a::row).zip (row++[b]), Turn G u (v p.1) (v p.2) := by
  induction row generalizing a with
  | nil =>
    simp at mem
    subst x
    simpa using target
  | cons j l ih =>
    obtain ⟨turn,rest⟩ := line_cons.mp line
    have hm : x ∈ (j::l).map v := by
      rw [List.map_cons,List.mem_cons] at mem
      rcases mem with rfl|h
      · exact (no (by rw [List.map_cons,target.next t turn]; simp)).elim
      · exact h
    intro p hp
    rw [List.cons_append,List.zip_cons_cons,List.mem_cons] at hp
    rcases hp with rfl|h
    · exact turn
    · exact ih rest hm (by simp only [List.map_cons,List.mem_cons] at no; grind) _ h

private theorem full (t : G.Triangulated)
    (len : row.length = t.graph.degree u) (adj : ∀ j ∈ row, G.H u (v j))
    (line : Line G u v row) : ∀ p ∈ turns row, Turn G u (v p.1) (v p.2) := by
  have perm := onto t len adj line
  cases row with
  | nil => simp [turns]
  | cons a l =>
    obtain ⟨x,hx⟩ := predecessor (adj a List.mem_cons_self)
    have mem := perm.mem_iff.mpr ((t.adjacency _ _).mpr hx.edge)
    have nd := perm.symm.nodup (t.graph.simple u)
    rw [List.map_cons,List.nodup_cons] at nd
    exact close_last t line hx mem nd.1

/-- A nonempty proper subset of the label cycle has a forward exit. -/
private theorem exit (P : Nat → Prop) (has : ∃ i ∈ row, P i) (missing : ∃ i ∈ row, ¬P i) :
    ∃ p ∈ turns row, P p.1 ∧ ¬P p.2 := by
  apply Classical.byContradiction
  intro no
  have closed : ∀ p ∈ turns row, P p.1 → P p.2 :=
    fun p h h₁ => Classical.byContradiction fun h₂ => no ⟨p,h,h₁,h₂⟩
  have path (a b : Nat) (l : List Nat)
      (ok : ∀ p ∈ (a::l).zip (l++[b]), P p.1 → P p.2) :
      (∀ i ∈ a::l, P i → P b) ∧ (P a → ∀ i ∈ a::l, P i) := by
    induction l generalizing a with
    | nil => simp_all
    | cons j l ih =>
      rw [List.cons_append,List.zip_cons_cons] at ok
      have step : P a → P j := ok _ List.mem_cons_self
      obtain ⟨toEnd,all⟩ := ih j (fun p hp => ok _ (List.mem_cons_of_mem _ hp))
      constructor
      · intro i hi pi
        rcases List.mem_cons.mp hi with rfl|h
        · exact toEnd _ List.mem_cons_self (step pi)
        · exact toEnd _ h pi
      · intro pa i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact pa
        · exact all (step pa) _ h
  obtain ⟨i,hi,pi⟩ := has
  obtain ⟨j,hj,pj⟩ := missing
  cases row with
  | nil => simp at hi
  | cons a l =>
    obtain ⟨toEnd,all⟩ := path a a l closed
    exact pj (all (toEnd _ hi pi) _ hj)

private theorem turn_mem {p : Nat × Nat} (h : p ∈ turns row) :
    p.1 ∈ row ∧ p.2 ∈ row := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := List.of_mem_zip h
  exact ⟨ha,(List.mem_append.mp hb).elim (List.mem_of_mem_drop) (List.mem_of_mem_take)⟩

variable {known : Nat → Bool}

private theorem agree (t : G.Triangulated) {w : Nat → Fin (n+1)}
    (seed : i ∈ row) (ki : known i = true) (eq : w i = v i)
    (gap : ((turns row).filter fun p => known p.1 && !(known p.2)).length ≤ 1)
    (next : ∀ p ∈ turns row, known p.1 = true → known p.2 = true → Turn G u (v p.1) (v p.2))
    (whole : ∀ p ∈ turns row, Turn G u (w p.1) (w p.2)) :
    ∀ j ∈ row, known j = true → w j = v j := by
  intro j hj kj
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,ha,⟨ka,ea⟩,na⟩ := exit (row:=row) (fun z => known z = true ∧ w z = v z)
    ⟨i,seed,ki,eq⟩ ⟨j,hj,fun h => ne h.2⟩
  obtain ⟨b,hb,⟨kb,eb⟩,nb⟩ := exit (row:=row) (fun z => known z = true ∧ w z ≠ v z)
    ⟨j,hj,kj,ne⟩ ⟨i,seed,fun h => h.2 eq⟩
  have endA : known a.2 = false := by
    cases h : known a.2 with
    | false => rfl
    | true =>
      have p := whole _ ha
      rw [ea] at p
      exact (na ⟨h,p.next t (next _ ha ka h)⟩).elim
  have endB : known b.2 = false := by
    cases h : known b.2 with
    | false => rfl
    | true =>
      have p := whole _ hb
      exact (nb ⟨h,fun e => eb (by rw [e] at p; exact p.prev t (next _ hb kb h))⟩).elim
  have neq : a ≠ b := by rintro rfl; exact eb ea
  have nd : [a,b].Nodup := by simp [neq]
  have sub : [a,b] ⊆ (turns row).filter fun p => known p.1 && !(known p.2) := by
    simp [List.cons_subset,ha,hb,ka,kb,endA,endB]
  have impossible : 2 ≤ 1 := Nat.le_trans (nd.length_le_of_subset sub) gap
  omega

/-- A contiguous nonempty partial neighborhood has a completion that
respects every known value, also away from this row. -/
theorem expand (t : G.Triangulated) {u : Fin (n+1)} {row : List Nat}
    {known : Nat → Bool} {v : Nat → Fin (n+1)}
    (nd : row.Nodup) (len : row.length = t.graph.degree u)
    (nonempty : ∃ i ∈ row, known i = true)
    (gap : ((turns row).filter fun p => known p.1 && !(known p.2)).length ≤ 1)
    (adj : ∀ i ∈ row, known i = true → G.H u (v i))
    (next : ∀ p ∈ turns row, known p.1 = true → known p.2 = true → Turn G u (v p.1) (v p.2)) :
    ∃ f : Nat → Fin (n+1), (∀ i, known i = true → f i = v i) ∧
      (row.map f).Perm (t.graph.nb u) ∧ ∀ p ∈ turns row, Turn G u (f p.1) (f p.2) := by
  obtain ⟨i,hi,ki⟩ := nonempty
  obtain ⟨w,eq,edges,line⟩ := linear nd hi (adj i hi ki)
  have all := full t len edges line
  have same := agree t hi ki eq gap next all
  let f := fun j => if known j then v j else w j
  have keep : ∀ j ∈ row, f j = w j := by
    intro j hj
    unfold f
    split
    · exact (same j hj (by assumption)).symm
    · rfl
  refine ⟨f,fun j h => by simp [f,h],?_,?_⟩
  · rw [List.map_congr_left keep]
    exact onto t len edges line
  · intro p hp
    rw [keep _ (turn_mem hp).1,keep _ (turn_mem hp).2]
    exact all p hp

end DFlat.Rules.Rotation
