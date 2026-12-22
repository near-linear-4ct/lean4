import DFlat.CutVertex.Check
import DFlat.Structure.Path

/-! A cut is detected by actual connectivity after removing a vertex,
independently of any distinguished address in a configuration file. -/
namespace DFlat.CutVertex
open Structure Orientation Trace Outside
open Rules (turns)

variable {g : Patch} {rs : Rows} {x u v y z : Nat} {l : List Nat}

def Cut (g : Patch) (x : Nat) := Internal g x ∧ ¬ NotCut g x

abbrev Reach (g : Patch) (x : Nat) := Inside (adjacent g) (Away g x)

/-- Exactly two nonempty connected components after removing x. -/
def Two (g : Patch) (x : Nat) :=
  ∃ u v, Away g x u ∧ Away g x v ∧ ¬ Reach g x u v ∧
    ∀ z, Away g x z → Reach g x u z ∨ Reach g x v z

def SimpleAt (g : Patch) :=
  ∀ x, Internal g x → (neighbors g x).Nodup ∧
    ∀ y, adjacent g x y → x ≠ y ∧ y < g.ring + g.inner

def Z3 (g : Patch) :=
  (∀ x, Cut g x → Two g x ∧ (outsideNeighbors g x).length = 2 ∧
    degree g x = (insideNeighbors g x).length + 2) ∧
    ∀ x y, Cut g x → Cut g y → x = y

/-- A nonempty proper subset of the label cycle has a forward exit. -/
private theorem exit (P : Nat → Prop) (has : ∃ i ∈ l, P i) (missing : ∃ i ∈ l, ¬P i) :
    ∃ p ∈ turns l, P p.1 ∧ ¬P p.2 := by
  apply Classical.byContradiction
  intro no
  have closed : ∀ p ∈ turns l, P p.1 → P p.2 :=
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
  cases l with
  | nil => simp at hi
  | cons a l =>
    obtain ⟨toEnd,all⟩ := path a a l closed
    exact pj (all (toEnd _ hi pi) _ hj)

private theorem turn_mem {p : Nat × Nat} (h : p ∈ turns l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := List.of_mem_zip h
  exact ⟨ha,(List.mem_append.mp hb).elim (List.mem_of_mem_drop) (List.mem_of_mem_take)⟩


private theorem second_unique {p q : Nat × Nat} (nd : l.Nodup)
    (a : p ∈ turns l) (b : q ∈ turns l) (eq : p.2 = q.2) : p = q := by
  have h : ((turns l).map Prod.snd).Nodup := by
    unfold turns
    rw [List.map_snd_zip (by simp only [List.length_append,List.length_drop,List.length_take]; omega)]
    exact List.perm_append_comm.nodup (by rw [List.take_append_drop]; exact nd)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp a
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp b
  have hm : ((turns l).map Prod.snd)[i]'(by simpa using hi) =
      ((turns l).map Prod.snd)[j]'(by simpa using hj) := by simpa only [List.getElem_map] using eq
  have := h.getElem_inj.mp hm
  subst j; rfl

private theorem witness (h : Cut g x) : ∃ u v, Away g x u ∧ Away g x v ∧ ¬ Reach g x u v := by
  apply Classical.byContradiction
  intro no
  exact h.2 (fun u v hu hv => Classical.byContradiction fun ne => no ⟨u,v,hu,hv,ne⟩)

private theorem disconnected (h : Cut g x) (u : Nat) :
    ∃ v, Away g x v ∧ ¬ Reach g x u v := by
  apply Classical.byContradiction
  intro no
  have failed (z) (hz : Away g x z) : Reach g x u z := Classical.byContradiction fun ne => no ⟨z,hz,ne⟩
  exact h.2 fun i j hi hj => (failed i hi).rev.trans (failed j hj)

private theorem ends (h : Reach g x u v) : Away g x v := by
  suffices Away g x u ∧ Away g x v from this.2
  induction h with
  | stay h => exact ⟨h,h⟩
  | edge _ a b => exact ⟨a,b⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

structure Local (g : Patch) (rs : Rows) : Prop where
  order : Order g rs
  simple : SimpleAt g
  diam : BoundedDiameter g 4
  check : verified g rs = true

namespace Local
variable (m : Local g rs)
include m

private theorem boundary (cut : Cut g x) (hu : Away g x u) :
    ∃ p ∈ gaps g rs x, Reach g x u p.1 ∧ p.2 ∈ rim g rs x := by
  have toward (w) (hw : Away g x w) :
      ∃ j ∈ row g rs x, Reach g x w j := by
    obtain ⟨j,mem,path⟩ := (m.diam _ _ hw.1 cut.1).before hw.2
    exact ⟨j,(m.order.adj _ cut.1 _).mpr (mem_inside.mp mem).1,path⟩
  obtain ⟨v,hv,no⟩ := disconnected cut u
  obtain ⟨r,hr,p⟩ := toward v hv
  obtain ⟨a,ha,fromU,out⟩ := exit (Reach g x u) (toward _ hu)
    ⟨r,hr,fun h => no (h.trans p.rev)⟩
  obtain ⟨_,right⟩ := turn_mem ha
  obtain ⟨ne,hi⟩ := (m.simple x cut.1).2 _ ((m.order.adj _ cut.1 _).mp right)
  have outside : a.2 < g.ring := by
    apply Classical.byContradiction
    intro hn
    have e := m.order.tri x cut.1 a ha
    exact out (fromU.trans (.edge e (ends fromU) ⟨⟨Nat.le_of_not_lt hn,hi⟩,ne.symm⟩))
  have gap : a ∈ gaps g rs x :=
    List.mem_filter.mpr ⟨ha,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ends fromU).1.1,decide_eq_true outside⟩⟩
  exact ⟨a,gap,fromU,List.mem_filter.mpr ⟨right,decide_eq_true outside⟩⟩

private theorem apart (cut : Cut g x) {p q : Nat × Nat}
    (hp : p ∈ gaps g rs x) (hq : q ∈ gaps g rs x)
    (a : Reach g x u p.1) (b : Reach g x v q.1) (same : p.2 = q.2) :
    Reach g x u v := by
  have e := second_unique (m.order.nodup x cut.1) (List.mem_filter.mp hp).1
    (List.mem_filter.mp hq).1 same
  subst q
  exact a.trans b.rev

theorem mark (cut : Cut g x) : x ∈ marked g rs := by
  obtain ⟨u,v,hu,hv,no⟩ := witness cut
  obtain ⟨a,ha,p,_⟩ := m.boundary cut hu
  obtain ⟨b,hb,q,_⟩ := m.boundary cut hv
  have ne : a ≠ b := fun e => no (m.apart cut ha hb p q (congrArg Prod.snd e))
  have nd : [a,b].Nodup := by simp [ne]
  have sub : [a,b] ⊆ gaps g rs x := by simp [List.cons_subset,ha,hb]
  exact List.mem_filter.mpr ⟨mem_vertices.mpr cut.1,decide_eq_true (nd.length_le_of_subset sub)⟩

theorem count (cut : Cut g x) : (rim g rs x).length = 2 :=
  beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp m.check).2 _ (m.mark cut))

theorem unique (a : Cut g x) (b : Cut g y) : x = y := by
  have bound : (marked g rs).length ≤ 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp m.check).1
  apply Classical.byContradiction
  intro ne
  have nd : [x,y].Nodup := by simp [ne]
  have sub : [x,y] ⊆ marked g rs := by simp [List.cons_subset,m.mark a,m.mark b]
  exact Nat.not_succ_le_self _ (Nat.le_trans (nd.length_le_of_subset sub) bound)

/-- Every exterior label is reached from one of two components.
The distinctness of the arrivals uses uniqueness of predecessors in
the cycle, independent of injectivity of any map into a larger graph. -/
theorem arrivals (cut : Cut g x) {p q : Nat × Nat}
    (hp : p ∈ gaps g rs x) (hq : q ∈ gaps g rs x)
    (a : Reach g x u p.1) (b : Reach g x v q.1) (no : ¬ Reach g x u v)
    (yp : p.2 ∈ rim g rs x) (yq : q.2 ∈ rim g rs x) (z : Nat) (hz : z ∈ rim g rs x) :
    z = p.2 ∨ z = q.2 := by
  have ne : p.2 ≠ q.2 := fun h => no (m.apart cut hp hq a b h)
  apply Classical.byContradiction
  intro avoid
  have nd : [z,p.2,q.2].Nodup := by simp [ne]; grind
  have sub : [z,p.2,q.2] ⊆ rim g rs x := by simp [List.cons_subset,hz,yp,yq]
  have l := nd.length_le_of_subset sub
  rw [m.count cut] at l
  contradiction

theorem two (cut : Cut g x) : Two g x := by
  obtain ⟨u,v,hu,hv,no⟩ := witness cut
  obtain ⟨a,ha,p,yp⟩ := m.boundary cut hu
  obtain ⟨b,hb,q,yq⟩ := m.boundary cut hv
  refine ⟨u,v,hu,hv,no,?_⟩
  intro z hz
  obtain ⟨c,hc,r,yr⟩ := m.boundary cut hz
  rcases m.arrivals cut ha hb p q no yp yq _ yr with e|e
  · exact .inl (m.apart cut ha hc p r e.symm)
  exact .inr (m.apart cut hb hc q r e.symm)

theorem apart_slots (cut : Cut g x) (yout : y ∈ rim g rs x) (zout : z ∈ rim g rs x) :
    (y,z) ∉ turns (row g rs x) := by
  intro pair
  obtain ⟨u,v,hu,hv,no⟩ := witness cut
  obtain ⟨a,ha,p,yp⟩ := m.boundary cut hu
  obtain ⟨b,hb,q,yq⟩ := m.boundary cut hv
  have lo : y < g.ring := of_decide_eq_true (List.mem_filter.mp yout).2
  have reject (r : Nat × Nat) (gap : r ∈ gaps g rs x) (same : z = r.2) : False := by
    have e := second_unique (m.order.nodup x cut.1) pair (List.mem_filter.mp gap).1 same
    subst r
    have le : g.ring ≤ y := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp gap).2).1
    omega
  exact (m.arrivals cut ha hb p q no yp yq z zout).elim (reject a ha) (reject b hb)

theorem same_exterior (hx : Internal g x) :
    (rim g rs x).Perm (outsideNeighbors g x) := by
  apply (List.perm_ext_iff_of_nodup
    ((m.order.nodup _ hx).sublist List.filter_sublist)
    ((m.simple x hx).1.sublist List.filter_sublist)).mpr
  intro y
  simp [mem_neighbors,m.order.adj x hx]

theorem split_degree (hx : Internal g x) :
    degree g x = (insideNeighbors g x).length + (outsideNeighbors g x).length := by
  suffices ∀ l : List Nat, (∀ v ∈ l, v < g.ring + g.inner) →
      l.length = (l.filter fun v => g.ring ≤ v && v < g.ring + g.inner).length +
        (l.filter fun v => v < g.ring).length from
    this _ (fun v h => ((m.simple x hx).2 _ (mem_neighbors.mp h)).2)
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    intro all
    specialize ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    have lt := all a List.mem_cons_self
    by_cases s : a < g.ring
    · simp [s,lt,Nat.not_le.mpr s,ih,Nat.add_assoc]
    · simp [s,lt,Nat.le_of_not_lt s,ih]; omega

theorem z3 : Z3 g := by
  refine ⟨?_,fun _ _ => m.unique⟩
  intro i cut
  have eq := (m.same_exterior cut.1).length_eq.symm.trans (m.count cut)
  exact ⟨m.two cut,eq,by rw [m.split_degree cut.1,eq]⟩

end Local
end DFlat.CutVertex
