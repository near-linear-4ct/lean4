import DFlat.Structure.Path
import DFlat.Charge.FromRotation
import DFlat.Plane.Circuit

/-! Lemma 3.1. Minimize the *internal* distance across all the additional
edges, then choose a shortest path with the four-edge boundary criterion.
Every shortcut along a proper subpath would be reflected to the patch,
contradicting shortestness. The closing edge goes from w back to u. -/

namespace DFlat.Structure
open Trace Plane

variable {n e f : Nat} {g : Patch} {G : Rotation n e f} {v : Nat → Fin (n+1)}
    {u w a b c k : Nat}

structure InternalMap (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) : Prop where
  inj : ∀ x y, Internal g x → Internal g y → v x = v y → x = y
  edge : ∀ x y, Internal g x → Internal g y → adjacent g x y → G.H (v x) (v y)

def Reflects (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) :=
  ∀ x y, Internal g x → Internal g y → G.H (v x) (v y) → adjacent g x y

structure ShortestExtra (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1))
    (u w k : Nat) : Prop where
  left : Internal g u
  right : Internal g w
  extra : G.H (v u) (v w)
  missing : ¬ adjacent g u w
  path : Within g k u w
  shorter : ∀ x y m, m < k → Within g m x y → G.H (v x) (v y) → adjacent g x y

theorem ShortestExtra.no_shorter (s : ShortestExtra g G v u w k)
    {m : Nat} (lt : m < k) : ¬ Within g m u w :=
  fun path => s.missing (s.shorter u w m lt path s.extra)

theorem ShortestExtra.distinct (s : ShortestExtra g G v u w k) (tri : G.Triangulated) :
    u ≠ w := by
  obtain ⟨d,hd,h'⟩ := s.extra
  rintro rfl
  exact tri.noLoop d (hd.trans h'.symm)

private def ExtraWithin (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1)) (k : Nat) :=
  ∃ u w, Within g k u w ∧ G.H (v u) (v w) ∧ ¬ adjacent g u w

private theorem minimum (h : ExtraWithin g G v k) :
    ∃ u w m, m ≤ k ∧ ShortestExtra g G v u w m := by
  suffices ∀ j, ExtraWithin g G v j → (∀ m, m < j → ¬ ExtraWithin g G v m) →
      ∃ u w, ShortestExtra g G v u w j by
    induction k with
    | zero =>
      obtain ⟨u,w,s⟩ := this 0 h (by omega)
      exact ⟨u,w,0,Nat.le_refl _,s⟩
    | succ k ih =>
      by_cases h' : ExtraWithin g G v k
      · obtain ⟨u,w,m,le,s⟩ := ih h'
        exact ⟨u,w,m,by omega,s⟩
      · obtain ⟨u,w,s⟩ := this (k+1) h (by
          rintro m lt ⟨a,b,p,e,ne⟩
          exact h' ⟨a,b,p.weaken (by omega),e,ne⟩)
        exact ⟨u,w,k+1,Nat.le_refl _,s⟩
  rintro j ⟨x,y,p,e,ne⟩ no
  refine ⟨x,y,p.first,p.symm.first,e,ne,p,?_⟩
  intro a b m lt q edge
  exact Classical.byContradiction fun h' => no m lt ⟨a,b,q,edge,h'⟩

theorem shortest_extra (tri : G.Triangulated) (diam : BoundedDiameter g 4)
    (fail : ¬ Reflects g G v) :
    ∃ u w k, 2 ≤ k ∧ k ≤ 4 ∧ ShortestExtra g G v u w k := by
  have cand : ExtraWithin g G v 4 := by
    apply Classical.byContradiction
    intro no
    exact fail fun x y hx hy edge => Classical.byContradiction fun ne =>
      no ⟨x,y,diam x y hx hy,edge,ne⟩
  obtain ⟨x,y,k,le,s⟩ := minimum cand
  refine ⟨x,y,k,?_,le,s⟩
  apply Classical.byContradiction
  intro bad
  have near : Within g 1 x y := s.path.weaken (by omega)
  cases near with
  | stay => exact s.distinct tri rfl
  | step _ edge tail =>
    cases tail with
    | stay => exact s.missing edge

inductive ChordPath (g : Patch) (G : Rotation n e f) (v : Nat → Fin (n+1))
    (u w : Nat) : List Nat → Prop where
  | triangle {a : Nat} (ha : Internal g a) (ua : adjacent g u a) (aw : adjacent g a w)
      (nd : [u,a,w].Nodup) : ChordPath g G v u w [u,a,w]
  | square {a b : Nat} (ha : Internal g a) (hb : Internal g b)
      (ua : adjacent g u a) (ab : adjacent g a b) (bw : adjacent g b w)
      (nd : [u,a,b,w].Nodup)
      (ub : ¬ G.H (v u) (v b)) (aw : ¬ G.H (v a) (v w)) :
      ChordPath g G v u w [u,a,b,w]
  | pentagon {a b c : Nat} (ha : Internal g a) (hb : Internal g b) (hc : Internal g c)
      (ua : adjacent g u a) (ab : adjacent g a b) (bc : adjacent g b c) (cw : adjacent g c w)
      (nd : [u,a,b,c,w].Nodup)
      (ub : ¬ G.H (v u) (v b)) (uc : ¬ G.H (v u) (v c))
      (ac : ¬ G.H (v a) (v c)) (aw : ¬ G.H (v a) (v w)) (bw : ¬ G.H (v b) (v w))
      (far : ¬ Within g 3 u w)
      (criterion : OuterTrace g u a b c w → Good g a ∨ Good g b ∨ Good g c) :
      ChordPath g G v u w [u,a,b,c,w]

private theorem path2 (s : ShortestExtra g G v u w 2) :
    ∃ a, ChordPath g G v u w [u,a,w] := by
  have no := s.no_shorter (show 1 < 2 by decide)
  cases s.path with
  | stay hu => exact (no (.stay hu)).elim
  | @step _ a _ _ hu ua p =>
    cases p with
    | stay ha => exact (no (.step hu ua (.stay ha))).elim
    | step ha aw q =>
      cases q with
      | stay hw =>
        refine ⟨a,.triangle ha ua aw ?_⟩
        simp [not_or]
        refine ⟨⟨?_,?_⟩,?_⟩
        · rintro rfl; exact s.missing aw
        · rintro rfl; exact no (.stay hu)
        · rintro rfl; exact s.missing ua

private theorem path3 (s : ShortestExtra g G v u w 3) :
    ∃ a b, ChordPath g G v u w [u,a,b,w] := by
  have no := s.no_shorter (show 2 < 3 by decide)
  cases s.path with
  | stay hu => exact (no (.stay hu)).elim
  | @step _ a _ _ hu ua p =>
  cases p with
  | stay ha => exact (no (.step hu ua (.stay ha))).elim
  | @step _ b _ _ ha ab q =>
  cases q with
  | stay hb => exact (no (.step hu ua (.step ha ab (.stay hb)))).elim
  | step hb bw r =>
  cases r with
  | stay hw =>
  refine ⟨a,b,.square ha hb ua ab bw ?_ ?_ ?_⟩
  · simp [not_or]
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · rintro rfl; exact no (.step hu ab (.step hb bw (.stay hw)))
    · rintro rfl; exact s.missing bw
    · rintro rfl; exact no (.stay hu)
    · rintro rfl; exact no (.step hu ua (.step ha bw (.stay hw)))
    · rintro rfl; exact s.missing ua
    · rintro rfl; exact no (.step hu ua (.step ha ab (.stay hb)))
  · intro e
    have ub := s.shorter u b 2 (by decide) (.step hu ua (.step ha ab (.stay hb))) e
    exact no (.step hu ub (.step hb bw (.stay hw)))
  · intro e
    have aw := s.shorter a w 2 (by decide) (.step ha ab (.step hb bw (.stay hw))) e
    exact no (.step hu ua (.step ha aw (.stay hw)))

private theorem path4 (s : ShortestExtra g G v u w 4) (crit : PathCriterion g) :
    ∃ a b c, ChordPath g G v u w [u,a,b,c,w] := by
  have no := s.no_shorter (show 3 < 4 by decide)
  obtain ⟨a,b,c,ha,hb,hc,ua,ab,bc,cw,nd,good⟩ := crit u w s.path no
  have hu := s.left
  have hw := s.right
  refine ⟨a,b,c,.pentagon ha hb hc ua ab bc cw nd ?_ ?_ ?_ ?_ ?_ no good⟩
  · intro e
    have ub := s.shorter u b 2 (by decide) (.step hu ua (.step ha ab (.stay hb))) e
    exact no (.step hu ub (.step hb bc (.step hc cw (.stay hw))))
  · intro e
    have uc := s.shorter u c 3 (by decide)
      (.step hu ua (.step ha ab (.step hb bc (.stay hc)))) e
    exact no (.step hu uc (.step hc cw (.stay hw)))
  · intro e
    have ac := s.shorter a c 2 (by decide) (.step ha ab (.step hb bc (.stay hc))) e
    exact no (.step hu ua (.step ha ac (.step hc cw (.stay hw))))
  · intro e
    have aw := s.shorter a w 3 (by decide)
      (.step ha ab (.step hb bc (.step hc cw (.stay hw)))) e
    exact no (.step hu ua (.step ha aw (.stay hw)))
  · intro e
    have bw := s.shorter b w 2 (by decide) (.step hb bc (.step hc cw (.stay hw))) e
    exact no (.step hu ua (.step ha ab (.step hb bw (.stay hw))))

theorem ChordPath.lengths {xs : List Nat} (p : ChordPath g G v u w xs) :
    3 ≤ xs.length ∧ xs.length ≤ 5 := by cases p <;> simp

theorem ChordPath.internal {xs : List Nat} (p : ChordPath g G v u w xs)
    (s : ShortestExtra g G v u w k) : ∀ x ∈ xs, Internal g x := by
  cases p <;> simp [s.left,s.right, *]

theorem ChordPath.simple {xs : List Nat} (p : ChordPath g G v u w xs) :
    xs.Nodup := by cases p <;> assumption

private theorem lift_chain {start : Fin (n+1)} (l : List (Fin (n+1))) (x : Fin (n+1))
    (h : Outside.Edges G.H (Outside.chain start l x)) :
    ∃ ds, G.Walk x ds start ∧ ds.map G.tail = x::l ∧ ds.map G.head = l ++ [start] := by
  induction l generalizing x with
  | nil =>
    obtain ⟨d,dx,dy⟩ := h (x,start) (by simp [Outside.chain])
    exact ⟨[d],⟨dx,dy⟩,by rw [List.map_cons,dx]; rfl,by rw [List.map_cons,show G.head d = start from dy]; rfl⟩
  | cons y ys ih =>
    obtain ⟨d,dx,dy⟩ := h (x,y) (by simp [Outside.chain])
    obtain ⟨ds,hp,ht,hh⟩ := ih y (fun e he => h e (List.mem_cons_of_mem _ he))
    have ht' : G.tail d = x := dx
    have hh' : G.head d = y := dy
    exact ⟨d::ds,⟨dx,by rw [hh']; exact hp⟩,by simp [ht',ht],by simp [hh',hh]⟩

theorem ChordPath.cycle {xs : List Nat} (p : ChordPath g G v u w xs)
    (s : ShortestExtra g G v u w k) (m : InternalMap g G v) :
    ∃ ds, G.Cycle ds ∧ ds.map G.tail = xs.map v ∧
      ds.map G.head = (xs.tail ++ [u]).map v := by
  have simple : (xs.map v).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ p.simple
    exact fun {x y} hx hy ne eq => ne (m.inj x y (p.internal s _ hx) (p.internal s _ hy) eq)
  have last : G.H (v w) (v u) := by
    obtain ⟨d,hx,hy⟩ := s.extra
    exact ⟨rev d,hy,by rw [rev_rev]; exact hx⟩
  have edges : Outside.Edges G.H (Outside.chain (v u) (xs.tail.map v) (v u)) := by
    have hu := s.left
    have hw := s.right
    cases p <;> intro e he <;>
      simp only [List.tail_cons,List.map_cons,List.map_nil,Outside.chain,List.mem_cons,
        List.not_mem_nil,or_false] at he <;>
      (have hed := m.edge; grind)
  obtain ⟨ds,hp,ht,hh⟩ := lift_chain _ _ edges
  have eq : ds.map G.tail = xs.map v := ht.trans (by cases p <;> rfl)
  refine ⟨ds,⟨?_,⟨_,hp⟩,by rw [eq]; exact simple⟩,eq,by simpa using hh⟩
  have len := congrArg List.length eq
  rw [List.length_map,List.length_map] at len
  rw [len]
  exact p.lengths.1

theorem find_chord (tri : G.Triangulated) (m : InternalMap g G v)
    (diam : BoundedDiameter g 4) (crit : PathCriterion g) (fail : ¬ Reflects g G v) :
    ∃ u w, ∃ xs : List Nat, ∃ ds, ShortestExtra g G v u w (xs.length-1) ∧ ChordPath g G v u w xs ∧
      G.Cycle ds ∧ ds.map G.tail = xs.map v ∧ ds.map G.head = (xs.tail ++ [u]).map v := by
  obtain ⟨u,w,k,lo,hi,s⟩ := shortest_extra tri diam fail
  have pick : ∃ xs : List Nat, xs.length-1 = k ∧ ChordPath g G v u w xs := by
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl
    · obtain ⟨a,p⟩ := path2 s
      exact ⟨_,rfl,p⟩
    · obtain ⟨a,b,p⟩ := path3 s
      exact ⟨_,rfl,p⟩
    · obtain ⟨a,b,c,p⟩ := path4 s crit
      exact ⟨_,rfl,p⟩
  obtain ⟨xs,rfl,p⟩ := pick
  obtain ⟨ds,cyc⟩ := p.cycle s m
  exact ⟨u,w,xs,ds,s,p,cyc⟩

end DFlat.Structure
