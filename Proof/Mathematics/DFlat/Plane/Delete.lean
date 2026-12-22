import DFlat.Level

/-! Cut through the triangles at the boundary of a connected set I. Each
dart of the cut points from I to its complement. Consecutive crossings
meet the same face. This avoids imposing injectivity on ring vertices. -/
namespace DFlat.Plane
open Outside

variable {n e f : Nat} {G : Rotation n e f} {I : Fin (n+1) → Prop}

def delete {V : Type} (H : V → V → Prop) (I : V → Prop) (u v : V) :=
  H u v ∧ ¬ I u ∧ ¬ I v

private theorem restrict_path {V : Type} {H : V → V → Prop} {I A : V → Prop} {u v : V}
    (p : Inside (delete H I) A u v) (hu : ¬ I u) :
    ¬ I v ∧ Inside H (fun x => A x ∧ ¬ I x) u v := by
  suffices (¬ I u → ¬ I v ∧ Inside H (fun x => A x ∧ ¬ I x) u v) ∧
      (¬ I v → ¬ I u ∧ Inside H (fun x => A x ∧ ¬ I x) v u) from this.1 hu
  clear hu
  induction p with
  | stay h => exact ⟨fun j => ⟨j,.stay ⟨h,j⟩⟩,fun j => ⟨j,.stay ⟨h,j⟩⟩⟩
  | edge h a b =>
    have q := Inside.edge (H := H) (A := fun x => A x ∧ ¬ I x)
      h.1 ⟨a,h.2.1⟩ ⟨b,h.2.2⟩
    exact ⟨fun _ => ⟨h.2.2,q⟩,fun _ => ⟨h.2.1,q.rev⟩⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh =>
    constructor
    · intro h
      obtain ⟨i,p⟩ := ih.1 h
      obtain ⟨j,q⟩ := jh.1 i
      exact ⟨j,p.trans q⟩
    · intro h
      obtain ⟨i,p⟩ := jh.2 h
      obtain ⟨j,q⟩ := ih.2 i
      exact ⟨j,p.trans q⟩

namespace Rotation
def Crossing (G : Rotation n e f) (I : Fin (n+1) → Prop) (a : Dart e) :=
  I (G.tail a) ∧ ¬ I (G.head a)

def Thread (G : Rotation n e f) : List (Dart e) → Prop
  | [] | [_] => True
  | a::b::ds => G.face a = G.face (rev b) ∧ G.Thread (b::ds)

theorem Thread.tail {ds : List (Dart e)} {a : Dart e} (h : G.Thread (a::ds)) :
    G.Thread ds := by
  cases ds with
  | nil => trivial
  | cons b ds => exact h.2

private theorem split_at {α : Type} {x : α} {xs ys : List α} (h : (x::xs).Sublist ys) :
    ∃ p q, ys = p ++ x :: q ∧ xs.Sublist q := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    rcases List.sublist_cons_iff.mp h with old|⟨l,eq,h'⟩
    · obtain ⟨p,q,rfl,hq⟩ := ih old
      exact ⟨a::p,q,rfl,hq⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨[],ys,rfl,h'⟩

private theorem Thread.trim {ds : List (Dart e)} (pre : List (Dart e))
    (h : G.Thread (pre ++ ds)) : G.Thread ds := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (Thread.tail (a := a) h)

private theorem Thread.transport {b c : Dart e} {l t : List (Dart e)}
    (h : G.Thread (b :: (l ++ c :: t))) (y : Bits (f+1))
    (clear : ∀ x ∈ l, y (G.face (rev x)) = y (G.face x)) :
    y (G.face b) = y (G.face (rev c)) := by
  induction l generalizing b with
  | nil => exact congrArg y h.1
  | cons x l ih =>
    rw [List.cons_append,Thread] at h
    exact (congrArg y h.1).trans ((clear x (by simp)).trans
      (ih h.2 (fun z hz => clear z (List.mem_cons_of_mem _ hz))))

private theorem Crossing.eq_index {a b : Dart e} (ha : G.Crossing I a)
    (hb : G.Crossing I b) : a.1 = b.1 ↔ a = b := by
  refine ⟨fun h => ?_,fun h => congrArg Prod.fst h⟩
  have nr : a ≠ rev b := fun h => hb.2 (show I (G.tail (rev b)) by rw [← h]; exact ha.1)
  obtain ⟨i,x⟩ := a
  obtain ⟨j,z⟩ := b
  change i = j at h
  subst j
  cases x <;> cases z <;> first | rfl | exact False.elim (nr rfl)

/-- Close the A-path by an interior path and two crossing edges. Every
other crossing edge has zero coefficient. The resulting cycle has no
edge incident with a vertex of the disjoint exterior B-path. -/
private theorem closing_cut (s : G.Spherical) (inside : Connected G.H I)
    {A B : Fin (n+1) → Prop} (dis : ∀ v, A v → B v → False)
    {a c : Dart e} (ha : G.Crossing I a) (hc : G.Crossing I c)
    (aa : A (G.head a)) (ac : A (G.head c))
    (path : Inside (delete G.H I) A (G.head a) (G.head c)) :
    ∃ y : Bits (f+1),
      (∀ x, G.Crossing I x → (y (G.face x) ^^ y (G.face (rev x))) =
        (decide (x=a) ^^ decide (x=c))) ∧
      ∀ x, B (G.tail x) ∧ ¬ I (G.tail x) → y (G.face x) = y (G.face (rev x)) := by
  obtain ⟨p,hp,pp⟩ := G.edge_set (inside _ _ ha.1 hc.1)
  obtain ⟨q,hq,qq⟩ := G.edge_set (restrict_path path ha.2).2
  let z := fun i => (p i ^^ q i) ^^ (decide (i=a.1) ^^ decide (i=c.1))
  have even (i) : G.boundary z i = false := by
    unfold z
    rw [G.boundary_add,G.boundary_add,G.boundary_add,G.boundary_single a,
      G.boundary_single c,hp,hq,incident,incident,xor_pair (decide (G.tail a=i))
        (decide (G.tail c=i)),Bool.xor_self]
  obtain ⟨y,hy⟩ := G.even_is_cut s z even
  have val (x : Dart e) : (y (G.face x) ^^ y (G.face (rev x))) = z x.1 := by
    have h := congrFun hy x.1
    unfold cut at h
    rwa [across_rev _ x] at h
  refine ⟨y,?_,?_⟩
  · intro x hx
    have p0 : p x.1 = false := pp (rev x) hx.2
    have q0 : q x.1 = false := qq x (fun h => h.2 hx.1)
    rw [val]
    simp only [z,p0,q0,Bool.false_xor,hx.eq_index ha,hx.eq_index hc]
  · intro x h
    have away (b : Dart e) (hb : G.Crossing I b) (ab : A (G.head b)) : x.1 ≠ b.1 := by
      intro eq
      have e : x = b ∨ x = rev b := by
        obtain ⟨i,t⟩ := x
        obtain ⟨j,u⟩ := b
        change i=j at eq
        subst j
        cases t <;> cases u <;> simp [rev]
      rcases e with rfl | rfl
      · exact h.2 hb.1
      · exact dis _ ab h.1
    have eq := val x
    have q0 := qq x (fun h' => dis _ h'.1 h.1)
    simpa [z,pp x h.2,q0,away a ha aa,away c hc ac] using eq

private theorem separated {ds : List (Dart e)} (s : G.Spherical)
    (hI : Connected G.H I) (cut : ∀ u ∈ ds, G.Crossing I u)
    (nd : ds.Nodup) (t : G.Thread ds)
    {A B : Fin (n+1) → Prop} (ca : Connected (delete G.H I) A)
    (cb : Connected (delete G.H I) B) (dis : ∀ v, A v → B v → False)
    {a b c d : Dart e} (sub : [a,b,c,d].Sublist ds)
    (ha : A (G.head a)) (hb : B (G.head b)) (hc : A (G.head c)) (hd : B (G.head d)) :
    False := by
  have cr (x) (hx : x ∈ [a,b,c,d]) := cut x (sub.subset hx)
  obtain ⟨y,cross,free⟩ := closing_cut s hI dis (cr a (by simp)) (cr c (by simp))
    ha hc (ca _ _ ha hc)
  let paint := fun x => y (G.face x)
  have pb := (restrict_path (cb _ _ hb hd) (cr b (by simp)).2).2
  have eq := G.propagate (g := paint) free
    (fun x h => by simp only [paint,G.stays]; exact free x h)
    pb (rev b) (rev d) rfl rfl
  have bm := free (rev b) ⟨hb,(cr b (by simp)).2⟩
  rw [rev_rev] at bm
  change y (G.face (rev b)) = y (G.face (rev d)) at eq
  rw [bm] at eq
  obtain ⟨pre,xs,rfl,h1⟩ := split_at sub
  obtain ⟨p,ys,rfl,h2⟩ := split_at h1
  obtain ⟨l,zs,rfl,h3⟩ := split_at h2
  obtain ⟨r,tail,rfl,_⟩ := split_at h3
  have chain := (t.trim pre).tail.trim p
  have first := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1)
  have second := List.nodup_cons.mp (List.nodup_append.mp first.2).2.1
  have third := List.nodup_append.mp second.2
  have fourth := List.nodup_cons.mp third.2.1
  have ac : c ≠ a := by intro h; apply first.1; rw [← h]; simp
  have toggle := cross c (cr c (by simp))
  simp [ac] at toggle
  have left : y (G.face b) = y (G.face (rev c)) := by
    apply chain.transport y
    intro x hx
    have na : x ≠ a := by intro h; apply first.1; rw [← h]; simp [hx]
    have nc := third.2.2 x hx c (by simp)
    have q := cross x (cut x (by simp [hx]))
    symm
    simpa [na,nc] using q
  have right : y (G.face c) = y (G.face (rev d)) := by
    apply (chain.tail.trim l).transport y
    intro x hx
    have na : x ≠ a := by intro h; apply first.1; rw [← h]; simp [hx]
    have nc : x ≠ c := by intro h; apply fourth.1; rw [← h]; simp [hx]
    have q := cross x (cut x (by simp [hx]))
    symm
    simpa [na,nc] using q
  rw [← left,right,eq] at toggle
  simp at toggle

/-- The heads of any subsequence of the cut, read in order, cannot
alternate between disjoint connected sets after deletion. -/
theorem deletion_order {ds : List (Dart e)} (s : G.Spherical)
    (hI : Connected G.H I) (cut : ∀ u ∈ ds, G.Crossing I u)
    (nd : ds.Nodup) (t : G.Thread ds) {es : List (Fin (n+1) × Fin (n+1))}
    (order : (es.map Prod.snd).Sublist (ds.map G.head)) :
    DiskOrder (delete G.H I) es := by
  intro A B ca cb dis a b c d sub ha hb hc hd
  obtain ⟨l,hs,eq⟩ := List.sublist_map_iff.mp ((sub.map Prod.snd).trans order)
  obtain _|⟨u,_|⟨v,_|⟨w,_|⟨z,_|⟨_,_⟩⟩⟩⟩⟩ := l <;>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at eq
  obtain ⟨e1,e2,e3,e4,_⟩ := eq
  exact separated s hI cut nd t ca cb dis hs (e1.symm ▸ ha) (e2.symm ▸ hb)
    (e3.symm ▸ hc) (e4.symm ▸ hd)

end Rotation
end DFlat.Plane
