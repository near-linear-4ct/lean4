import DFlat.Plane.CutSideFanLabels

/-!
Triangulate one side of a chordless quadrilateral or pentagon with
the fan from a prescribed boundary vertex. Construct the uncapped
side once, then insert one or two fresh diagonals. In particular the
recursion does not retain the temporary vertex from the capped side.
-/
namespace DFlat.Plane.Rotation.Sides
open Border DFlat.Plane.Rotation.Insert
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

structure FanSide (s : G.Sides ds) (q : Bool) (x : Fin (n+1)) where
  edges : Nat
  faces : Nat
  graph : Rotation (V s q) edges faces
  labels : Cut.Index (s.vertices q) (V s q+1)
  tri : graph.Triangulated
  smaller : V s q+1 < n+1
  count : edges + 3 = (s.edgeIds q).length + ds.length
  keeps : ∀ u v, s.restrict q u v → graph.H (labels.key u) (labels.key v)
  fan : ∀ y ∈ ds.map G.tail, y ≠ x → graph.H (labels.key x) (labels.key y)
  only : ∀ u v, graph.H u v → G.H (labels.read u) (labels.read v) ∨
    (labels.read u = x ∧ labels.read v ∈ ds.map G.tail) ∨
    (labels.read v = x ∧ labels.read u ∈ ds.map G.tail)
  retained : ∀ d, s.on q d → graph.Triangle (labels.key (G.tail d))
    (labels.key (G.head d)) (labels.key (G.opposite d))

theorem fill_fan (s : G.Sides ds) (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (occ : ∀ b, s.occupied b)
    (len : ds.length = 4 ∨ ds.length = 5)
    (q : Bool) (x : Fin (n+1)) (hx : x ∈ ds.map G.tail) : Nonempty (s.FanSide q x) := by
  obtain ⟨z⟩ := names s cy q
  obtain ⟨r⟩ := cy.rim q
  let B := z.bare r cy free ex
  obtain ⟨a,ha⟩ := z.corner_start r hx
  let b := r.move x
  let j := r.move b
  let k := r.move j
  let l := r.move k
  have mb : b ∈ ds.map G.tail := r.on_cycle cy hx
  have mj : j ∈ ds.map G.tail := r.on_cycle cy mb
  have mk : k ∈ ds.map G.tail := r.on_cycle cy mj
  have ml : l ∈ ds.map G.tail := r.on_cycle cy mk
  have hb := z.corner_next r cy free ex ha
  have hj := z.corner_next r cy free ex hb
  have hk := z.corner_next r cy free ex hj
  have hl := z.corner_next r cy free ex hk
  have xh : B.head a = z.v.key x := z.corner_head r cy free ex ha
  have bh : B.head (B.step a) = z.v.key b := z.corner_head r cy free ex hb
  have jh : B.head (c B a) = z.v.key j := z.corner_head r cy free ex hj
  have kh : B.head (d B a) = z.v.key k := z.corner_head r cy free ex hk
  have lh : B.head (B.step (d B a)) = z.v.key l := z.corner_head r cy free ex hl
  have order : 4 ≤ V s q + 1 := by
    have := (s.shorter cy occ q).1
    unfold V
    omega
  have small : V s q + 1 < n+1 := by
    have := s.shorter cy occ q
    unfold V
    omega
  have sz := (s.edge_formula t cy free ex q).2
  have simple : B.Simple := z.simple r cy free ex t
  have sphere : B.Spherical := z.sphere r cy free ex t
  have keep (u v) (h : s.restrict q u v) : B.H (z.v.key u) (z.v.key v) :=
    (z.old_adj r cy free ex h.2.1 h.2.2).mpr h.1
  have orig (u v) (h : B.H u v) : G.H (z.v.read u) (z.v.read v) :=
    ((z.adjacent free u v).mp h).1
  have spoke (y) (m : y ∈ ds.map G.tail) (h : G.H x y) :
      B.H (z.v.key x) (z.v.key y) := keep _ _ ⟨h,.inl hx,.inl m⟩
  have add {y} (m : y ∈ ds.map G.tail) {u v}
      (h : Fan.extra (z.v.key x) (z.v.key y) u v) :
      (z.v.read u = x ∧ z.v.read v ∈ ds.map G.tail) ∨
      (z.v.read v = x ∧ z.v.read u ∈ ds.map G.tail) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [z.read_old (.inl hx),z.read_old (.inl m)]
    · exact .inl ⟨rfl,m⟩
    · exact .inr ⟨rfl,m⟩
  have nd4 : [x,b,j,k].Nodup := r.seq4 cy (by omega) hx
  have fresh : ¬B.H (B.head a) (B.head (c B a)) := by
    rw [xh,jh,z.old_adj r cy free ex (.inl hx) (.inl mj),r.adjacent free hx mj]
    change ¬(b=j ∨ k=x)
    simp [not_or] at nd4
    grind
  rcases len with four|five
  · obtain ⟨_,last,cover⟩ := r.fourth (a:=x) (b:=b) (c:=j) (d:=k) cy four hx rfl rfl rfl
    have nd : [B.head a,B.head (B.step a),B.head (c B a),B.head (d B a)].Nodup := by
      rw [xh,bh,jh,kh]
      exact z.key_nodup nd4 (by simp [List.cons_subset,hx,mb,mj,mk])
    have size : E s q + 1 = 3 * (V s q + 1) - 6 := by unfold E V at *;omega
    obtain ⟨M,hM,stay,adj⟩ := Fan.four simple sphere order size nd fresh
    rw [xh,jh] at adj
    refine ⟨_,_,M,z.v,hM,small,by unfold E;omega,?_,?_,?_,z.retained r cy free ex ha stay⟩
    · exact fun u v h => (adj _ _).mpr (.inl (keep u v h))
    · intro y m ne
      apply (adj _ _).mpr
      have which := cover y m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with h|h|h|h
      · contradiction
      · rw [h];exact .inl (spoke b mb (r.next_adj hx))
      · rw [h];exact .inr (.inl ⟨rfl,rfl⟩)
      · rw [h];exact .inl (spoke k mk ((r.adjacent free hx mk).mpr (.inr last)))
    · exact fun u v h => (adj _ _).mp h |>.imp (orig u v) (add mj)
  · obtain ⟨nd5,last,cover⟩ := r.fifth (a:=x) (b:=b) (c:=j) (d:=k) (z:=l) cy five hx rfl rfl rfl rfl
    have fresh2 : ¬B.H (B.head a) (B.head (d B a)) := by
      rw [xh,kh,z.old_adj r cy free ex (.inl hx) (.inl mk),r.adjacent free hx mk]
      change ¬(b=k ∨ l=x)
      simp [not_or] at nd5
      grind
    have nd : [B.head a,B.head (B.step a),B.head (c B a),B.head (d B a),B.head (B.step (d B a))].Nodup := by
      rw [xh,bh,jh,kh,lh]
      exact z.key_nodup nd5 (by simp [List.cons_subset,hx,mb,mj,mk,ml])
    have size : E s q + 2 = 3 * (V s q + 1) - 6 := by unfold E V at *;omega
    obtain ⟨M,hM,stay,adj⟩ := Fan.five simple sphere order size nd fresh fresh2
    rw [xh,jh,kh] at adj
    refine ⟨_,_,M,z.v,hM,small,by unfold E;omega,?_,?_,?_,z.retained r cy free ex ha stay⟩
    · exact fun u v h => (adj _ _).mpr (.inl (keep u v h))
    · intro y m ne
      apply (adj _ _).mpr
      have which := cover y m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with h|h|h|h|h
      · contradiction
      · rw [h];exact .inl (spoke b mb (r.next_adj hx))
      · rw [h];exact .inr (.inl (.inl ⟨rfl,rfl⟩))
      · rw [h];exact .inr (.inr (.inl ⟨rfl,rfl⟩))
      · rw [h];exact .inl (spoke l ml ((r.adjacent free hx ml).mpr (.inr last)))
    · exact fun u v h => (adj _ _).mp h |>.imp (orig u v) (fun k => k.elim (add mj) (add mk))

theorem fan (s : G.Sides ds) (t : G.Triangulated) (cy : G.Cycle ds)
    (free : G.Chordless ds) (ex : s.Exact) (occ : ∀ b, s.occupied b)
    (len : ds.length = 4 ∨ ds.length = 5) (q : Bool) (x : Fin (n+1)) (hx : x ∈ ds.map G.tail) :
    ∃ m k l, ∃ M : Rotation m k l, M.Triangulated ∧ m+1 < n+1 ∧
      ∃ p : Fin (n+1) → Fin (m+1),
        (∀ u v, s.region q u → s.region q v → p u = p v → u=v) ∧
        (∀ u v, s.restrict q u v → M.H (p u) (p v)) ∧
        (∀ y ∈ ds.map G.tail, y ≠ x → M.H (p x) (p y)) := by
  obtain ⟨p⟩ := s.fill_fan t cy free ex occ len q x hx
  refine ⟨_,_,_,p.graph,p.tri,p.smaller,p.labels.key,?_,p.keeps,p.fan⟩
  intro u v a b e
  simpa only [p.labels.read_key _ (s.mem_vertices.mpr a),p.labels.read_key _ (s.mem_vertices.mpr b)]
    using congrArg p.labels.read e

#print axioms fan
end DFlat.Plane.Rotation.Sides
