import DFlat.Structure.Obstruction
import DFlat.Structure.Chord

namespace DFlat.Structure
open Plane Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {g : Trace.Patch}
    {v : Nat → Fin (n+1)} {ds : List (Dart e)} {u w : Nat} {xs : List Nat}

private theorem occupied (t : G.Triangulated) (star : Stars g G v) (cap : Narrow g)
    (shortest : ShortestExtra g G v u w (xs.length-1)) (path : ChordPath g G v u w xs)
    (ht : ds.map G.tail = xs.map v) (hh : ds.map G.head = (xs.tail ++ [u]).map v)
    (side : G.Sides ds) (q : Bool) : side.occupied q := by
  cases path with
  | @triangle a ha ua aw nd =>
    obtain _|⟨i,_|⟨j,_|⟨k,_|⟨_,_⟩⟩⟩⟩ := ds <;>
      simp only [List.map_cons,List.map_nil,List.tail_cons,List.cons_append,List.nil_append,
        List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at ht hh
    obtain ⟨ti,tj,tk,_⟩ := ht
    obtain ⟨hi,hj,hk,_⟩ := hh
    have edgei := at_edge t q ti hi
    unfold AtEdge at edgei
    have ne := star.missing ha aw shortest.missing (star.side shortest.left ha ua q ti hi)
    have sidei := onSide_of side q (d := i) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,List.mem_cons,List.not_mem_nil]
      grind)
    exact ⟨_,sidei.1,sidei.2,by simp⟩
  | @square a b ha hb ua ab bw nd ub aw =>
    obtain _|⟨i,_|⟨j,_|⟨k,_|⟨l,_|⟨_,_⟩⟩⟩⟩⟩ := ds <;>
      simp only [List.map_cons,List.map_nil,List.tail_cons,List.cons_append,List.nil_append,
        List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at ht hh
    obtain ⟨ti,tj,tk,tl,_⟩ := ht
    obtain ⟨hi,hj,hk,hl,_⟩ := hh
    have edgei := at_edge t q ti hi
    unfold AtEdge at edgei
    have sidei := onSide_of side q (d := i) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,tl,List.mem_cons,List.not_mem_nil]
      grind)
    exact ⟨_,sidei.1,sidei.2,by simp⟩
  | @pentagon a b c ha hb hc ua ab bc cw nd ub uc ac aw bw far _ =>
    obtain _|⟨i,_|⟨j,_|⟨k,_|⟨l,_|⟨m,_|⟨_,_⟩⟩⟩⟩⟩⟩ := ds <;>
      simp only [List.map_cons,List.map_nil,List.tail_cons,List.cons_append,List.nil_append,
        List.cons.injEq,List.cons_ne_nil,reduceCtorEq,and_false] at ht hh
    obtain ⟨ti,tj,tk,tl,tm,_⟩ := ht
    obtain ⟨hi,hj,hk,hl,hm,_⟩ := hh
    have edgei := at_edge t q ti hi
    unfold AtEdge at edgei
    have sidei := onSide_of side q (d := i) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,tl,tm,List.mem_cons,List.not_mem_nil]
      grind)
    have edgej := at_edge t q tj hj
    unfold AtEdge at edgej
    have sidej := onSide_of side q (d := j) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,tl,tm,List.mem_cons,List.not_mem_nil]
      grind)
    have edgek := at_edge t q tk hk
    unfold AtEdge at edgek
    have sidek := onSide_of side q (d := k) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,tl,tm,List.mem_cons,List.not_mem_nil]
      grind)
    have edgel := at_edge t q tl hl
    unfold AtEdge at edgel
    have sidel := onSide_of side q (d := l) (by simp) (by
      simp only [off,List.map_cons,List.map_nil,ti,tj,tk,tl,tm,List.mem_cons,List.not_mem_nil]
      grind)
    apply occupied_four sidei sidej sidek sidel
    intro x y z
    have ab' := star.side ha hb ab q tj hj
    have bc' := star.side hb hc bc q tk hk
    have cw' := star.side hc shortest.right cw q tl hl
    rw [x] at ab'
    rw [y] at bc'
    rw [z] at cw'
    exact star.no_fan cap shortest.left ha hb hc shortest.right nd far
      (star.side shortest.left ha ua q ti hi) ab' bc' cw'

/-- Catalogue version of Lemma 3.1. No assumption of inducedness or
of injectivity of the entire ring is needed. -/
theorem induced_or_obstruction (t : G.Triangulated) (m : InternalMap g G v)
    (star : Stars g G v) (cap : Narrow g)
    (diam : BoundedDiameter g 4) (crit : PathCriterion g) :
    Reflects g G v ∨ ∃ ds, G.Obstructing ds ∧
      ∀ x ∈ ds.map G.tail, interior g v x := by
  by_cases p : Reflects g G v
  · exact .inl p
  obtain ⟨u,w,xs,ds,shortest,path,cycle,ht,hh⟩ := find_chord t m diam crit p
  obtain ⟨s,ex⟩ := cycle.sideExact t.sphere
  refine .inr ⟨ds,⟨cycle,?_,s,ex,occupied t star cap shortest path ht hh s⟩,?_⟩
  · have eq := congrArg List.length ht
    rw [List.length_map,List.length_map] at eq
    rw [eq]
    exact path.lengths.2
  · rw [ht]
    intro x hx
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hx
    have hi := path.internal shortest i h
    exact ⟨i,hi.1,hi.2,rfl⟩

end DFlat.Structure
