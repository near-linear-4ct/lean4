import DFlat.Plane.Board
import DFlat.Plane.CellMap

/-! Number an existing face starting at a prescribed dart. This keeps the
chosen fan vertex at local position zero. -/
namespace DFlat.Plane.Rotation.Laminar
open Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop} {j : Fin (l+1)}

private theorem along_pair {ds : List (Dart e)} {a b : Dart e} (walk : G.Along a ds b)
    (i : Nat) {x y : Dart e} (here : (a::ds)[i]? = some x) (after : (a::ds)[i+1]? = some y) :
    G.step x = y := by
  induction ds generalizing a i x y with
  | nil =>
    rw [List.getElem?_eq_none (by simp : [a].length ≤ i+1)] at after
    contradiction
  | cons z ds ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at here after
      subst x y
      exact walk.1
    | succ i =>
      exact ih walk.2 i (by simpa only [List.getElem?_cons_succ] using here)
        (by simpa only [List.getElem?_cons_succ] using after)

private theorem get_congr {α : Type} {xs : List α} {i j : Nat}
    {hi : i < xs.length} {hj : j < xs.length} (eq : i = j) : xs[i] = xs[j] := by
  subst j
  rfl

private theorem face_next {xs : List (Dart e)} (face : G.Face xs) (i : Nat) (hi : i < xs.length) :
    G.step xs[i] = xs[(i+1)%xs.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨_,a,ds,rfl,walk⟩ := face
  let l := a::ds
  change i < l.length at hi
  have pos : 0 < l.length := by simp [l]
  have here : (l ++ [a])[i]? = some l[i] :=
    (List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi)
  have after : (l ++ [a])[i+1]? = some (l[(i+1)%l.length]'(Nat.mod_lt _ pos)) := by
    by_cases h : i+1 < l.length
    · exact ((List.getElem?_append_left h).trans (List.getElem?_eq_getElem h)).trans
        (congrArg some (get_congr (Nat.mod_eq_of_lt h).symm))
    · have eq : i+1 = l.length := by omega
      have first : l[0] = a := rfl
      have endRead : (l ++ [a])[i+1]? = some a := by
        rw [eq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
        rfl
      exact endRead.trans (congrArg some (first.symm.trans (get_congr (by rw [eq,Nat.mod_self]))))
  exact along_pair walk i here after

private theorem shift_value {n z i : Nat} (hz : z < n) (hi : i < n) :
    (z+i)%n = if z+i < n then z+i else z+i-n := by
  by_cases low : z+i < n
  · rw [ite_eq_left low,Nat.mod_eq_of_lt low]
  · rw [ite_eq_right low,Nat.mod_eq_sub_mod (Nat.le_of_not_lt low),Nat.mod_eq_of_lt (by omega)]

private theorem shift_inj {n z i j : Nat} (hz : z < n) (hi : i < n) (hj : j < n)
    (eq : (z+i)%n = (z+j)%n) : i = j := by
  rw [shift_value hz hi,shift_value hz hj] at eq
  split at eq <;> split at eq <;> omega

private theorem shift_onto {n z j : Nat} (hz : z < n) (hj : j < n) :
    ∃ i < n, (z+i)%n = j := by
  by_cases low : z ≤ j
  · refine ⟨j-z,by omega,?_⟩
    rw [show z+(j-z) = j by omega,Nat.mod_eq_of_lt hj]
  · refine ⟨n+j-z,by omega,?_⟩
    rw [show z+(n+j-z) = n+j by omega,Nat.mod_eq_sub_mod (by omega),
      show n+j-n = j by omega,Nat.mod_eq_of_lt hj]

private theorem tail_inj (xs : List (Dart k)) (nd : (xs.map H.tail).Nodup)
    {a b : Dart k} (ha : a ∈ xs) (hb : b ∈ xs) (eq : H.tail a = H.tail b) : a = b := by
  obtain ⟨i,hi,ea⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,eb⟩ := List.mem_iff_getElem.mp hb
  have u : i < (xs.map H.tail).length := by simpa using hi
  have w : j < (xs.map H.tail).length := by simpa using hj
  have tails : (xs.map H.tail)[i] = (xs.map H.tail)[j] := by
    simp only [List.getElem_map,ea,eb,eq]
  obtain rfl := nd.getElem_inj.mp tails
  exact ea.symm.trans eb

private theorem polygon_of_list {xs : List (Dart k)} (face : H.Face xs)
    (faces : ∀ d, H.face d = j ↔ d ∈ xs) (nd : (xs.map H.tail).Nodup)
    (free : ∀ x ∈ xs, ∀ y ∈ xs, H.H (H.tail x) (H.tail y) → H.step x = y ∨ H.step y = x)
    (kind : Kind) (size : rim kind = xs.length) {a : Dart k} (on : H.face a = j) :
    ∃ p : Polygon H j kind, p.dart 0 = a := by
  obtain ⟨start,hs,first⟩ := List.mem_iff_getElem.mp ((faces a).mp on)
  have pos : 0 < xs.length := by omega
  let dartAt (i : Nat) : Dart k := xs[(start+i)%xs.length]'(Nat.mod_lt _ pos)
  have mem (i) : dartAt i ∈ xs := List.getElem_mem _
  have next (i) : H.step (dartAt i) = dartAt (successor kind i) := by
    have turn : (start+successor kind i)%xs.length = (((start+i)%xs.length)+1)%xs.length := by
      unfold successor
      rw [size,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
    exact (face_next face _ (Nat.mod_lt _ pos)).trans (get_congr turn.symm)
  have simple (i l) (hi : i < rim kind) (hl : l < rim kind)
      (same : H.tail (dartAt i) = H.tail (dartAt l)) : i = l := by
    rw [size] at hi hl
    have eq := tail_inj xs nd (mem i) (mem l) same
    exact shift_inj hs hi hl (face.1.getElem_inj.mp eq)
  have onto (d) (hd : H.face d = j) : ∃ i < rim kind, dartAt i = d := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((faces d).mp hd)
    obtain ⟨i,hi,shift⟩ := shift_onto hs hj
    refine ⟨i,by rwa [size],?_⟩
    exact (get_congr shift).trans eq
  have chords (i l) (hi : i < rim kind) (hl : l < rim kind)
      (edge : H.H (H.tail (dartAt i)) (H.tail (dartAt l))) :
      successor kind i = l ∨ successor kind l = i := by
    have positive : 0 < rim kind := by rwa [size]
    rcases free _ (mem i) _ (mem l) edge with forward|backward
    · exact .inl (simple _ _ (Nat.mod_lt _ positive) hl (congrArg H.tail ((next i).symm.trans forward)))
    · exact .inr (simple _ _ (Nat.mod_lt _ positive) hi (congrArg H.tail ((next l).symm.trans backward)))
  refine ⟨⟨dartAt,fun i _ => (faces _).mpr (mem i),onto,fun i _ => next i,simple,chords⟩,?_⟩
  exact (get_congr (by rw [Nat.add_zero,Nat.mod_eq_of_lt hs])).trans first

private theorem oriented_tail_nodup {ds : List (Dart e)} (cy : G.Cycle ds) (q : Bool) :
    ((orientedRing ds q).map G.tail).Nodup := by
  cases q
  · exact cy.simple
  · change ((ds.reverse.map rev).map G.tail).Nodup
    rw [List.map_map,List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr (cy.head_perm.nodup_iff.mpr cy.simple)

theorem BoundaryFace.polygon {r : G.Restriction H v keep} {ds : List (Dart e)} {q : Bool}
    (b : BoundaryFace r ds q j) (_simple : H.Simple) (cy : G.Cycle ds) (free : G.Chordless ds)
    (kind : Kind) (size : rim kind = ds.length) {a : Dart k} (on : H.face a = j) :
    ∃ p : Polygon H j kind, p.dart 0 = a := by
  obtain ⟨xs,face,lifts,faces⟩ := b
  have length := congrArg List.length lifts
  rw [List.length_map,orientedRing_length] at length
  have nd : (xs.map H.tail).Nodup := by
    have n : ((xs.map r.lift).map G.tail).Nodup := by rw [lifts]; exact oriented_tail_nodup cy q
    rw [List.map_map] at n
    have eq : G.tail ∘ r.lift = v ∘ H.tail := funext r.tail
    rw [eq,← List.map_map] at n
    exact (List.pairwise_map.mp n).imp (fun ne eq => ne (congrArg v eq))
  apply polygon_of_list face faces nd _ kind (size.trans length.symm) on
  intro x hx y hy adj
  obtain ⟨d,start,finish⟩ := adj
  change H.head d = H.tail y at finish
  have ring (z : Dart k) (hz : z ∈ xs) : G.tail (r.lift z) ∈ ds.map G.tail :=
    ((mem_orientedRing.mp (lifts ▸ List.mem_map_of_mem hz)).nodes cy).1
  have cstart : G.tail (r.lift d) = G.tail (r.lift x) := by rw [r.tail,r.tail,start]
  have cfinish : G.head (r.lift d) = G.tail (r.lift y) := by rw [r.head,r.tail,finish]
  have old := free (r.lift d) (cstart.symm ▸ ring x hx) (cfinish.symm ▸ ring y hy)
  have either : outer ds q (r.lift d) ∨ outer ds q (r.lift (rev d)) := by
    cases q
    · exact old
    · simpa [outer] using old.symm
  have fromOuter (d : Dart k) (h : outer ds q (r.lift d)) : d ∈ xs := by
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (lifts.symm ▸ mem_orientedRing.mpr h)
    exact r.lift_inj eq ▸ hu
  have adjacent {x y d : Dart k} (hx : x ∈ xs) (hy : y ∈ xs)
      (tail : H.tail d = H.tail x) (head : H.head d = H.tail y) (hd : d ∈ xs) :
      H.step x = y := by
    have link := tail_inj xs nd hd hx tail
    subst d
    apply tail_inj xs nd ((faces _).mp ((H.stays x).trans ((faces x).mpr hx))) hy
    exact (H.follows x).trans head
  rcases either with h|h
  · exact .inl (adjacent hx hy start finish (fromOuter _ h))
  · exact .inr (adjacent hy hx finish (by simpa only [head,rev_rev] using start) (fromOuter _ h))

theorem RetainedTriangle.polygon {r : G.Restriction H v keep} (b : RetainedTriangle r j)
    (simple : H.Simple) {a : Dart k} (on : H.face a = j) : ∃ p : Polygon H j 0, p.dart 0 = a := by
  obtain ⟨d,_,face,_,_,faces⟩ := b
  let xs := [d,H.step d,H.step (H.step d)]
  have close : H.step (H.step (H.step d)) = d := by simpa using face_next face 2 (by simp)
  have ne (d : Dart k) : H.tail d ≠ H.tail (H.step d) := by
    rw [H.follows]
    exact simple.noLoop d
  have longer : H.tail d ≠ H.tail (H.step (H.step d)) := by
    have eq := ne (H.step (H.step d))
    rw [close] at eq
    exact eq.symm
  have nd : (xs.map H.tail).Nodup := by simp [xs,ne,longer]
  apply polygon_of_list face faces nd _ 0 rfl on
  intro x hx y hy adj
  have different : x ≠ y := by
    rintro rfl
    obtain ⟨u,l,r⟩ := adj
    exact simple.noLoop u (l.trans r.symm)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    <;> first | exact (different rfl).elim | exact .inl rfl | exact .inr rfl |
      exact .inl close | exact .inr close

end DFlat.Plane.Rotation.Laminar
