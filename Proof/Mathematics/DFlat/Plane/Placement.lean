import DFlat.Plane.Strip
import DFlat.Structure.Belt

/-! From local data at the vertices of a completed configuration to
deletion and restoration. The caller supplies no global separation
property and no drawing of the deleted graph. -/
namespace DFlat.Plane.Rotation
open Trace Structure Outside
variable {n e f : Nat} {G : Rotation n e f} {g : Patch}
  {v : Nat → Fin (n+1)} {s : Spoke} {l : List Spoke}

def interior (g : Patch) (v : Nat → Fin (n+1)) (a : Fin (n+1)) :=
  ∃ i, g.ring ≤ i ∧ i < g.ring + g.inner ∧ v i = a

/-- On the completion only the original interior vertices are required
to have distinct images. Their stars are local bijections, and the
original interior has no chords in the host graph. -/
structure Placement (G : Rotation n e f) (g : Patch) (v : Nat → Fin (n+1)) : Prop where
  inj : ∀ i j, Internal g i → Internal g j → v i = v j → i = j
  induced : ∀ i j, Internal g i → Internal g j → G.H (v i) (v j) → adjacent g i j
  star : ∀ i, Internal g i → ∀ y, G.H (v i) y ↔
    ∃ j, j < g.ring+g.inner ∧ adjacent g i j ∧ v j = y
  distinct : ∀ i j k, Internal g i → adjacent g i j → adjacent g i k → v j = v k → j = k

/-- The orientation test at each specified triangle is local. The dart xy
is followed on its face by the dart to z. -/
def Triangle (G : Rotation n e f) (x y z : Fin (n+1)) : Prop :=
  ∃ d, G.tail d = x ∧ G.head d = y ∧ G.head (G.step d) = z

def Oriented (G : Rotation n e f) (v : Nat → Fin (n+1)) (x : Spoke) : List Spoke → Prop
  | [] => True
  | y::ys => G.Triangle (v x.1) (v x.2) (v (if x.2 = y.2 then y.1 else y.2)) ∧
      G.Oriented v y ys

structure Triangles (G : Rotation n e f) : Prop where
  simple : ∀ a b, G.tail a = G.tail b → G.head a = G.head b → a = b
  tri : ∀ a, G.step (G.step (G.step a)) = a

theorem Triangles.mirror (t : G.Triangles) : G.mirror.Triangles := by
  refine ⟨t.simple,?_⟩
  intro a
  have inv (x) : G.prev x = G.step (G.step x) :=
    G.injective _ _ ((G.step_prev _).trans (t.tri _).symm)
  simp only [mirror_step,rev_rev,inv,t.tri]

namespace Placement
variable (p : G.Placement g v)
include p

theorem outside {x : Spoke} (h : joins g x) : ¬ interior g v (v x.2) := by
  rintro ⟨k,hk,hb,he⟩
  have edge := (p.star _ h.1 _).mpr ⟨x.2,by have := h.2.1; omega,h.2.2,rfl⟩
  rw [← he] at edge
  have eq := p.distinct _ _ _ h.1 (p.induced _ _ h.1 ⟨hk,hb⟩ edge) h.2.2 he
  have := h.2.1
  omega

theorem spoke {x : Spoke} (h : joins g x) :
    ∃ d, G.tail d = v x.1 ∧ G.head d = v x.2 :=
  (p.star _ h.1 _).mpr ⟨x.2,by have := h.2.1; omega,h.2.2,rfl⟩

private theorem incident {u w} (edge : G.H u w) (hi : interior g v u) :
    ∃ e ∈ g.edges, e.1 < g.ring + g.inner ∧ e.2 < g.ring + g.inner ∧
      ((v e.1 = u ∧ v e.2 = w) ∨ (v e.1 = w ∧ v e.2 = u)) := by
  obtain ⟨i,h1,h2,rfl⟩ := hi
  obtain ⟨j,h3,adj,rfl⟩ := (p.star _ ⟨h1,h2⟩ _).mp edge
  rcases adj with a|a
  · exact ⟨_,a,h2,h3,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,a,h3,h2,.inr ⟨rfl,rfl⟩⟩

def attachment (positive : 0 < g.ring)
    (out : ∀ i, i < g.ring → ¬ interior g v (v i)) :
    Attachment G.H (interior g v) g (v 0 :: (List.range' 1 (g.ring-1)).map v) := by
  have eq : v 0 :: (List.range' 1 (g.ring-1)).map v = (List.range g.ring).map v := by
    conv => rhs; rw [List.range_eq_range',← Nat.sub_add_cancel positive,List.range'_succ]
    rfl
  refine ⟨v,by rw [eq,List.length_map,List.length_range],?_,?_,fun _ => Iff.rfl,
    fun i j hi hj hi' hj' => p.inj i j ⟨hi,hj⟩ ⟨hi',hj'⟩,?_⟩
  · intro i w h
    rw [eq] at h
    have l := (List.getElem?_eq_some_iff.mp h).choose
    rw [List.length_map,List.length_range] at l
    simpa [List.getElem?_map,List.getElem?_range l] using h
  · intro w h
    rw [eq] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact out _ (List.mem_range.mp hi)
  · intro u w edge hi
    rcases hi with hu|hw
    · exact p.incident edge hu
    obtain ⟨d,hd,hr⟩ := edge
    have revEdge : G.H w u := ⟨rev d,hr,by rw [rev_rev]; exact hd⟩
    obtain ⟨e,m,a,b,ends⟩ := p.incident revEdge hw
    exact ⟨e,m,a,b,ends.symm⟩

private theorem links_out (b : Belt g s l) :
    ∀ j, j < g.ring → ¬ interior g v (v j) := by
  have heads (x a : Nat) (vs : List Nat) :
      (chain a vs x).map Prod.snd = vs ++ [a] := by
    induction vs generalizing x with
    | nil => rfl
    | cons y ys ih => simp [chain,ih]
  have sub (x : Spoke) (ys : List Spoke) :
      (sides x ys).map Prod.snd ⊆ ys.map Prod.snd := by
    induction ys generalizing x with
    | nil => simp [sides]
    | cons y ys ih =>
      rw [sides,List.map_cons]
      split
      · exact fun _ h => List.mem_cons_of_mem _ (ih y h)
      · rw [List.map_cons]
        exact List.cons_subset_cons _ (ih y)
  intro j hj
  have m : j ∈ (sides s (l ++ [s])).map Prod.snd := by
    rw [b.boundary,heads]
    simp [List.mem_range']
    by_cases z : j=0
    · exact Or.inr z
    · exact .inl ⟨j-1,by omega,by omega⟩
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (sub _ _ m)
  rw [← eq]
  exact p.outside (b.linked _ hy)

omit p in
private theorem map_strip (t : G.Triangles) (d : Spoke → Dart e)
    (h : ∀ x, joins g x → G.tail (d x) = v x.1 ∧ G.head (d x) = v x.2)
    (first : joins g s) (links : ∀ x ∈ l, joins g x)
    (con : consecutive g s l) (o : G.Oriented v s l) :
    G.Strip (d s) (l.map d) ((sides s l).map (fun e => (v e.1,v e.2))) := by
  induction l generalizing s with
  | nil => exact .stop _
  | cons y ys ih =>
    rw [Oriented] at o
    rw [consecutive] at con
    obtain ⟨a,ha,ea,third⟩ := o.1
    have hy := links y (by simp)
    have rest := ih hy (fun _ m => links _ (List.mem_cons_of_mem _ m)) con.2 o.2
    have eq := t.simple a (d s) (ha.trans (h s first).1.symm) (ea.trans (h s first).2.symm)
    subst a
    have rt : G.tail (rev (d y)) = v y.2 := (h _ hy).2
    have rh : G.head (rev (d y)) = v y.1 := by simp [head,(h _ hy).1]
    rw [List.map_cons,sides]
    split
    next same =>
      rw [ite_eq_left same] at third
      refine .skip (t.simple _ _ ?_ (third.trans rh.symm)) rest
      rw [G.follows,rt]
      exact (h _ first).2.trans (congrArg v same)
    next diff =>
      rw [ite_eq_right diff] at third
      have same : s.1 = y.1 := (by simpa [diff] using con.1 : s.1 = y.1 ∧ adjacent g s.2 y.2).1
      rw [List.map_cons,← (h s first).2,← (h y hy).2]
      refine .emit (t.simple _ _ ?_ ?_) rest
      · rw [G.follows]; exact third.trans rt.symm
      · unfold head
        rw [← G.follows,t.tri]
        exact ((h _ first).1.trans (congrArg v same)).trans rh.symm

/-- From a locally oriented embedding of the completed patch, recover
the actual cut darts and the boundary walk used in the deletion proof. -/
theorem occurrence (t : G.Triangles) (b : Belt g s l) (o : G.Oriented v s (l ++ [s]) ∨
    G.mirror.Oriented v s (l ++ [s])) :
    Nonempty (G.Occurrence (interior g v) g (v 0) ((List.range' 1 (g.ring-1)).map v)) := by
  classical
  have hs := b.linked s (by simp)
  have ex (x) : ∃ d, joins g x → G.tail d = v x.1 ∧ G.head d = v x.2 := by
    by_cases m : joins g x
    · obtain ⟨d,h⟩ := p.spoke m
      exact ⟨d,fun _ => h⟩
    · exact ⟨(p.spoke hs).choose,fun k => False.elim (m k)⟩
  let d := fun x => (ex x).choose
  have h : ∀ x, joins g x → G.tail (d x) = v x.1 ∧ G.head (d x) = v x.2 :=
    fun x => (ex x).choose_spec
  refine ⟨⟨p.attachment b.positive (p.links_out b),?_,d s,l.map d,?_,?_,?_⟩⟩
  · intro i j hi hj adj
    exact (p.star i hi _).mpr ⟨j,hj.2,adj,rfl⟩
  · rw [← List.map_singleton (f := d),← List.map_append]
    intro u m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have j := b.linked x hx
    rw [Crossing,(h x j).1,(h x j).2]
    exact ⟨⟨x.1,j.1.1,j.1.2,rfl⟩,p.outside j⟩
  · rw [← List.map_singleton (f := d),← List.map_append]
    have inj (x y) (hx : joins g x) (hy : joins g y) (e : d x = d y) : x = y := by
      have eq := p.inj _ _ hx.1 hy.1
        ((h _ hx).1.symm.trans ((congrArg G.tail e).trans (h _ hy).1))
      have adj := hy.2.2
      rw [← eq] at adj
      exact Prod.ext eq (p.distinct _ _ _ hx.1 hx.2.2 adj
        ((h _ hx).2.symm.trans ((congrArg G.head e).trans (h _ hy).2)))
    suffices ∀ xs : List Spoke, xs.Nodup → (∀ x ∈ xs, joins g x) → (xs.map d).Nodup from
      this _ b.distinct b.linked
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro nd hits
      rw [List.nodup_cons] at nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd.2 (fun _ m => hits _ (List.mem_cons_of_mem _ m))⟩
      intro m
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp m
      exact nd.1 ((inj y x (hits _ (List.mem_cons_of_mem _ hy)) (hits _ (by simp)) eq) ▸ hy)
  · have map_chain (a x : Nat) (l : List Nat) :
        (chain a l x).map (fun e => (v e.1,v e.2)) = chain (v a) (l.map v) (v x) := by
      induction l generalizing x with
      | nil => rfl
      | cons y ys ih => simp [chain,ih]
    rcases o with o|o
    · have result := map_strip t d h hs b.linked b.turns o
      rw [b.boundary,map_chain,List.map_append,List.map_cons,List.map_nil] at result
      exact .inl result
    · have result := map_strip (v := v) t.mirror d h hs b.linked b.turns o
      rw [b.boundary,map_chain,List.map_append,List.map_cons,List.map_nil] at result
      exact .inr result

end Placement
end DFlat.Plane.Rotation
