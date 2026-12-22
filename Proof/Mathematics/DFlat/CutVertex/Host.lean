import DFlat.CutVertex.Separation
import ConfigurationBranch
import DFlat.Rules.Cycle

/-! At a cut vertex the missing edges are measured relative to Z. In a
non-induced copy their far endpoints may themselves occur somewhere in Z. -/
namespace DFlat.CutVertex
open Plane Structure Orientation Trace

variable {n e f : Nat} {G : Plane.Rotation n e f}
    {g : Patch} {rs : Rows} {v : Nat → Fin (n+1)}
    {c : Fin 8202} {x a b : Nat} {y z : Fin (n+1)}

def Extra (g : Patch) (G : Plane.Rotation n e f) (v : Nat → Fin (n+1))
    (x : Nat) (y : Fin (n+1)) :=
  G.H (v x) y ∧ ¬ ∃ j, Internal g j ∧ adjacent g x j ∧ v j = y

def Z5 (g : Patch) (t : G.Triangulated) (v : Nat → Fin (n+1)) :=
  (∀ x, Internal g x → t.graph.degree (v x) = degree g x) ∧
  ∀ x, Cut g x →
    (∃ y z, y ≠ z ∧ ∀ w, Extra g G v x w ↔ w = y ∨ w = z) ∧
      ∀ y z, Extra g G v x y → Extra g G v x z → ¬ Rules.Rotation.Turn G (v x) y z

private theorem next {l : List Nat} (m : b ∈ l) : ∃ k, (b,k) ∈ Rules.turns l := by
  have key : b ∈ (Rules.turns l).map Prod.fst := by
    unfold Rules.turns
    rw [List.map_fst_zip (by simp only [List.length_append,List.length_drop,List.length_take]; omega)]
    exact m
  obtain ⟨⟨i,k⟩,mem,rfl⟩ := List.mem_map.mp key
  exact ⟨k,mem⟩

/-- No two different exterior labels at a cut can represent consecutive
neighbors of its image. -/
private theorem no_triangle (t : G.Triangles) (L : Local g rs)
    (inject : ∀ j k, adjacent g x j → adjacent g x k → v j = v k → j = k)
    (faces : oriented g rs G v) (cut : Cut g x)
    (ha : a ∈ rim g rs x) (hb : b ∈ rim g rs x) :
    ¬ G.Triangle (v x) (v a) (v b) := by
  rintro ⟨d,tx,me,opp⟩
  have rowA := (List.mem_filter.mp ha).1
  have rowB := (List.mem_filter.mp hb).1
  obtain ⟨k,m⟩ := next rowA
  obtain ⟨p,tp,mv,face⟩ := faces x cut.1 (a,k) m
  have eq := t.simple d p (tx.trans tp.symm) (me.trans mv.symm)
  subst p
  have km : k ∈ row g rs x :=
    (List.mem_append.mp (List.of_mem_zip m).2).elim List.mem_of_mem_drop List.mem_of_mem_take
  have key := inject k b ((L.order.adj _ cut.1 k).mp km)
    ((L.order.adj _ cut.1 b).mp rowB) (face.symm.trans opp)
  subst k
  exact L.apart_slots cut ha hb m

private theorem no_turn (t : G.Triangulated) (L : Local g rs)
    (inject : ∀ j k, adjacent g x j → adjacent g x k → v j = v k → j = k)
    (faces : oriented g rs G v ∨ oriented g rs G.mirror v) (cut : Cut g x)
    (ha : a ∈ rim g rs x) (hb : b ∈ rim g rs x) :
    ¬ Rules.Rotation.Turn G (v x) (v a) (v b) := by
  rintro ⟨d,tx,dy,th⟩
  have tri : G.Triangles := ⟨t.unique,t.tri⟩
  rcases faces with pos|neg
  · apply no_triangle tri L inject pos cut hb ha
    exact ⟨G.step (rev d),by rw [G.follows,rev_rev,tx],th,
      (G.follows _).symm.trans ((congrArg G.tail (t.tri (rev d))).trans dy)⟩
  · apply no_triangle tri.mirror L inject neg cut ha hb
    have inverse (x) : G.prev x = G.step (G.step x) :=
      G.injective _ _ ((G.step_prev _).trans (t.tri _).symm)
    refine ⟨d,tx,dy,?_⟩
    rw [Plane.Rotation.mirror_step,Plane.Rotation.mirror_head,
      Plane.Rotation.head,rev_rev,inverse,G.follows]
    exact th

theorem extra_iff (L : Local (catalogue c) rs) (p : Appears G c v)
    (hx : Internal (catalogue c) x) :
    Extra (catalogue c) G v x y ↔ ∃ a ∈ rim (catalogue c) rs x, v a = y := by
  constructor
  · rintro ⟨edge,notLocal⟩
    obtain ⟨a,lt,adj,rfl⟩ := (p.neighbor _ hx _).mp edge
    have out : a < (catalogue c).ring :=
      Nat.lt_of_not_ge fun ge => notLocal ⟨a,⟨ge,lt⟩,adj,rfl⟩
    exact ⟨a,List.mem_filter.mpr ⟨(L.order.adj _ hx a).mpr adj,decide_eq_true out⟩,rfl⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨adj,lt⟩ := mem_outside.mp ((L.same_exterior hx).mem_iff.mp h)
    refine ⟨(p.neighbor _ hx _).mpr ⟨a,by omega,adj,rfl⟩,?_⟩
    rintro ⟨b,hb,edge,eq⟩
    have e := p.stars.localInj _ _ _ hx edge adj eq
    exact Nat.not_le_of_lt lt (e ▸ hb.1)

theorem degree_at (t : G.Triangulated) (simple : SimpleAt (catalogue c)) (p : Appears G c v)
    (hx : Internal (catalogue c) x) : t.graph.degree (v x) = degree (catalogue c) x := by
  let l := neighbors (catalogue c) x
  have nd : (l.map v).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (simple _ hx).1
    intro i j hi hj ne eq
    exact ne (p.stars.localInj _ _ _ hx (mem_neighbors.mp hi) (mem_neighbors.mp hj) eq)
  have pm : (t.graph.nb (v x)).Perm (l.map v) := by
    apply (List.perm_ext_iff_of_nodup (t.graph.simple _) nd).mpr
    intro y
    rw [t.adjacency,p.neighbor _ hx,List.mem_map]
    constructor
    · rintro ⟨a,_,adj,rfl⟩
      exact ⟨a,mem_neighbors.mpr adj,rfl⟩
    · rintro ⟨a,m,rfl⟩
      have e := mem_neighbors.mp m
      exact ⟨a,((simple _ hx).2 _ e).2,e,rfl⟩
  exact pm.length_eq.trans (List.length_map v)

theorem host (t : G.Triangulated) (L : Local (catalogue c) rs)
    (p : Appears G c v)
    (o : oriented (catalogue c) rs G v ∨ oriented (catalogue c) rs G.mirror v) :
    Z5 (catalogue c) t v := by
  refine ⟨fun _ => degree_at t L.simple p,?_⟩
  intro i cut
  constructor
  · generalize eq : rim (catalogue c) rs i = l
    have len := L.count cut
    rw [eq] at len
    obtain _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩ := l <;> simp at len
    have nd := (L.order.nodup _ cut.1).sublist (List.filter_sublist
      (p:=fun x => decide (x < (catalogue c).ring)))
    change (rim (catalogue c) rs i).Nodup at nd
    rw [eq] at nd
    have ext : ∀ y ∈ [a,b], adjacent (catalogue c) i y :=
      fun y h => (mem_outside.mp ((L.same_exterior cut.1).mem_iff.mp (eq.symm ▸ h))).1
    have diff : v a ≠ v b := fun e =>
      (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr (p.stars.localInj _ _ _ cut.1
        (ext a (by simp)) (ext b (by simp)) e))
    refine ⟨v a,v b,diff,?_⟩
    intro y
    rw [extra_iff L p cut.1,eq]
    simp [eq_comm]
  · intro y z hy hz
    obtain ⟨a,ha,rfl⟩ := (extra_iff L p cut.1).mp hy
    obtain ⟨b,hb,rfl⟩ := (extra_iff L p cut.1).mp hz
    exact no_turn t L (fun j k => p.stars.localInj i j k cut.1) o cut ha hb

end DFlat.CutVertex
