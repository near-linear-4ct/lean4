import DFlat.Rules.Witness
import DFlat.Charge.Transfers

namespace DFlat.Rules
open Plane Classical
variable {V : Type} {G : Frame V} {u v : V}

theorem Match.forward {r : Rule} {f : Nat → V} (h : Match G u v r f)
    (i j k : Nat) (hj : j ≠ 0) (hk : k ≠ 0) (e : r.spin false i j = k) :
    G.turn (f i) (f j) (f k) := by
  subst k
  exact h.face false i j hj hk

theorem Match.low {r : Rule} {f : Nat → V} (h : Match G u v r f)
    (i : Nat) : (r.row i).lo ≤ G.degree (f i) := (h.degree i).1

theorem Match.exact {r : Rule} {f : Nat → V} (h : Match G u v r f)
    (i k : Nat) (lo : (r.row i).lo = k) (hi : (r.row i).hi = k) (pos : 0 < k) :
    G.degree (f i) = k := by
  have h := h.degree i
  unfold Row.allows at h
  omega

/-- The two orientations of R16 would require eight different neighbors
of a vertex of degree seven. This is where cyclic order matters. -/
private theorem crowded {a b c d e s t w x y : V}
    (dv : 7 ≤ G.degree v)
    (da : G.degree a = 6) (db : G.degree b = 5)
    (dc : G.degree c = 5) (dd : G.degree d = 6) (de : G.degree e = 5)
    (ds : G.degree s = 6) (dt : G.degree t = 5) (dw : G.degree w = 5)
    (dx : G.degree x = 6) (dy : G.degree y = 5)
    (t1 : G.turn u e d) (t2 : G.turn u d c) (t3 : G.turn u c b)
    (t4 : G.turn u b a) (t5 : G.turn u a v) (t6 : G.turn u v s)
    (t7 : G.turn u s t) (t8 : G.turn u t w) (t9 : G.turn u w x)
    (t10 : G.turn u x y) :
    [d,c,b,a,v,s,t,w].Nodup := by
  have next : ∀ i j k, G.turn u i j → G.turn u i k → j = k :=
    fun _ _ _ => G.next
  have prev : ∀ i j k, G.turn u j i → G.turn u k i → j = k :=
    fun _ _ _ => G.prev
  simp [not_or]
  grind

def ExactDegree (G : Frame V) :=
  ∀ u, ∃ ns : List V, ns.length = G.degree u ∧ ∀ y, G.adj u y → y ∈ ns

theorem incompatible (exactDegree : ExactDegree G)
    (p : Applies G u v rule016_1) (q : Applies G u v rule016_2) : False := by
  obtain ⟨f,p⟩ := p
  obtain ⟨g,q⟩ := q
  have h1 := q.source.trans p.source.symm
  have h2 := q.target.trans p.target.symm
  have a : 7 ≤ G.degree (f 2) := p.low 2
  have b := q.forward 1 2 3 (by decide) (by decide) rfl
  have c := q.forward 1 3 4 (by decide) (by decide) rfl
  have d := q.forward 1 4 5 (by decide) (by decide) rfl
  have e := q.forward 1 5 6 (by decide) (by decide) rfl
  have z := q.forward 1 6 7 (by decide) (by decide) rfl
  rw [h2] at b
  rw [h1] at b c d e z
  have nd := crowded a
    (p.exact 3 6 rfl rfl (by decide)) (p.exact 4 5 rfl rfl (by decide))
    (p.exact 5 5 rfl rfl (by decide)) (p.exact 6 6 rfl rfl (by decide))
    (p.exact 7 5 rfl rfl (by decide))
    (q.exact 3 6 rfl rfl (by decide)) (q.exact 4 5 rfl rfl (by decide))
    (q.exact 5 5 rfl rfl (by decide)) (q.exact 6 6 rfl rfl (by decide))
    (q.exact 7 5 rfl rfl (by decide))
    (p.forward 1 7 6 (by decide) (by decide) rfl)
    (p.forward 1 6 5 (by decide) (by decide) rfl)
    (p.forward 1 5 4 (by decide) (by decide) rfl)
    (p.forward 1 4 3 (by decide) (by decide) rfl)
    (p.forward 1 3 2 (by decide) (by decide) rfl)
    b c d e z
  obtain ⟨ns,len,mem⟩ := exactDegree (f 1)
  rw [p.exact 1 7 rfl rfl (by decide)] at len
  have bound := nd.length_le_of_subset (l₂ := ns) (by
    simp only [List.cons_subset,List.nil_subset,and_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply mem
    all_goals first | exact p.edge _ _ (by decide) (by decide) |
      rw [← h1]; exact q.edge _ _ (by decide) (by decide))
  simp [len] at bound

end DFlat.Rules
