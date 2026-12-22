import DFlat.Plane.CellOrder
import DFlat.Plane.CellReply
import DFlat.Recurrence.Sweep

/-! The first sweep visits children before their parent. Each entry
points to a single request and the local colorings saved by that child.
The child graph is strictly smaller or has bounded order. -/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree Classical Tile
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}

open CellModes Recurrence
variable {cs : List (Part n L)} {K : Nat}
structure Entry (n : Nat) where
  plan : RingRequest (Fin (n+1))
  saved : List (Palette n)

abbrev Bank (n : Nat) (L : List (List (Dart e))) := Store (Label L) (Entry n)
def planOf (s : Bank n L) : Plans n L := fun i => (s (some i)).plan
def earlier (c u : Part n L) := ∃ i ∈ c.kids, u.key = some i
def record (G : Rotation n e f) (D : Domains n L) (c : Part n L) (s : Bank n L) (a : Entry n) :=
  Reply G D c (planOf s) a.plan a.saved

def CanSolve (n K : Nat) :=
  ∀ z a b, ∀ S : Rotation z a b, S.Triangulated →
    (z+1 < n+1 ∨ z+1 ≤ 100*(K+7)) → ∃ paint, Coloring S.H paint

namespace Decomposition
variable (d : Decomposition G L root D cs)
include d

theorem no_self (hc : c ∈ cs) : ¬ earlier c c := by
  rintro ⟨i,kid,key⟩
  have self := ((d.direct c hc).1 i |>.mp kid).1
  rw [key] at self
  exact D.irrefl i self

theorem cell_limit (many : n+1 ≤ K * L.length) (hc : c ∈ cs) :
    ceiling D.rim c < n+1 ∨ ceiling D.rim c ≤ 100*(K+7) := by
  have pos : 0 < L.length := Nat.pos_of_ne_zero fun eq => by rw [eq,Nat.mul_zero] at many;omega
  have hk : 0 < K := Nat.pos_of_ne_zero fun eq => by rw [eq,Nat.zero_mul] at many;omega
  by_cases big : 100 * (n+1+7*L.length) < ceiling D.rim c * L.length
  · have branch := (d.shrink many (ceiling D.rim) (fun _ _ => Nat.le_refl _)).1
    exact .inl (branch.child hk (by omega) (m:=ceiling D.rim c)
      (List.mem_filter.mpr ⟨List.mem_map_of_mem hc,decide_eq_true big⟩)).2
  · right
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.le_trans (Nat.le_of_not_gt big) (Nat.mul_le_mul_left 100 (Nat.add_le_add_right many _))

theorem record_pass (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (many : n+1 ≤ K * L.length) (solve : CanSolve n K) :
    Pass cs earlier (record G D) := by
  have nonempty : L ≠ [] := by rintro rfl; simp at many
  refine ⟨?_,fun _ hc => d.no_self hc,?_⟩
  · intro c hc s t same v ready
    have transfer {u} (ok : LocalPaint G D c (planOf s) u) : LocalPaint G D c (planOf t) u := by
      refine ⟨ok.1,?_⟩
      intro i kid
      obtain ⟨a,ha,key⟩ := d.child_cell_exists i
      have eq := same a ha ⟨i,kid,key⟩
      rw [key] at eq
      unfold planOf
      rw [← eq]
      exact ok.2 i kid
    unfold record Reply at ready ⊢
    cases key : c.key <;> rw [key] at ready
    · obtain ⟨u,e,h⟩ := ready
      exact ⟨u,e,transfer h⟩
    · exact Menu.mono ready (fun _ => transfer)
  · intro c hc s prev
    have info (i) (kid : i ∈ c.kids) :
        (planOf s i).Valid G i.val ∧ (hub (planOf s i).kind = true → i.val.length = 5) := by
      obtain ⟨a,ha,key⟩ := d.child_cell_exists i
      have reply := prev a ha ⟨i,kid,key⟩
      unfold record Reply at reply
      rw [key] at reply
      change Menu G i.val (LocalPaint G D a (planOf s)) _ _ at reply
      exact ⟨reply.valid,reply.star⟩
    rcases d.cell_step tri cuts apart nonempty hc (planOf s)
      (fun i h => (info i h).1) (fun i h => (info i h).2) with ⟨p,xs,ok⟩|⟨z,a,b,S,T,le,reply⟩
    · exact ⟨⟨p,xs⟩,ok⟩
    · have bound := d.cell_limit many hc
      obtain ⟨paint,col⟩ := solve z a b S T (by omega)
      obtain ⟨p,xs,ok⟩ := reply paint col
      exact ⟨⟨p,xs⟩,ok⟩

theorem record_sweep (tri : G.Triangulated) (cuts : ∀ i : Label L, Cut G root i.val)
    (apart : Apart G L) (many : n+1 ≤ K * L.length) (solve : CanSolve n K)
    (order : List (Part n L)) (perm : order.Perm cs)
    (prior : order.Pairwise fun a b => ∀ i ∈ a.kids, b.key ≠ some i) (s : Bank n L) :
    ∃ t, Sweep (record G D) order s t ∧ ∀ c ∈ cs, record G D c t (t c.key) := by
  apply (d.record_pass tri cuts apart many solve).run order s perm (d.keys_nodup apart)
  exact prior.imp (fun h ⟨i,kid,key⟩ => h i kid key)
end Decomposition
end DFlat.Plane.Rotation.Laminar
