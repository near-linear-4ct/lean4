import DFlat.Plane.CutSide

/-! A cap is the restriction to one closed side plus a fresh vertex.
Its neighbors are exactly the boundary labels. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

theorem Cycle.nonempty (c : G.Cycle ds) : ∃ a, a ∈ ds := by
  cases ds with
  | nil => have := c.length; simp at this
  | cons a => exact ⟨a,List.mem_cons_self⟩

theorem reverse_adj {a b : Fin (n+1)} (h : G.H a b) : G.H b a := by
  obtain ⟨d,rfl,rfl⟩ := h
  exact ⟨rev d,rfl,by rw [rev_rev]⟩

namespace Sides

variable (s : G.Sides ds) (q : Bool)
def capVertices := none :: (s.vertices q).map some
def cap : Option (Fin (n+1)) → Option (Fin (n+1)) → Prop
  | some x,some y => s.restrict q x y
  | some x,none | none,some x => x ∈ ds.map G.tail
  | none,none => False

theorem cap_length : (s.capVertices q).length = (s.vertices q).length+1 := by
  simp [capVertices]

theorem cap_nodup (c : G.Cycle ds) : (s.capVertices q).Nodup := by
  rw [capVertices,List.nodup_cons]
  exact ⟨by simp,mapped _ (fun _ _ h => Option.some.inj h) (s.vertex_nodup c q)⟩

@[simp] theorem old_member {u} :
    some u ∈ s.capVertices q ↔ s.region q u := by simp [capVertices]
@[simp] theorem new_member : none ∈ s.capVertices q := List.mem_cons_self

theorem cap_adj {u v} (e : s.cap q u v) : u ∈ s.capVertices q ∧ v ∈ s.capVertices q := by
  cases u <;> cases v <;> simp only [cap,old_member,new_member] at *
  all_goals unfold restrict region at * <;> grind

theorem cap_size (c : G.Cycle ds) (occ : ∀ b, s.occupied b) :
    (s.capVertices q).length ≥ ds.length+2 ∧
    (s.capVertices q).length ≤ n+1 ∧
    (ds.length = 5 → (s.capVertices q).length < n+1) := by
  have h := s.shorter c occ q
  rw [cap_length]
  omega

theorem sum_sizes (c : G.Cycle ds) :
    (s.capVertices true).length + (s.capVertices false).length = n+1 + ds.length + 2 := by
  rw [cap_length,cap_length]
  have := s.vertex_count c
  omega

/-- Every retained old vertex joins the boundary on that side. Stop at
the first encounter with the cycle along any walk to a boundary vertex. -/
theorem reaches (c : G.Cycle ds) (v) (m : s.region q v) :
    ∃ y ∈ ds.map G.tail, Inside (s.restrict q) (s.region q) v y := by
  let ok (v) := s.region q v → ∃ y ∈ ds.map G.tail, Inside (s.restrict q) (s.region q) v y
  have move (a b) (e : G.H a b) (h : ok b) : ok a := by
    intro ha
    by_cases edge : a ∈ ds.map G.tail
    · exact ⟨a,edge,.stay ha⟩
    have hb : s.region q b := by
      by_cases cut : b ∈ ds.map G.tail
      · exact .inl cut
      exact .inr ((s.edge a b edge cut e).symm.trans (ha.resolve_left edge))
    obtain ⟨y,mem,p⟩ := h hb
    exact ⟨y,mem,(Inside.edge ⟨e,ha,hb⟩ ha hb).trans p⟩
  have transport {a b} (p : Inside G.H (fun _ => True) a b) : ok a ↔ ok b := by
    induction p with
    | stay => rfl
    | edge e => exact ⟨move _ _ (reverse_adj e),move _ _ e⟩
    | rev _ h => exact h.symm
    | trans _ _ h k => exact h.trans k
  obtain ⟨d,hd⟩ := c.nonempty
  have seed : ok (G.tail d) := fun h => ⟨_,List.mem_map_of_mem hd,.stay h⟩
  exact (transport (G.connected _ _ trivial trivial)).mp seed m

theorem cap_connected (c : G.Cycle ds) : Connected (s.cap q) (· ∈ s.capVertices q) := by
  have sub {u v} (p : Inside (s.restrict q) (s.region q) u v) :
      Inside (s.cap q) (· ∈ s.capVertices q) (some u) (some v) := by
    induction p with
    | stay a => exact .stay ((s.old_member q).mpr a)
    | edge h a b => exact .edge h ((s.old_member q).mpr a) ((s.old_member q).mpr b)
    | rev _ h => exact h.rev
    | trans _ _ h k => exact h.trans k
  have hub (x) (h : x ∈ s.capVertices q) :
      Inside (s.cap q) (· ∈ s.capVertices q) x none := by
    cases x with
    | none => exact .stay h
    | some u =>
      obtain ⟨v,hv,p⟩ := s.reaches q c u ((s.old_member q).mp h)
      exact (sub p).trans (.edge hv ((s.old_member q).mpr (.inl hv)) (s.new_member q))
  exact fun u v a b => (hub u a).trans (hub v b).rev

theorem cap_color {c : Option (Fin (n+1)) → Color} (hc : Coloring (s.cap q) c) :
    Coloring (s.restrict q) (c ∘ some) ∧ ∀ i ∈ ds.map G.tail, c (some i) ≠ c none :=
  ⟨fun i j e => hc (some i) (some j) e,fun i m => hc (some i) none m⟩

end Sides
end DFlat.Plane.Rotation
