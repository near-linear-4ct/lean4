import DFlat.Rules.Reconcile
import DFlat.Rules.Expand
namespace DFlat.Rules.Star
open Plane Structure Trace Rotation
variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {g : Patch} {rs : Rows} {u : Nat → Fin (n+1)} {i j k : Nat}
    {a : Spoke} {l : List Spoke}

theorem complete {p : PC} {X Y} {F : Nat → Fin (n+1)} {m : Copy}
    (glue : Glued t p X Y F) (copy : Occurs g p (t.graph.degree ∘ F) m)
    (h : check g m.orders a l = true) :
    ∃ w, Local t g m.orders (F ∘ m.atV) w := by
  let known (j : Nat) := m.atV j != 0
  have pos (i) (hi : Internal g i) : known i = true :=
    bne_iff_ne.mpr (Nat.ne_of_gt (copy.labels i hi).1)
  have ex (i) (hi : Internal g i) :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 i (mem_vertices.mpr hi)
  have completion (i) (hi : Internal g i) :
      ∃ w : Nat → Fin (n+1), (∀ j, known j = true → w j = F (m.atV j)) ∧
        ((row g m.orders i).map w).Perm (t.graph.nb (F (m.atV i))) ∧
        ∀ b ∈ turns (row g m.orders i), Turn G (F (m.atV i)) (w b.1) (w b.2) := by
    have r := copy.rotation _ hi
    have cj := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ex i hi)).1
    apply expand t (v:=F ∘ m.atV) (known:=known) r.1
    · exact (beq_iff_eq.mp cj.1).trans (copy.degree _ hi).symm
    · obtain ⟨j,hj,lo⟩ := List.any_eq_true.mp cj.2
      exact ⟨j,hj,pos j ⟨of_decide_eq_true lo,(Local.slot_ok h hi hj).1⟩⟩
    · have e : (fun p : Nat × Nat => known p.1 && !(known p.2)) =
          fun p => m.atV p.1 != 0 && m.atV p.2 == 0 := by
        funext p
        simp only [known,bne, Bool.not_not]
      rw [e]
      exact r.2.2.2.2
    · intro j hj kj
      exact glue.edge _ _ (bne_iff_ne.mp kj) (r.2.2.1 j hj (bne_iff_ne.mp kj))
    · intro b hb hn hm
      exact glue.turn _ _ _ (bne_iff_ne.mp hn) (bne_iff_ne.mp hm)
        ((r.2.2.2.1 b hb).2 (bne_iff_ne.mp hn) (bne_iff_ne.mp hm))
  classical
  let w := fun i => if hi : Internal g i then (completion i hi).choose else F
  have eq (i) (hi : Internal g i) : w i = (completion i hi).choose := by simp [w,hi]
  refine ⟨w,fun i hi => (copy.rotation i hi).2.1,?_,?_,?_⟩
  · intro i hi j hj
    rw [eq i hi]
    exact (completion i hi).choose_spec.1 _ (pos j hj)
  · intro i hi
    rw [eq i hi]
    exact (completion i hi).choose_spec.2.1
  · intro i hi j k m
    rw [eq i hi]
    exact (completion i hi).choose_spec.2.2 (j,k) (List.contains_iff_mem.mp m)

structure Aligned (t : G.Triangulated) (g : Patch) (rs : Rows) (v : Nat → Fin (n+1)) : Prop where
  order : ∀ i, Internal g i → ∀ j, j ∈ row g rs i ↔ adjacent g i j
  perm : ∀ i, Internal g i → ((row g rs i).map v).Perm (t.graph.nb (v i))
  spin : ∀ i, Internal g i → ∀ j k, step g rs i j k = true → Turn G (v i) (v j) (v k)

theorem align {F} (localMap : Local t g rs u F) (h : check g rs a l = true) :
    ∃ v : Nat → Fin (n+1), (∀ i, Internal g i → v i = u i) ∧ Aligned t g rs v := by
  obtain ⟨v,hv,hf⟩ := localMap.reconcile h
  refine ⟨v,hv,localMap.order,?_,?_⟩
  · intro i hi
    rw [← List.map_congr_left (hf i hi),hv _ hi]
    exact localMap.perm _ hi
  · intro i hi j k e
    obtain ⟨hj,hk⟩ := List.of_mem_zip (List.contains_iff_mem.mp e :
      (j,k) ∈ turns (row g rs i))
    have now := (List.mem_append.mp hk).elim List.mem_of_mem_drop List.mem_of_mem_take
    rw [hv _ hi,← hf i hi j hj,← hf i hi k now]
    exact localMap.spin _ hi _ _ e

namespace Aligned
variable {v : Nat → Fin (n+1)} (al : Aligned t g rs v) (h : check g rs a l = true)
include al h

theorem neighbor (hi : Internal g i) (y) : G.H (v i) y ↔
    ∃ j, j < g.ring+g.inner ∧ adjacent g i j ∧ v j = y := by
  rw [← t.adjacency,← (al.perm _ hi).mem_iff,List.mem_map]
  constructor
  · rintro ⟨j,hj,eq⟩
    exact ⟨j,(Local.slot_ok h hi hj).1,(al.order i hi j).mp hj,eq⟩
  · rintro ⟨j,_,adj,eq⟩
    exact ⟨j,(al.order i hi j).mpr adj,eq⟩

theorem immersion : Immersion g G v := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j k hi a b e
    have nd := (al.perm i hi).symm.nodup (t.graph.simple _)
    have n := List.pairwise_map.mp nd
    have m₁ := (al.order _ hi _).mpr a
    have m₂ := (al.order _ hi _).mpr b
    have r : (row g rs i).Pairwise (fun j k => v j = v k → j = k) :=
      n.imp (fun {_ _} ne h => False.elim (ne h))
    exact r.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (r.imp (fun {_ _} h eq => (h eq.symm).symm)) m₁ m₂ e
  · intro i j hi hj adj d ti tj
    have ready := (Local.slot_ok h hj ((al.order _ hj _).mpr adj.symm)).2
    rw [slot,ite_eq_left hi.1] at ready
    obtain ⟨k,hk,hstep⟩ := List.any_eq_true.mp ready
    obtain ⟨tr,m⟩ := Bool.and_eq_true_iff.mp hstep
    have turn := al.spin _ hj i k tr
    have host : Turn G (v j) (v i) (G.opposite d) :=
      ⟨rev d,tj,by simpa [Plane.Rotation.head],by simp [Plane.Rotation.opposite]⟩
    exact ⟨k,(Local.slot_ok h hj hk).1,(al.order _ hi _).mp (List.contains_iff_mem.mp m),
      (al.order _ hj _).mp hk,Turn.next t turn host⟩
  · intro i j hi hj e
    exact (al.neighbor h hi _).mpr ⟨j,hj.2,e,rfl⟩

omit h in
private theorem orientation {back : Bool} (first : joins g a)
    (rest : ∀ x ∈ l, joins g x) (ch : orient g rs back a l = true) :
    (if back then G.mirror else G).Oriented v a l := by
  induction l generalizing a with
  | nil => trivial
  | cons y ys ih =>
    rw [orient] at ch
    obtain ⟨e,tail⟩ := Bool.and_eq_true_iff.mp ch
    rw [Plane.Rotation.Oriented]
    refine ⟨?_,ih (rest y (by simp)) (fun x m => rest x (List.mem_cons_of_mem _ m)) tail⟩
    let z := if a.2 = y.2 then y.1 else y.2
    cases back with
    | false =>
      obtain ⟨d,hd,hz,hj⟩ := al.spin a.1 first.1 z a.2 e
      change G.Triangle _ _ _
      refine ⟨G.step (rev d),by rw [G.follows,rev_rev,hd],hj,?_⟩
      exact (G.follows _).symm.trans ((congrArg G.tail (t.tri (rev d))).trans hz)
    | true =>
      obtain ⟨d,hd,hj,hz⟩ := al.spin a.1 first.1 a.2 z e
      change G.mirror.Triangle _ _ _
      refine ⟨d,hd,hj,?_⟩
      have inv (r) : G.prev r = G.step (G.step r) :=
        G.injective _ _ ((G.step_prev _).trans (t.tri _).symm)
      rw [Plane.Rotation.mirror_step,Plane.Rotation.mirror_head,Plane.Rotation.head,rev_rev,
        inv,G.follows]
      exact hz

theorem direction (b : Belt g a l) : G.Oriented v a (l++[a]) ∨ G.mirror.Oriented v a (l++[a]) := by
  have flags := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  rcases flags with f|f
  · exact .inl (al.orientation (b.linked _ (by simp)) b.linked f)
  · exact .inr (al.orientation (b.linked _ (by simp)) b.linked f)

end Aligned
end DFlat.Rules.Star
