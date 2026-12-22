import StageRam
import RamPromote
import RamFillLayout
import RamUnpackFormat
import RamInflate

/-! Catalogue-specific invariants of the restoration loop. -/
namespace DFlat.Ram.Recovery
open Physical Physical.KempeGraph Local GraphMinor.Compute Plane Simultaneous Outside Structure
noncomputable section
variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {t : G.Triangulated}
  {xs ys : List (PlacementData n)}

abbrev available (xs : List (PlacementData n)) := FillMany.active book xs

theorem mask (xs : List (PlacementData n)) : Mask.surviving book xs = available xs := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Mask.remains,FillMany.active_iff,FillMany.deleted]
  simp only [FillMany.mem_support]

theorem graph (G : Rotation n e f) (xs : List (PlacementData n)) :
    activeAdj G (available xs) = Restore.suspended G xs := by
  funext x y
  simp only [activeAdj,available,FillMany.active_iff]
  rfl

theorem border (p : PlacementData n) : (Restore.ring p).border = (Unpack.format book).ring p := by
  have size := (catalogue_belt p.1).positive
  change p.2 0 :: (List.range' 1 ((catalogue p.1).ring-1)).map p.2 =
    (List.range (catalogue p.1).ring).map p.2
  rw [List.range_eq_range']
  generalize (catalogue p.1).ring = k at *
  cases k with
  | zero => omega
  | succ k => rfl

theorem layout (fit : n+8203 < 2^w) (p : PlacementData n) :
    Batch.Layout catalogue (Unpack.format book) Restore.ring w p :=
  ⟨Unpack.conforms _ _ (smallBook p.1).2 fit,rfl,border p⟩

theorem bounds (size : xs.length ≤ n+1) (width : wordSize 22 (n+1) ≤ w) :
    n+8203 < 2^w ∧ Vote.Fits w (n+1) xs.length ∧ (n+1)+40*xs.length+8202+100 < 2^w := by
  have top := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 22) (n+1))
    (Nat.pow_le_pow_right (by decide) width)
  have lo : 2097152 ≤ (n+1+2)^21 := Nat.pow_le_pow_left (by omega : 2 ≤ n+1+2) 21
  have big := Nat.mul_le_mul_right (n+1+2) lo
  rw [show 22 = 21+1 from rfl,Nat.pow_succ] at top
  unfold Vote.Fits
  omega

theorem place {p : PlacementData n} (h : patchOK t p) :
    G.Placement (book p.1).g p.2 :=
  ⟨h.1.map.inj,fun _ _ hi hj => (h.2.2.2 _ _ hi hj).mp,h.1.neighbor,h.1.stars.localInj⟩

theorem sep (h : Restore.Separated G xs) : xs.Pairwise (FillMany.Separated G book) := by
  apply List.Pairwise.imp _ h
  exact fun {_ _} p x hx y hy => p x y (FillMany.mem_support.mp hx) (FillMany.mem_support.mp hy)

theorem selection_size (ok : ∀ p ∈ xs, patchOK t p) (apart : Restore.Separated G xs) :
    xs.length ≤ n+1 := by
  have := Restore.smaller ok apart
  omega

theorem size_drop (sub : ys.Sublist xs) (apart : Restore.Separated G xs) :
    (FillMany.remaining xs ys).length + ys.length = xs.length := by
  classical
  have nd := Restore.distinct apart
  have eq : (xs.filter (fun p => decide (p ∈ ys))).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nd) (sub.nodup nd)).mpr
    intro p
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub.subset h,h⟩⟩
  rw [←eq.length_eq]
  unfold FillMany.remaining
  clear sub apart nd eq
  induction xs with
  | nil => rfl
  | cons p l ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.length_cons]
    by_cases h : p ∈ ys <;> simp only [h,ite_true,ite_false,not_false_eq_true,not_true_eq_false,List.length_cons] <;> omega

theorem marks_bound (t : G.Triangulated) (ok : ∀ p ∈ xs, ∀ x, patchSupport p x → t.graph.degree x ≤ 12) (r : G.Rows)
    (p) (h : p ∈ xs) : ((offer book r p).marks).length ≤ 247 := by
  have size : (supportOf book p).length ≤ 19 := by
    rw [supportOf,List.length_map,vertices,List.length_range']
    exact (smallBook _).1
  apply Nat.le_trans (Charge.flatBound (neighbourhood r) 13 (s:=supportOf book p) _)
  · omega
  intro x hx
  rw [neighbourhood,List.length_cons,List.length_map,r.size t]
  exact Nat.add_le_add_right (ok p h x (FillMany.mem_support.mp hx)) 1

def firstInside (p : PlacementData n) := p.2 (catalogue p.1).ring

theorem first_mem (p : PlacementData n) : patchSupport p (firstInside p) := by
  have q := (catalogue_belt p.1).linked _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨a,b⟩ := q.1
  exact ⟨_,le_rfl,by omega,rfl⟩

theorem located (p : PlacementData n) :
    ∃ j : Fin 40, j.val = 2+(Unpack.format book).row p 1 ∧
      (Unpack.format book).row p j = (firstInside p).val := by
  have lo := (smallBook p.1).2
  have hit := (catalogue_belt p.1).linked _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨a,b⟩ := hit.1
  refine ⟨⟨2+(book p.1).g.ring,by omega⟩,rfl,?_⟩
  exact Unpack.row_vertex book p (book p.1).g.ring (by change
    (catalogue p.1).ring < (catalogue p.1).ring + (catalogue p.1).inner;omega) _ rfl

theorem first_filter (t : G.Triangulated) (apart : Restore.Separated G xs) :
    xs.filter (fun p => !(available (FillMany.remaining xs ys) (firstInside p))) =
      FillMany.remaining xs ys := by
  classical
  apply List.filter_congr
  intro p m
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',FillMany.inactive_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨q,hq,v⟩
    have inQ := FillMany.mem_remaining.mp hq
    by_cases same : p = q
    · exact same.symm ▸ inQ.2
    have neq := Restore.apart t apart p m q inQ.1 same
    exact False.elim ((neq _ _ (first_mem p) v).1 rfl)
  · exact fun h => ⟨p,FillMany.mem_remaining.mpr ⟨m,h⟩,first_mem p⟩

end
end DFlat.Ram.Recovery
