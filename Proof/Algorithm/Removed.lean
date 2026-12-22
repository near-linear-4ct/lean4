import SelectRam
import RamMaskOutput
import RamChild
import RamKeepEdges
import DFlat.Plane.OrderedRestriction

/-! From the explicit record of a selected configuration family to the
precise domain of the recursive call. This includes overlapping rings. -/
namespace DFlat.Ram.Local
open Plane Structure Structure.Restore Physical GraphMinor.Compute
noncomputable section

variable {n e f w d : ℕ} {G : Rotation n e f} {s : State} {r : G.Rows}
  {xs : List (PlacementData n)}

theorem alive (xs : List (PlacementData n)) :
    survivors (Mask.surviving book xs) = remaining xs := by
  classical
  unfold survivors remaining Charge.vertices
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Mask.remains,decide_eq_true_eq]
  have eq (p : PlacementData n) : x ∈ supportOf book p ↔ patchSupport p x :=
    by simp only [supportOf,book,patchSupport,Rotation.interior,List.mem_map,Structure.mem_vertices,Structure.Internal,and_assoc]
  simp only [eq]

theorem smallBook (i) : Structure.Size (book i).g := (catalogue_properties i).size

theorem erase (t : G.Triangulated) (frame : Frame w G r s) (order : s.regs 30 = n+1)
    (out : Written s d (xs.map (offer book r))) (large : 300 < d)
    (width : wordSize 4 (n+1) ≤ w) (fit : s.regs 147 < 2^w)
    (good : ∀ x ∈ xs, patchOK t x) (apart : Separated G xs) :
    ∃ u k, Exec w (Mask.eraseProgram d) s u k ∧ k ≤ 1860*(n+1) ∧
      u.regs 30 = n+1 ∧ Endpoints u G ∧ Arrays u G ∧
      (∀ i, (u.arrs 227)[i.val]? = some (Mask.surviving book xs i).toNat) ∧
      (∀ j : ℕ, 234 < j → u.arrs j = s.arrs j) := by
  have N := t.order
  have room := Reserve.fit (Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 4) _) width)
  obtain ⟨T,rep,eq⟩ := frame
  have lens (i) : (r.incident i).length = Rotation.Sparse.degree G i := by
    rw [←eq];exact Option.some.inj ((ramRows_length rep T.deg i).symm.trans (T.deg i))
  obtain ⟨u,k,run,time,flags,reg,arr⟩ := Mask.extract book smallBook xs (by omega)
    order (by omega) T.deg lens out fit
  have size := smaller good apart
  refine ⟨u,k,run,by omega,(reg _ (by decide)).trans order,
    ⟨(reg _ (by decide)).trans T.ends.1,?_⟩,?_,flags,fun j h => arr j (by omega)⟩
  · intro a
    rw [arr _ (by split <;> decide)]
    exact T.ends.2 a
  · intro a
    rw [arr 220 (by decide),arr 221 (by decide)]
    exact T.table _

theorem packed_rotation (t : G.Triangulated) (good : ∀ x ∈ xs, patchOK t x)
    (apart : Separated G xs) {m} (size : (remaining xs).length = m+1) :
    let v := fun i : Fin (m+1) => embed xs (Fin.cast size.symm i)
    let es := retainedEdges G v
    ∃ l, ∃ H : Rotation m es.length l, H.Simple ∧ H.Spherical ∧
      (∀ i j, H.H i j ↔ G.H (v i) (v j)) ∧
      ∃ q : G.Restriction H v (G.inducedEdges v), ∀ j, q.edge j = es.get j := by
  let v := fun i : Fin (m+1) => embed xs (Fin.cast size.symm i)
  have image (j : Restore.Vertex xs) : v (Fin.cast size j) = embed xs j := by simp [v]
  have edge : ∃ i j, G.H (v i) (v j) := by
    let u : Restore.Vertex xs := ⟨0,by omega⟩
    obtain ⟨j,h⟩ := incident good apart u
    exact ⟨Fin.cast size u,Fin.cast size j,by rw [image,image];exact h⟩
  have conn : Outside.Connected (fun i j => G.H (v i) (v j)) (fun _ => True) := by
    intro i j _ _
    have path := residual_connected good apart (Fin.cast size.symm i) (Fin.cast size.symm j)
      trivial trivial
    have lift (a b : Restore.Vertex xs) (p : Outside.Inside (residual G xs) (fun _ => True) a b) :
        Outside.Inside (fun i j => G.H (v i) (v j)) (fun _ => True)
          (Fin.cast size a) (Fin.cast size b) := by
      induction p with
      | stay => exact .stay trivial
      | edge e _ _ => exact .edge (by rw [image,image];exact e) trivial trivial
      | rev _ ih => exact ih.rev
      | trans _ _ ih jh => exact ih.trans jh
    simpa using lift _ _ path
  exact G.restrict_induced_ordered t.sphere ⟨t.noLoop,t.unique⟩ v
    (fun i j h => Fin.ext (congrArg (Fin.val (n:=(remaining xs).length)) (embed_inj h))) edge conn

#print axioms packed_rotation
end
end DFlat.Ram.Local
