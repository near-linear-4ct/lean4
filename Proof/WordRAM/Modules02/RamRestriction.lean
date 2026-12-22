import RamKeepEdges
import RamSeekAll
import RamChild

/-! Restrict a rotation to the induced child. Compact the vertex and edge
indices before rebuilding both rotation tables in the child numbering. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

def restrictProgram : Cmd := .seq compact (.seq keepEdges seekAll)

theorem ram_restrict {n e f m k l w : ℕ} {s : State}
    {R : Rotation n e f} {H : Rotation m k l} {v : Fin (m+1) → Fin (n+1)}
    (flags : Fin (n+1) → Bool)
    (order : s.regs 30 = n+1) (ends : Endpoints s R) (arr : Arrays s R)
    (mask : ∀ i, (s.arrs 227)[i.val]? = some (flags i).toNat)
    (size : (survivors flags).length = m+1)
    (names : ∀ i : Fin (m+1), v i = (survivors flags).get (Fin.cast size.symm i))
    (r : R.Restriction H v (R.inducedEdges v))
    (lengthEq : (retainedEdges R v).length = k)
    (ordered : ∀ j : Fin k, r.edge j = (retainedEdges R v).get (Fin.cast lengthEq.symm j))
    (fit : 2*e+2*k+2*(n+1)+2*(m+1)+30 < 2^w) :
    ∃ t cost, Exec w restrictProgram s t cost ∧ cost ≤ 400*(e+k+(n+1)+1) ∧
      Child.Packed t H ∧
      (∀ i, (t.arrs 229)[i.val]? = some (v i).val) ∧
      (∀ i, (t.arrs 228)[(v i).val]? = some (i.val+1)) ∧
      ∀ j, 234 < j → t.arrs j = s.arrs j := by
  obtain ⟨a, ca, compactRun, compactCost, count, vertex, deleted, _, _, keepA, regsA⟩ :=
    ram_compact (w := w) flags order mask (by omega)
  have vertexA (i : Fin (m+1)) :
      (a.arrs 229)[i.val]? = some (v i).val ∧
        (a.arrs 228)[(v i).val]? = some (i.val+1) := by
    let j := Fin.cast size.symm i
    have ok := vertex j
    change (a.arrs 229)[i.val]? = some ((survivors flags).get j).val ∧
      (a.arrs 228)[((survivors flags).get j).val]? = some (i.val+1) at ok
    rwa [← names i] at ok
  have outside (x : Fin (n+1)) (miss : ∀ i, v i ≠ x) : (a.arrs 228)[x.val]? = some 0 := by
    refine deleted x (Bool.eq_false_iff.mpr ?_)
    intro kept
    have hx : x ∈ survivors flags := List.mem_filter.mpr ⟨List.mem_finRange _, kept⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hx
    let j : Fin (m+1) := ⟨i, size ▸ hi⟩
    exact miss j ((names j).trans eq)
  have endpointsA : Endpoints a R := by
    refine ⟨(regsA 37 (by decide)).trans ends.1, ?_⟩
    rintro ⟨j, bit⟩
    cases bit
    · change (a.arrs 36)[j.val]? = _
      rw [keepA 36 (by decide) (by decide)]
      exact ends.2 (j, false)
    · change (a.arrs 37)[j.val]? = _
      rw [keepA 37 (by decide) (by decide)]
      exact ends.2 (j, true)
  obtain ⟨b, cb, edgeRun, edgeCost, edgeCount, _, direct, inverse, zero, tails, keepB, regsB⟩ :=
    ram_keep_edges (w := w) r lengthEq ordered endpointsA (fun i => (vertexA i).2) outside (by omega)
  have old : Arrays b R := by
    intro d
    unfold Arrays at arr
    rw [keepB 220 (by decide) (by decide) (by decide) (by decide),
      keepB 221 (by decide) (by decide) (by decide) (by decide),
      keepA 220 (by decide) (by decide), keepA 221 (by decide) (by decide)]
    exact arr d
  have mapped : SeekMap w (R.inducedEdges v) b := by
    intro j
    by_cases kept : R.inducedEdges v j
    · obtain ⟨i, rfl⟩ := (r.image j).mp kept
      exact ⟨i.val+1, direct i, by omega, by simp [kept]⟩
    · exact ⟨0, zero j kept, by omega, by simp [kept]⟩
  obtain ⟨t, cc, seekRun, seekCost, tables, _, _, keepT, regsT⟩ :=
    ram_seek_all r (by omega) old mapped direct inverse edgeCount
  have orderB : b.regs 151 = m+1 := (regsB 151 (by decide)).trans (count.trans size)
  have packed : Child.Packed t H := by
    refine ⟨(regsT 151 (by decide) (by decide) (by decide) (by decide)).trans orderB,
      (regsT 153 (by decide) (by decide) (by decide) (by decide)).trans edgeCount,
      ?_, fun a => (tables a).1, fun a => (tables a).2⟩
    rintro ⟨i, bit⟩
    cases bit
    · change (t.arrs 233)[i.val]? = _
      rw [keepT 233 (by decide) (by decide)]
      exact tails (i, false)
    · change (t.arrs 234)[i.val]? = _
      rw [keepT 234 (by decide) (by decide)]
      exact tails (i, true)
  use t, ca+(cb+cc)
  refine ⟨compactRun.seq (edgeRun.seq seekRun), by omega, packed, ?_, ?_, ?_⟩
  · intro i
    rw [keepT 229 (by decide) (by decide), keepB 229 (by decide) (by decide) (by decide) (by decide)]
    exact (vertexA i).1
  · intro i
    rw [keepT 228 (by decide) (by decide), keepB 228 (by decide) (by decide) (by decide) (by decide)]
    exact (vertexA i).2
  · intro j high
    have ne (a : ℕ) (ha : a ≤ 234) : j ≠ a := (ha.trans_lt high).ne.symm
    rw [keepT j (ne 231 (by decide)) (ne 232 (by decide)),
      keepB j (ne 226 (by decide)) (ne 230 (by decide)) (ne 233 (by decide)) (ne 234 le_rfl),
      keepA j (ne 228 (by decide)) (ne 229 (by decide))]

end DFlat.Ram.Physical
