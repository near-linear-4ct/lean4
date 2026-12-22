import RamKempeEdges
import RamKempeParse
import RamCSRPack

/-! Build the packed CSR inputs for all three Kempe component passes. -/
namespace DFlat.Ram.Physical.KempeGraph
open GraphMinor.Compute Plane Plane.Rotation

private def csrOne (part : Fin 3) : Cmd :=
  .seq (filterEdges part) (.seq kempeParse (packCSR 422 423 424 (csrArray part)))

def csrProgram : Cmd := .seq (csrOne 0) (.seq (csrOne 1) (csrOne 2))

private def CsrFrame (part : Fin 3) (s t : State) : Prop :=
  ∀ a : Arr, a ≠ csrArray part → (a < 420 ∨ 424 < a) → t.arrs a = s.arrs a

variable {w n e f : Nat} {s : State} {G : Rotation n e f}
    {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Outside.Color}

private theorem ram_csr_one (tri : G.Triangulated) (part : Fin 3) (sparse : e ≤ 3*(n+1))
    (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1) (ends : Endpoints s G)
    (stored : PaintAt s active paint) :
    ∃ t time, Exec w (csrOne part) s t time ∧ time ≤ 1000*(n+1) ∧
      CSR (graph G tri active paint part) (t.arrs (csrArray part)) ∧
      CsrFrame part s t ∧ t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  let edges := kempeEdges G active paint part
  have small : edges.length ≤ e := kempeEdges_le G active paint part
  have simple := kempeEdges_valid tri active paint part
  obtain ⟨u,first,scan,scanTime,⟨extra,input⟩,scanFrame,sizeU,edgesU⟩ := filter_edges part fit size ends stored
  have packedFit : n+1+2*edges.length+10 < 2^w := by omega
  obtain ⟨v,second,parse,parseTime,nv,mv,adj,physical,parseFrame,sizeV,edgesV⟩ :=
    kempe_parse simple packedFit input
  have outBound : csrArray part < 420 :=
    (Nat.add_lt_add_left part.isLt 410).trans_le (by decide : 410+3 ≤ 420)
  obtain ⟨t,third,pack,packTime,_,csr,packFrame,packRegs⟩ :=
    ram_pack_csr (outBound.trans (by decide : 420 < 422)).ne.symm
      (outBound.trans (by decide : 420 < 423)).ne.symm (outBound.trans (by decide : 420 < 424)).ne.symm
      nv mv adj physical (packed_entries_length simple) packedFit
  refine ⟨t,_,scan.seq (parse.seq pack),?_,csr,?_,?_,?_⟩
  · have p : second ≤ 23*(n+1)+88*edges.length+27 := parseTime
    have q : third ≤ 30*(n+1)+40*edges.length+40 := packTime
    omega
  · intro a other scratch
    have ne (j : Arr) (lo : 420 ≤ j) (hi : j ≤ 424) : a ≠ j := by
      rcases scratch with h | h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    exact (packFrame a other).trans ((parseFrame a (ne 421 (by decide) (by decide))
       (ne 422 (by decide) (by decide)) (ne 423 (by decide) (by decide))
       (ne 424 (by decide) (by decide))).trans (scanFrame a (ne 420 (by decide) (by decide))))
  · exact (packRegs 30 (.inl (by decide))).trans (sizeV.trans sizeU)
  · exact (packRegs 37 (.inl (by decide))).trans (edgesV.trans edgesU)

private theorem carry_inputs {u t : State} {part : Fin 3} (frame : CsrFrame part u t)
    (edges : t.regs 37 = u.regs 37) (ends : Endpoints u G) (stored : PaintAt u active paint) :
    Endpoints t G ∧ PaintAt t active paint := by
  have out : 410 ≤ csrArray part := Nat.le_add_right _ _
  have keep (a : Arr) (small : a < 410) : t.arrs a = u.arrs a :=
    frame a (small.trans_le out).ne (.inl (small.trans (by decide)))
  refine ⟨⟨edges.trans ends.1,?_⟩,⟨?_,?_⟩⟩
  · intro a
    rw [keep _ (by split <;> decide)]
    exact ends.2 a
  · intro a
    rw [keep 400 (by decide)]
    exact stored.mask a
  · intro a
    rw [keep 401 (by decide)]
    exact stored.colors a

theorem ram_kempe_csrs (tri : G.Triangulated) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (size : s.regs 30 = n+1) (ends : Endpoints s G)
    (stored : PaintAt s active paint) (width : wordSize 4 (n+1) ≤ w) :
    ∃ t time, Exec w csrProgram s t time ∧ time ≤ 3000*(n+1) ∧
      (∀ part : Fin 3, CSR (graph G tri active paint part) (t.arrs (csrArray part))) ∧
      (∀ a : Arr, (a < 410 ∨ 412 < a) → (a < 420 ∨ 424 < a) → t.arrs a = s.arrs a) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  have sparse : e ≤ 3*(n+1) := by rw [tri.size_exact]; exact Nat.sub_le _ _
  have fit : n+1+2*e+10 < 2^w := by
    have pow : (n+1+2)^4 < 2^w := (pow_lt_two_pow_wordSize (by decide) (n+1)).trans_le
      (Nat.pow_le_pow_right (by decide) width)
    have cube : 9 ≤ (n+1+2)^3 := (show 9 ≤ 3^3 by decide).trans
      (Nat.pow_le_pow_left (show 3 ≤ n+1+2 by omega) 3)
    have grow := Nat.mul_le_mul_right (n+1+2) cube
    rw [show (n+1+2)^4 = (n+1+2)^3*(n+1+2) by rw [Nat.pow_succ]] at pow
    omega
  obtain ⟨a,ka,runA,timeA,csrA,frameA,orderA,edgesA⟩ := ram_csr_one tri 0 sparse fit size ends stored
  obtain ⟨endsA,paintA⟩ := carry_inputs frameA edgesA ends stored
  obtain ⟨b,kb,runB,timeB,csrB,frameB,orderB,edgesB⟩ :=
    ram_csr_one tri 1 sparse fit (orderA.trans size) endsA paintA
  obtain ⟨endsB,paintB⟩ := carry_inputs frameB edgesB endsA paintA
  obtain ⟨t,kc,runC,timeC,csrC,frameC,orderC,edgesC⟩ :=
    ram_csr_one tri 2 sparse fit (orderB.trans (orderA.trans size)) endsB paintB
  refine ⟨t,_,runA.seq (runB.seq runC),by omega,?_,?_,
    orderC.trans (orderB.trans orderA),edgesC.trans (edgesB.trans edgesA)⟩
  · intro part
    fin_cases part
    · rw [frameC _ (by decide) (by decide), frameB _ (by decide) (by decide)]
      exact csrA
    · rw [frameC _ (by decide) (by decide)]
      exact csrB
    · exact csrC
  · intro j output scratch
    have ne (p : Fin 3) : j ≠ csrArray p := by
      rcases output with h | h
      · exact (h.trans_le (Nat.le_add_right 410 p.val)).ne
      · exact ((Nat.add_le_add_left (Nat.le_of_lt_succ p.isLt) 410).trans_lt h).ne.symm
    exact (frameC j (ne 2) scratch).trans ((frameB j (ne 1) scratch).trans (frameA j (ne 0) scratch))

end DFlat.Ram.Physical.KempeGraph
