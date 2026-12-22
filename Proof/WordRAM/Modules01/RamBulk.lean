import RamBulkTurns
import RamChild
import DFlat.Plane.BulkOrdered

/-! Contract a matching of edges, keeping all other edges in their
original order. The result may have parallel edges. -/

namespace DFlat.Ram.Physical.BulkRam
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
open Rotation.Bulk

def compactVertices : Cmd := KempeGraph.relocateCmd (Equiv.refl _) (Equiv.swap 227 641) compact

private theorem ram_compact_vertices {N w : Nat} {s : State} (flags : Fin N → Bool)
    (count : s.regs 30 = N) (mask : ∀ i : Fin N, (s.arrs 641)[i.val]? = some (flags i).toNat)
    (fit : N+10 < 2^w) :
    ∃ t time, Exec w compactVertices s t time ∧ time ≤ 21*N+9 ∧
      t.regs 151 = (survivors flags).length ∧
      (∀ j : Fin (survivors flags).length,
        let i := (survivors flags)[j.val]
        (t.arrs 229)[j.val]? = some i.val ∧ (t.arrs 228)[i.val]? = some (j.val+1)) := by
  let p : Arr ≃ Arr := Equiv.swap 227 641
  let u := KempeGraph.relocateState (Equiv.refl _) p.symm s
  have maskU (i : Fin N) : (u.arrs 227)[i.val]? = some (flags i).toNat := by
    change (s.arrs (p 227))[i.val]? = _
    rw [show p 227 = 641 by decide]
    exact mask i
  obtain ⟨v,time,run,fee,cnt,map,_,_,_,_,_⟩ := ram_compact (w := w) (s := u) flags count maskU fit
  let t := KempeGraph.relocateState (Equiv.refl _) p v
  have base : KempeGraph.relocateState (Equiv.refl _) p u = s := by
    apply State.ext
    · rfl
    · funext j
      exact congrArg s.arrs (p.apply_symm_apply j)
  have runT : Exec w compactVertices s t time := by
    rw [← base]
    exact KempeGraph.relocate_exec (Equiv.refl _) p run
  refine ⟨t,time,runT,fee,cnt,fun i => ?_⟩
  rw [show t.arrs 228 = v.arrs 228 from congrArg v.arrs (show p.symm 228 = 228 by decide),
      show t.arrs 229 = v.arrs 229 from congrArg v.arrs (show p.symm 229 = 229 by decide)]
  exact map i

private def contractTail (src dst : Arr) : Cmd :=
  writeArray 153 dst
    (.op .sub (.read 228 (.read 642 (.read src (.read 230 (.reg 94))))) (.const 1))

private theorem ram_contract_tail {n e k m w : Nat} {s : State} {src dst : Arr}
    (edge : Fin k → Fin e) (tail : Fin e → Fin n) (repr : Fin n → Fin n) (label : Fin n → Fin m)
    (count : s.regs 153 = k)
    (edgeInv : ∀ i, (s.arrs 230)[i.val]? = some (edge i).val)
    (oldTail : ∀ i, (s.arrs src)[i.val]? = some (tail i).val)
    (repAt : ∀ x, (s.arrs 642)[x.val]? = some (repr x).val)
    (labelAt : ∀ x, (s.arrs 228)[(repr x).val]? = some ((label x).val+1))
    (apart : src ≠ dst ∧ 228 ≠ dst ∧ 230 ≠ dst ∧ 642 ≠ dst)
    (fit : n+m+k+e+10 < 2^w) :
    ∃ t time, Exec w (contractTail src dst) s t time ∧ time ≤ 30*(k+1) ∧
      ∀ i : Fin k, (t.arrs dst)[i.val]? = some (label (tail (edge i))).val := by
  obtain ⟨t,time,run,fee,_,out,_,_⟩ := ram_write_array (w := w) (dst := dst)
    (value := .op .sub (.read 228 (.read 642 (.read src (.read 230 (.reg 94))))) (.const 1))
    (fun i => (label (tail (edge i))).val) (by decide : (153 : Reg) ≠ 94) count
    (by omega) (by omega) (by change (9 : Nat) ≤ 14; decide) (by
      intro i u cursor mem _
      have here : (Expr.reg 94).eval w u = some i.val :=
        by simp [cursor,show i.val < 2^w from i.isLt.trans (by omega)]
      have old := eval_read (a := 230) here (by rw [mem 230 apart.2.2.1]; exact edgeInv i)
        ((edge i).isLt.trans (by omega))
      have endpoint := eval_read (a := src) old (by rw [mem src apart.1]; exact oldTail _)
        ((tail (edge i)).isLt.trans (by omega))
      have repRead := eval_read (a := 642) endpoint (by rw [mem 642 apart.2.2.2]; exact repAt _)
        ((repr (tail (edge i))).isLt.trans (by omega))
      have coded := eval_read (a := 228) repRead (by rw [mem 228 apart.2.1]; exact labelAt _)
        (show (label (tail (edge i))).val+1 < 2^w by have := (label (tail (edge i))).isLt; omega)
      exact (eval_op (bop := .sub) coded (eval_const (by omega : 1 < 2^w))).trans
        (by simp [BinOp.eval,BinOp.raw,show (label (tail (edge i))).val < 2^w from (label (tail (edge i))).isLt.trans (by omega)]))
  exact ⟨t,time,run,fee,out⟩

def contract : Cmd :=
  .seq vertexMask (.seq compactVertices (.seq edgeMask (.seq maskedCompact
    (.seq (contractTail 36 233) (.seq (contractTail 37 234) turnTables)))))

theorem ram_contract {n e f w : Nat} {s : State} {R : Rotation n e f} {kill : Fin e → Bool}
    (matching : Rotation.Bulk.Matching R kill)
    (order : s.regs 30 = n+1) (ends : Endpoints s R) (arrays : Arrays s R)
    (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (fit : 4*e+2*(n+1)+100 < 2^w) :
    ∃ t time, Exec w contract s t time ∧ time ≤ 500*(n+1+e+1) ∧
      Child.Packed t matching.numbered ∧
      (∀ x : Fin (n+1), (t.arrs 642)[x.val]? = some (rep R kill x).val ∧
        (t.arrs 228)[(rep R kill x).val]? = some ((matching.vertexIndex.key (rep R kill x)).val+1)) ∧
      (∀ i, (t.arrs 229)[i.val]? = some (matching.vertexIndex.read i).val) ∧
      (∀ a, a ∉ ({226,228,229,230,231,232,233,234,641,642,650} : Finset Arr) →
        t.arrs a = s.arrs a) ∧ t.regs 30 = n+1 ∧ t.regs 37 = e := by
  obtain ⟨vc,ec,vpos,_⟩ := matching.counts
  let m := (vertices R kill).length-1
  let k := (kept kill).length
  let V := matching.vertexIndex
  let W := matching.edgeIndex
  let lab := fun x => V.key (rep R kill x)
  have smallM : m+1 ≤ n+1 := by unfold m; omega
  have smallK : k ≤ e := by unfold k; omega
  obtain ⟨a,ka,ra,ta,maskA,repA,_memA,regsA⟩ := ram_vertex_mask (w := w) matching order ends mask (by omega)
  obtain ⟨b,kb,rb,tb,countB,mapsB⟩ := ram_compact_vertices (w := w) (liveVertex R kill)
    ((regsA 30 (by decide) (by decide) (by decide)).trans order) maskA (by omega)
  have countV : b.regs 151 = m+1 := by rw [countB,vertices_order]; unfold m; omega
  have vertex (i : Fin (m+1)) :
      (b.arrs 229)[i.val]? = some (V.read i).val ∧ (b.arrs 228)[(V.read i).val]? = some (i.val+1) := by
    have size : (survivors (liveVertex R kill)).length = m+1 := by rw [vertices_order]; unfold m; omega
    let j := Fin.cast size.symm i
    have ok := mapsB j
    have same : (survivors (liveVertex R kill))[j.val] = V.read i := by
      rw [matching.vertex_read]
      exact List.getElem_of_eq (vertices_order (R := R) (kill := kill)) _
    change (b.arrs 229)[i.val]? = some (survivors (liveVertex R kill))[j.val].val ∧
      (b.arrs 228)[(survivors (liveVertex R kill))[j.val].val]? = some (i.val+1) at ok
    rwa [same] at ok
  have label (x : Fin (n+1)) :
      (b.arrs 228)[(rep R kill x).val]? = some ((lab x).val+1) := by
    have h := (vertex (lab x)).2
    rwa [show V.read (lab x) = rep R kill x from V.read_key _ (matching.represented x)] at h
  have maskB (i : Fin e) : (b.arrs 640)[i.val]? = some (kill i).toNat := by
    rw [(ra.seq rb).arrs_eq_of_not_mem_writtenArrs (a := 640) (by decide)]
    exact mask i
  have countE : b.regs 37 = e := ((ra.seq rb).regs_eq_of_not_mem_writtenRegs (by decide)).trans ends.1
  obtain ⟨c,kc,rc,tc,maskC,_,_⟩ := ram_edge_mask (w := w) countE maskB (by omega)
  obtain ⟨d,kd,rd,td,countD,mapsD,_,_,_,_,_⟩ := ram_masked_compact (w := w) (fun i => !(kill i))
    ((rc.regs_eq_of_not_mem_writtenRegs (by decide)).trans countE) maskC (by omega)
  change d.regs 153 = k at countD
  have edge (i : Fin k) : (d.arrs 230)[i.val]? = some (W.read i).val ∧
      (d.arrs 226)[(W.read i).val]? = some (i.val+1) := mapsD i
  have runD := ra.seq (rb.seq (rc.seq rd))
  have repD (x : Fin (n+1)) : (d.arrs 642)[x.val]? = some (rep R kill x).val := by
    rw [(rb.seq (rc.seq rd)).arrs_eq_of_not_mem_writtenArrs (a := 642) (by decide)]
    exact repA x
  have labelD (x : Fin (n+1)) : (d.arrs 228)[(rep R kill x).val]? = some ((lab x).val+1) := by
    rw [(rc.seq rd).arrs_eq_of_not_mem_writtenArrs (a := 228) (by decide)]
    exact label x
  have inputL (i : Fin e) : (d.arrs 36)[i.val]? = some (R.tail (i,false)).val := by
    rw [runD.arrs_eq_of_not_mem_writtenArrs (a := 36) (by decide)]
    exact ends.2 (i,false)
  have inputR (i : Fin e) : (d.arrs 37)[i.val]? = some (R.tail (i,true)).val := by
    rw [runD.arrs_eq_of_not_mem_writtenArrs (a := 37) (by decide)]
    exact ends.2 (i,true)
  obtain ⟨u,ku,ru,tu,left⟩ := ram_contract_tail (w := w) (src := 36) (dst := 233)
    W.read (fun i => R.tail (i,false)) (rep R kill) lab countD
    (fun i => (edge i).1) inputL repD labelD (by decide) (by omega)
  obtain ⟨v,kv,rv,tv,right⟩ := ram_contract_tail (w := w) (src := 37) (dst := 234)
    W.read (fun i => R.tail (i,true)) (rep R kill) lab
    ((ru.regs_eq_of_not_mem_writtenRegs (by decide)).trans countD)
    (fun i => by rw [ru.arrs_eq_of_not_mem_writtenArrs (a := 230) (by decide)]; exact (edge i).1)
    (fun i => by rw [ru.arrs_eq_of_not_mem_writtenArrs (a := 37) (by decide)]; exact inputR i)
    (fun x => by rw [ru.arrs_eq_of_not_mem_writtenArrs (a := 642) (by decide)]; exact repD x)
    (fun x => by rw [ru.arrs_eq_of_not_mem_writtenArrs (a := 228) (by decide)]; exact labelD x)
    (by decide) (by omega)
  have both := ru.seq rv
  have old : Arrays v R := by
    intro x
    rw [(runD.seq both).arrs_eq_of_not_mem_writtenArrs (a := 220) (by decide),
      (runD.seq both).arrs_eq_of_not_mem_writtenArrs (a := 221) (by decide)]
    exact arrays x
  have maskV (i : Fin e) : (v.arrs 640)[i.val]? = some (kill i).toNat := by
    rw [(runD.seq both).arrs_eq_of_not_mem_writtenArrs (a := 640) (by decide)]
    exact mask i
  have steps (d : Plane.Dart k) :
      Cut.arc W (matching.numbered.step d) = skip R kill (R.step (Cut.arc W d)) :=
    step_read W matching d
  obtain ⟨t,kt,rt,tt,turn,_,_,_,_⟩ := ram_turn_tables (w := w) W steps (by omega : 2*e+2*k+20 < 2^w)
    old maskV (fun i => by rw [both.arrs_eq_of_not_mem_writtenArrs (a := 226) (by decide)]; exact (edge i).2)
    (fun i => by rw [both.arrs_eq_of_not_mem_writtenArrs (a := 230) (by decide)]; exact (edge i).1)
    ((both.regs_eq_of_not_mem_writtenRegs (by decide)).trans countD)
  have mid := rc.seq (rd.seq (ru.seq (rv.seq rt)))
  have run : Exec w contract s t (ka+(kb+(kc+(kd+(ku+(kv+kt)))))) := ra.seq (rb.seq mid)
  have packed : Child.Packed t matching.numbered := by
    refine ⟨(mid.regs_eq_of_not_mem_writtenRegs (by decide)).trans countV,
      ((ru.seq (rv.seq rt)).regs_eq_of_not_mem_writtenRegs (by decide)).trans countD,
      ?_,fun d => (turn d).1,fun d => (turn d).2⟩
    rintro ⟨i,bit⟩
    cases bit
    · change (t.arrs 233)[i.val]? = some (lab (R.tail (W.read i,false))).val
      rw [(rv.seq rt).arrs_eq_of_not_mem_writtenArrs (a := 233) (by decide)]
      exact left i
    · change (t.arrs 234)[i.val]? = some (lab (R.tail (W.read i,true))).val
      rw [rt.arrs_eq_of_not_mem_writtenArrs (a := 234) (by decide)]
      exact right i
  refine ⟨t,_,run,by omega,packed,?_,?_,?_,
    (run.regs_eq_of_not_mem_writtenRegs (by decide)).trans order,
    (run.regs_eq_of_not_mem_writtenRegs (by decide)).trans ends.1⟩
  · intro x
    rw [(ru.seq (rv.seq rt)).arrs_eq_of_not_mem_writtenArrs (a := 642) (by decide),
      (ru.seq (rv.seq rt)).arrs_eq_of_not_mem_writtenArrs (a := 228) (by decide)]
    exact ⟨repD x,labelD x⟩
  · intro i
    rw [mid.arrs_eq_of_not_mem_writtenArrs (a := 229) (by decide)]
    exact (vertex i).1
  · intro a outside
    exact run.arrs_eq_of_not_mem_writtenArrs (by
      rwa [show contract.writtenArrs = {226,228,229,230,231,232,233,234,641,642,650} by decide])

end DFlat.Ram.Physical.BulkRam
