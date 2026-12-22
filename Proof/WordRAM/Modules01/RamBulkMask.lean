import RamMaskedCompact
import RamWriteArray
import RamBridge
import DFlat.Plane.BulkLabels

/-! Read a matching of contracted edges, and identify each discarded
vertex with the surviving endpoint of its edge. -/

namespace DFlat.Ram.Physical.BulkRam
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
open Rotation.Bulk
variable {n e f w : Nat} {R : Rotation n e f} {kill : Fin e → Bool} {s : State}

def liveVertex (R : Rotation n e f) (kill : Fin e → Bool) (x : Fin (n+1)) : Bool :=
  !(ends R kill true).contains x

@[simp] theorem vertices_order : survivors (liveVertex R kill) = vertices R kill := rfl
@[simp] theorem edges_order : survivors (fun i => !(kill i)) = kept kill := rfl

def edgeMask : Cmd :=
  writeArray 37 650 (.op .sub (.const 1) (.read 640 (.reg 94)))

theorem ram_edge_mask (count : s.regs 37 = e)
    (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat) (fit : e+10 < 2^w) :
    ∃ t time, Exec w edgeMask s t time ∧ time ≤ 30*(e+1) ∧
      (∀ i : Fin e, (t.arrs 650)[i.val]? = some (!(kill i)).toNat) ∧
      (∀ a, a ≠ 650 → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  obtain ⟨t,time,run,fee,_,out,mem,regs⟩ := ram_write_array (w := w) (dst := 650)
    (value := .op .sub (.const 1) (.read 640 (.reg 94))) (fun i => (!(kill i)).toNat)
    (by decide : (37 : Reg) ≠ 94) count (by omega) (by omega)
    (by change (6 : Nat) ≤ 14; decide) (by
      intro i u cur arrays _
      have idx : (Expr.reg 94).eval w u = some i.val := by
        simp [cur,show i.val < 2^w from i.isLt.trans (by omega)]
      have input : (Expr.read 640 (.reg 94)).eval w u = some (kill i).toNat :=
        eval_read idx (by rw [arrays 640 (by decide)]; exact mask i)
          ((Bool.toNat_le _).trans_lt (by omega))
      have out := eval_op (bop := .sub) (eval_const (by omega : 1 < 2^w)) input
      cases bit : kill i <;> simp only [bit,Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false] at out ⊢
      · exact out.trans (checkWord_of_lt (by omega : 1 < 2^w))
      · exact out.trans (checkWord_of_lt (by omega : 0 < 2^w)))
  exact ⟨t,time,run,fee,out,mem,regs⟩

private def vertexStep : Cmd :=
  .ite (.read 640 (.reg 660))
    (.seq (.assign 661 (.read 37 (.reg 660)))
      (.seq (.write 641 (.reg 661) (.const 0)) (.write 642 (.reg 661) (.read 36 (.reg 660)))))
    .skip

def vertexMask : Cmd :=
  .seq (writeArray 30 641 (.const 1))
    (.seq (writeArray 30 642 (.reg 94))
      (.seq (.assign 660 (.const 0)) (forUp 660 (.reg 37) vertexStep)))

private def Removed (R : Rotation n e f) (kill : Fin e → Bool) (j : Nat) (x : Fin (n+1)) : Prop :=
  ∃ i : Fin e, i.val < j ∧ kill i = true ∧ R.tail (i,true) = x

private structure MaskAt (R : Rotation n e f) (kill : Fin e → Bool) (j : Nat) (u : State) : Prop where
  cursor : u.regs 660 = j
  tails : Endpoints u R
  flags : ∀ i : Fin e, (u.arrs 640)[i.val]? = some (kill i).toNat
  maskSize : (u.arrs 641).length = n+1
  repSize : (u.arrs 642).length = n+1
  removed : ∀ (i : Fin e), i.val < j → kill i = true →
    (u.arrs 641)[(R.tail (i,true)).val]? = some 0 ∧
      (u.arrs 642)[(R.tail (i,true)).val]? = some (R.tail (i,false)).val
  live : ∀ (x : Fin (n+1)), ¬Removed R kill j x →
    (u.arrs 641)[x.val]? = some 1 ∧ (u.arrs 642)[x.val]? = some x.val

private theorem vertex_step (matchR : Rotation.Bulk.Matching R kill) (i : Fin e)
    (fit : n+1+e+10 < 2^w) (h : MaskAt R kill i.val s) :
    ∃ t k, Exec w vertexStep s t k ∧ k ≤ 21 ∧
      MaskAt R kill (i.val+1) (t.setReg 660 (i.val+1)) ∧ t.regs 660 = i.val := by
  have read : (Expr.reg 660).eval w s = some i.val :=
    by simp [h.cursor,show i.val < 2^w from i.isLt.trans (by omega)]
  have flag : (Expr.read 640 (.reg 660)).eval w s = some (kill i).toNat :=
    eval_read read (h.flags i) ((Bool.toNat_le _).trans_lt (by omega))
  by_cases dead : kill i = true
  · let x := R.tail (i,true)
    let y := R.tail (i,false)
    let a := s.setReg 661 x.val
    let b := a.writeArr 641 x.val 0
    let t := b.writeArr 642 x.val y.val
    let z := t.setReg 660 (i.val+1)
    have address : (Expr.read 37 (.reg 660)).eval w s = some x.val :=
      eval_read read (h.tails.2 (i,true)) (x.isLt.trans (by omega))
    have addrA : (Expr.reg 661).eval w a = some x.val :=
      by simp [a,show x.val < 2^w from x.isLt.trans (by omega)]
    have addrB : (Expr.reg 661).eval w b = some x.val := addrA
    have valueB : (Expr.read 36 (.reg 660)).eval w b = some y.val :=
      eval_read read (by simpa [b,a] using h.tails.2 (i,false)) (y.isLt.trans (by omega))
    have roomA : x.val < (a.arrs 641).length := by simpa [a,h.maskSize] using x.isLt
    have roomB : x.val < (b.arrs 642).length := by simpa [b,a,h.repSize] using x.isLt
    have run : Exec w vertexStep s t 12 :=
      Exec.ite_true (by simpa [dead] using flag : (Expr.read 640 (.reg 660)).eval w s = some 1) (by decide)
        ((Exec.assign (r := 661) address).seq
          ((Exec.write (a := 641) addrA (eval_const (by omega : 0 < 2^w)) roomA).seq
            (Exec.write (a := 642) addrB valueB roomB)))
    have mask : z.arrs 641 = (s.arrs 641).set x.val 0 := by simp [z,t,b,a]
    have rep : z.arrs 642 = (s.arrs 642).set x.val y.val := by simp [z,t,b,a]
    have tails : Endpoints z R := by
      refine ⟨by simpa [z,t,b,a] using h.tails.1,?_⟩
      rintro ⟨j,bit⟩
      cases bit
      · simpa [z,t,b,a] using h.tails.2 (j,false)
      · simpa [z,t,b,a] using h.tails.2 (j,true)
    refine ⟨t,_,run,by decide,⟨rfl,tails,fun j => by simpa [z,t,b,a] using h.flags j,
      by change (z.arrs 641).length = _; simp [mask,h.maskSize],
      by change (z.arrs 642).length = _; simp [rep,h.repSize],?_,?_⟩,by simpa [t,b,a] using h.cursor⟩
    · intro j before gone
      by_cases eq : j = i
      · subst j
        rw [mask,rep]
        exact ⟨List.getElem?_set_self (h.maskSize.symm ▸ x.isLt),
          List.getElem?_set_self (h.repSize.symm ▸ x.isLt)⟩
      have distinct : x.val ≠ (R.tail (j,true)).val := by
        intro same
        have d := matchR.unique dead gone (Fin.ext same)
        exact eq (congrArg Prod.fst d.symm)
      rw [mask,rep,List.getElem?_set_ne distinct,List.getElem?_set_ne distinct]
      exact h.removed j (by
        have distinctVal : j.val ≠ i.val := fun same => eq (Fin.ext same)
        omega) gone
    · intro v live
      have distinct : x.val ≠ v.val := fun same => live ⟨i,by omega,dead,Fin.ext same⟩
      rw [mask,rep,List.getElem?_set_ne distinct,List.getElem?_set_ne distinct]
      exact h.live v (fun ⟨j,lt,gone,eq⟩ => live ⟨j,by omega,gone,eq⟩)
  · have flag0 : (Expr.read 640 (.reg 660)).eval w s = some 0 := by
      have eq : kill i = false := Bool.eq_false_iff.mpr dead
      simpa [eq] using flag
    let z := s.setReg 660 (i.val+1)
    have tails : Endpoints z R := ⟨by simpa [z] using h.tails.1,h.tails.2⟩
    refine ⟨s,3,Exec.ite_false flag0 (Exec.skip _),by decide,
      ⟨rfl,tails,h.flags,h.maskSize,h.repSize,?_,?_⟩,h.cursor⟩
    · intro j before gone
      have ne : j.val ≠ i.val := fun same => dead ((Fin.ext same : j = i) ▸ gone)
      exact h.removed j (by omega) gone
    · intro v live
      exact h.live v (fun ⟨j,lt,gone,eq⟩ => live ⟨j,by omega,gone,eq⟩)

theorem ram_vertex_mask (matchR : Rotation.Bulk.Matching R kill) (order : s.regs 30 = n+1)
    (tails : Endpoints s R) (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (fit : n+1+e+10 < 2^w) :
    ∃ t time, Exec w vertexMask s t time ∧ time ≤ 100*(n+1+e+1) ∧
      (∀ x, (t.arrs 641)[x.val]? = some (liveVertex R kill x).toNat) ∧
      (∀ x, (t.arrs 642)[x.val]? = some (rep R kill x).val) ∧
      (∀ a, a ≠ 641 → a ≠ 642 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 94 → r ≠ 660 → r ≠ 661 → t.regs r = s.regs r := by
  obtain ⟨a,ka,ra,ta,lenA,atA,memA,regsA⟩ :=
    ram_write_array (w := w) (dst := 641) (value := .const 1) (fun _ : Fin (n+1) => 1)
      (by decide : (30 : Reg) ≠ 94) order (by omega) (by omega)
      (by decide) (fun _ _ _ _ _ => eval_const (by omega))
  obtain ⟨b,kb,rb,tb,lenB,atB,memB,regsB⟩ :=
    ram_write_array (w := w) (dst := 642) (value := .reg 94) (Fin.val : Fin (n+1) → Nat)
      (by decide : (30 : Reg) ≠ 94) ((regsA 30 (by decide)).trans order) (by omega) (by omega)
      (by decide) (fun i _ cur _ _ => by simp [cur,show i.val < 2^w from i.isLt.trans (by omega)])
  let start := b.setReg 660 0
  have initial : MaskAt R kill 0 start := by
    have others (j : Arr) (ha : j ≠ 641) (hb : j ≠ 642) : start.arrs j = s.arrs j :=
      (memB j hb).trans (memA j ha)
    refine ⟨rfl,⟨?_,?_⟩,fun i => by rw [others 640 (by decide) (by decide)]; exact mask i,
      ?_,lenB,fun i hi _ => by omega,?_⟩
    · simpa [start,regsB 37 (by decide),regsA 37 (by decide)] using tails.1
    · rintro ⟨i,bit⟩
      cases bit
      · change (start.arrs 36)[i.val]? = _
        rw [others 36 (by decide) (by decide)]; exact tails.2 (i,false)
      · change (start.arrs 37)[i.val]? = _
        rw [others 37 (by decide) (by decide)]; exact tails.2 (i,true)
    · simpa [start,memB 641 (by decide)] using lenA
    · intro x _
      exact ⟨by simpa only [start,State.setReg_arrs,memB 641 (by decide)] using atA x, atB x⟩
  have step : ∀ i < e, ⦃MaskAt R kill i⦄[w] vertexStep
      ⦃fun t => MaskAt R kill (i+1) (t.setReg 660 (i+1)) ∧ t.regs 660 = i⦄ ≤ fun _ => 21 :=
    fun i hi _ h => vertex_step matchR ⟨i,hi⟩ fit h
  have bound : e < 2^w := by omega
  have test (i : Nat) (_ : i ≤ e) (u : State) (h : MaskAt R kill i u) :
      u.regs 660 = i ∧ (Expr.reg 37).eval w u = some e := ⟨h.cursor,by simp [h.tails.1,bound]⟩
  obtain ⟨t,k,loop,cost,final⟩ :=
    Triple.forUp_const (MaskAt R kill) e 21 (by omega) bound test step _ initial
  change k ≤ 3+e*28 at cost
  have run : Exec w vertexMask s t (ka+(kb+(2+k))) :=
    ra.seq (rb.seq ((exec_setc (by omega)).seq loop))
  have cells (x : Fin (n+1)) :
      (t.arrs 641)[x.val]? = some (liveVertex R kill x).toNat ∧
        (t.arrs 642)[x.val]? = some (rep R kill x).val := by
    by_cases gone : x ∈ ends R kill true
    · obtain ⟨i,h,rfl⟩ := mem_ends.mp gone
      rw [matchR.rep_lost h]
      simpa [liveVertex,gone] using final.removed i i.isLt h
    · have live : ¬Removed R kill e x := fun ⟨i,_,h,eq⟩ => gone (mem_ends.mpr ⟨i,h,eq⟩)
      rw [rep_kept (mem_vertices.mpr gone)]
      simpa [liveVertex,gone] using final.live x live
  refine ⟨t,_,run,by omega,fun x => (cells x).1,fun x => (cells x).2,?_,?_⟩
  · intro j neA neB
    apply run.arrs_eq_of_not_mem_writtenArrs
    rw [show vertexMask.writtenArrs = {641,642} by decide]
    simp [neA,neB]
  · intro r neA neB neC
    apply run.regs_eq_of_not_mem_writtenRegs
    rw [show vertexMask.writtenRegs = {94,660,661} by decide]
    simp [neA,neB,neC]

end DFlat.Ram.Physical.BulkRam
