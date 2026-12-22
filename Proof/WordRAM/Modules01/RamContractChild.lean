import RamBulk
import RamUnpackRotation
import RamSimpleChild

/-! Run contraction, remove parallel edges, and complete the surviving
quotient to the next recursive input. -/

namespace DFlat.Ram.Physical.BulkRam
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
open Rotation.Bulk

def quotientBig : Expr := .op .lt (.const 3) (.reg 151)

def contractChild : Cmd :=
  .seq contract (.ite quotientBig (.seq unpackRotation simpleChild) (.assign 30 (.reg 151)))

theorem quotient_big_eval {s : State} {w N : Nat} (size : s.regs 151 = N)
    (fit : N+4 < 2^w) : quotientBig.eval w s = some (if 3 < N then 1 else 0) :=
  (eval_op (eval_const (by omega : 3 < 2^w))
    (show (Expr.reg 151).eval w s = some N by simp [size,show N < 2^w by omega])).trans
      (binop_lt (by omega))

theorem ram_contract_child_packed {n e f w : Nat} {s : State} {R : Rotation n e f} {kill : Fin e → Bool}
    (matching : Rotation.Bulk.Matching R kill) (large : 4 ≤ (vertices R kill).length)
    (order : s.regs 30 = n+1) (ends : Endpoints s R) (arrays : Arrays s R)
    (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (width : wordSize 2 (n+1) ≤ w) (fit : 4*e+2*(n+1)+100 < 2^w) :
    let m := (vertices R kill).length-1
    let phi := fun x => matching.vertexIndex.key (rep R kill x)
    ∃ t time, Exec w contractChild s t time ∧ time ≤ 20000*(n+1+e+1) ∧
      t.regs 30 = m+1 ∧
      (∀ x : Fin (n+1), (t.arrs 642)[x.val]? = some (rep R kill x).val ∧
        (t.arrs 228)[(rep R kill x).val]? = some ((phi x).val+1)) ∧
      (∀ a, 657 < a → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ S : Rotation m k l, Child.Packed t S ∧ S.Simple ∧ S.Spherical ∧
        (∀ i j, S.H i j ↔ ∃ x y, R.H x y ∧ i ≠ j ∧ phi x = i ∧ phi y = j) ∧
        ∃ p q, ∃ H : Rotation m p q, H.Triangulated ∧ (∀ i j, S.H i j → H.H i j) ∧
          Endpoints t H ∧ Arrays t H ∧ Degrees t H := by
  obtain ⟨nv,ne,vpos,_⟩ := matching.counts
  let m := (vertices R kill).length-1
  let k := (kept kill).length
  have vm : m+1 ≤ n+1 := by unfold m; omega
  have ek : k ≤ e := by unfold k; omega
  have big : 4 ≤ m+1 := by unfold m; omega
  obtain ⟨a,ka,ra,ta,packed,repA,_,memA,_,_⟩ :=
    ram_contract (w := w) matching order ends arrays mask fit
  obtain ⟨b,kb,rb,tb,orderB,endsB,arraysB⟩ :=
    ram_unpack_rotation (w := w) packed (by change m+1+2*k+10 < _; omega)
  obtain ⟨t,kt,rt,tt,orderT,memT,i,j,S,packedS,simpleS,sphereS,adj,p,q,H,tri,preserve,
      endsT,arraysT,degreesT⟩ :=
    ram_simple_child_packed (w := w) matching.numbered_sphere big orderB endsB arraysB
      ((wordSize_mono_right 2 vm).trans width) (by change 4*k+(m+1)+100 < _; omega)
  have test : quotientBig.eval w a = some 1 := by
    have h := quotient_big_eval (w := w) (show a.regs 151 = m+1 from packed.order) (by omega)
    simpa only [ite_eq_left (show 3 < m+1 by omega)] using h
  refine ⟨t,ka+(3+(kb+kt)),ra.seq (.ite_true test (by decide) (rb.seq rt)),by
    change kt ≤ 19000*(m+1+k+1) at tt
    change kb ≤ 200*(k+1) at tb
    omega,orderT,?_,?_,i,j,S,packedS,simpleS,sphereS,?_,p,q,H,tri,preserve,endsT,arraysT,degreesT⟩
  · intro x
    rw [(rb.seq rt).arrs_eq_of_not_mem_writtenArrs (a := 642) (by decide),
      (rb.seq rt).arrs_eq_of_not_mem_writtenArrs (a := 228) (by decide)]
    exact repA x
  · intro j hi
    refine (memT j ((show 234 < 657 by decide).trans hi) (.inr hi)).trans
      ((rb.arrs_eq_of_not_mem_writtenArrs ?_).trans (memA j ?_))
    · rw [show unpackRotation.writtenArrs = {36,37,220,221} by decide]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl|rfl) <;> exact (by decide : ¬ (657 : Nat) < _) hi
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact (by decide : ¬ (657 : Nat) < _) hi
  · intro x y
    constructor
    · intro edge
      exact (matching.numbered_adj x y).mp ((adj x y).mp edge).1
    · intro edge
      obtain ⟨i,j,link,ne,fwd,rev⟩ := edge
      exact (adj x y).mpr ⟨(matching.numbered_adj x y).mpr ⟨i,j,link,ne,fwd,rev⟩,ne⟩

theorem ram_contract_child {n e f w : Nat} {s : State} {R : Rotation n e f} {kill : Fin e → Bool}
    (matching : Rotation.Bulk.Matching R kill) (large : 4 ≤ (vertices R kill).length)
    (order : s.regs 30 = n+1) (ends : Endpoints s R) (arrays : Arrays s R)
    (mask : ∀ i : Fin e, (s.arrs 640)[i.val]? = some (kill i).toNat)
    (width : wordSize 2 (n+1) ≤ w) (fit : 4*e+2*(n+1)+100 < 2^w) :
    let m := (vertices R kill).length-1
    let phi := fun x => matching.vertexIndex.key (rep R kill x)
    ∃ t time, Exec w contractChild s t time ∧ time ≤ 20000*(n+1+e+1) ∧
      t.regs 30 = m+1 ∧
      (∀ x : Fin (n+1), (t.arrs 642)[x.val]? = some (rep R kill x).val ∧
        (t.arrs 228)[(rep R kill x).val]? = some ((phi x).val+1)) ∧
      (∀ a, 657 < a → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ H : Rotation m k l, H.Triangulated ∧
        (∀ x y, R.H x y → phi x ≠ phi y → H.H (phi x) (phi y)) ∧
        Endpoints t H ∧ Arrays t H ∧ Degrees t H := by
  obtain ⟨t,time,run,fee,orderT,repT,mem,k,l,S,packed,simple,sphere,adj,p,q,H,tri,keep,
      endsT,arrT,degT⟩ := ram_contract_child_packed matching large order ends arrays mask width fit
  exact ⟨t,time,run,fee,orderT,repT,mem,p,q,H,tri,
    fun x y edge distinct => keep _ _ ((adj _ _).mpr ⟨x,y,edge,distinct,rfl,rfl⟩),
    endsT,arrT,degT⟩

end DFlat.Ram.Physical.BulkRam
