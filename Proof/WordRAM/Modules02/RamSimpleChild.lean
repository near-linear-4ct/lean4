import RamPrimary
import RamMasked
import DFlat.Plane.PrimaryOrdered

/-! Simplify an arbitrary spherical rotation and complete it to a
triangulation on the same vertex set. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
open Classical

def simpleChild : Cmd := .seq Primary.program (.seq maskedRestrictProgram Child.program)

theorem ram_simple_child_packed {n e f w : Nat} {R : Rotation n e f} {s : State}
    (sphere : R.Spherical) (big : 4 ≤ n+1) (order : s.regs 30 = n+1)
    (ends : Endpoints s R) (arrays : Arrays s R) (width : wordSize 2 (n+1) ≤ w)
    (fit : 4*e+(n+1)+100 < 2^w) :
    ∃ t time, Exec w simpleChild s t time ∧ time ≤ 19000*(n+1+e+1) ∧
      t.regs 30 = n+1 ∧ (∀ a, 234 < a → (a < 650 ∨ 657 < a) → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ S : Rotation n k l, Child.Packed t S ∧ S.Simple ∧ S.Spherical ∧
        (∀ i j, S.H i j ↔ R.H i j ∧ i ≠ j) ∧
        ∃ m g, ∃ H : Rotation n m g, H.Triangulated ∧ (∀ i j, S.H i j → H.H i j) ∧
          Endpoints t H ∧ Arrays t H ∧ Degrees t H := by
  obtain ⟨l,S,simple,sph,adj,r,ordered⟩ := R.restrict_primary_ordered sphere (by omega)
  have small : ((List.finRange e).filter fun i => decide (R.primary i)).length ≤ e :=
    (List.length_filter_le _ _).trans List.length_finRange.le
  obtain ⟨a,ka,runA,feeA,_,mask,memA,regsA⟩ := Primary.ram_primary (w := w) order ends (by omega)
  have endsA : Endpoints a R := by
    refine ⟨(regsA 37 (.inl (by decide))).trans ends.1,?_⟩
    rintro ⟨i,bit⟩
    cases bit
    · change (a.arrs 36)[i.val]? = _
      rw [memA 36 (.inl (by decide))]; exact ends.2 (i,false)
    · change (a.arrs 37)[i.val]? = _
      rw [memA 37 (.inl (by decide))]; exact ends.2 (i,true)
  have arraysA : Arrays a R := by
    intro d
    rw [memA 220 (.inl (by decide)),memA 221 (.inl (by decide))]
    exact arrays d
  have ordA := (regsA 30 (.inl (by decide))).trans order
  obtain ⟨b,kb,runB,feeB,packed,_,_,_,memB,_,_⟩ :=
    ram_restrict_masked (w := w) r ordA endsA arraysA mask rfl ordered (by omega)
  obtain ⟨t,kt,runT,feeT,orderT,memT,m,g,H,tri,_,aug,endsT,arraysT,degT⟩ :=
    ram_child packed simple sph big width
  have base : Child.Packed t S := by
    refine ⟨(runT.regs_eq_of_not_mem_writtenRegs (r := 151) (by decide)).trans packed.order,
      (runT.regs_eq_of_not_mem_writtenRegs (r := 153) (by decide)).trans packed.edges,?_,?_,?_⟩
    · intro x
      rw [memT _ (by split <;> decide)]
      exact packed.tail x
    · intro x
      rw [memT 231 (by decide)]
      exact packed.around x
    · intro x
      rw [memT 232 (by decide)]
      exact packed.step x
  refine ⟨t,ka+(kb+kt),runA.seq (runB.seq runT),by omega,orderT,?_,
    _,l,S,base,simple,sph,adj,m,g,H,tri,aug.preserves.2.2,endsT,arraysT,degT⟩
  · intro j hi outside
    exact (memT j (Nat.le_trans (by decide : 226 ≤ 234) hi.le)).trans
      ((memB j hi).trans (memA j outside))

theorem ram_simple_child {n e f w : Nat} {R : Rotation n e f} {s : State}
    (sphere : R.Spherical) (big : 4 ≤ n+1) (order : s.regs 30 = n+1)
    (ends : Endpoints s R) (arrays : Arrays s R) (width : wordSize 2 (n+1) ≤ w)
    (fit : 4*e+(n+1)+100 < 2^w) :
    ∃ t time, Exec w simpleChild s t time ∧ time ≤ 19000*(n+1+e+1) ∧
      t.regs 30 = n+1 ∧ (∀ a, 234 < a → (a < 650 ∨ 657 < a) → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ H : Rotation n k l, H.Triangulated ∧
        (∀ i j, i ≠ j → R.H i j → H.H i j) ∧ Endpoints t H ∧ Arrays t H ∧ Degrees t H := by
  obtain ⟨t,time,run,fee,orderT,memT,k,l,S,packed,simple,sph,adj,m,g,H,tri,new,endsT,arraysT,degT⟩ :=
    ram_simple_child_packed sphere big order ends arrays width fit
  exact ⟨t,time,run,fee,orderT,memT,m,g,H,tri,fun i j h e => new i j ((adj i j).mpr ⟨e,h⟩),
    endsT,arraysT,degT⟩

end DFlat.Ram.Physical
