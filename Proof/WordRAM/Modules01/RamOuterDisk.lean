import RamOuterRim
import RamDiskState
import RamFiveChoice
import RamDiskInit

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Tile Physical

private def seedApex : Cmd := .seq (.assign 713 (.read 708 (.reg 650))) Board.apexActive

def seedMenuBoundary : Cmd :=
  .ite (.reg 711)
    (.seq (Board.boundaryGather5 709 710 711) (.ite (.op .lt (.const 2) (.reg 712)) seedApex .skip))
    .skip

variable {n m k l w M e f : ℕ} {H : Rotation m k l} {u : State}
    {B : Tile.Board H} {o : B.Ordering}

theorem ram_seed_menu_root (root : u.regs 711 = 0) :
    Exec w seedMenuBoundary u u 2 :=
  .ite_false (LookupEval.reg root (Nat.two_pow_pos w)) (.skip u)

theorem ram_seed_menu_triangle (F : B.OrderedFilling o) (i : Fin o.rings.length)
    (kind : B.kind (o.rings.get i) = 0) {v : Fin (m+1) → Fin (n+1)}
    (snap : RimSnapshot v u (B.poly (o.rings.get i)))
    (key : Fin (B.vertices.length-1+1) → Fin M)
    (map : ∀ x, (u.arrs 708)[x.val]? = some (key x).val)
    (fit : B.vertices.length-1+1+M+n+1+30 < 2^w) :
    ∃ t time, Exec w seedMenuBoundary u t time ∧ time ≤ 370 ∧
      (t.arrs 728)[0]? = some (v (H.tail ((B.poly (o.rings.get i)).dart 0))).val ∧
      (∀ a : Arr, a ≠ 727 → a ≠ 728 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j ≠ 94 → j ≠ 799 → t.regs j = u.regs j := by
  let b := B.poly (o.rings.get i)
  let N := rim (B.kind (o.rings.get i))
  have eq : N = 3 := by change rim (B.kind (o.rings.get i)) = 3; rw [kind]; rfl
  have positive : 0 < N := by omega
  let localId (j : Fin N) := F.vi.key (.inl (H.tail (b.dart j.val)))
  let globalId (j : Fin N) := v (H.tail (b.dart j.val))
  obtain ⟨t,time,run,tm,_,_,data,arrs,regs⟩ :=
    Board.ram_boundary_gather5 (w:=w) (filled:=709) (names:=710) (count:=711)
      localId globalId key positive (by omega) snap.length (by decide) (by decide)
      (fun j => by change _ = some (F.vi.key (.inl (H.tail (b.dart j.val)))).val
                   rw [F.old_vertex_key]; exact snap.original j) snap.names map (by omega)
  have rimAt : (Expr.reg 711).eval w u = some N := LookupEval.reg snap.length (by omega)
  have zero : u.regs 712 = 0 := snap.code.trans (congrArg Fin.val kind)
  have capCode : t.regs 712 = 0 := (regs 712 (by decide) (by decide)).trans zero
  have noApex := (eval_op (bop:=.lt) (eval_const (s:=t) (show 2 < 2^w by omega))
    (LookupEval.reg capCode (by omega))).trans (binop_lt (show 1 < 2^w by omega))
  have noApex' : (Expr.op .lt (.const 2) (.reg 712)).eval w t = some 0 := by simpa using noApex
  exact ⟨t,1+(time+4),.ite_true rimAt positive.ne' (run.seq (.ite_false noApex' (.skip t))),
    by omega,by simpa only [globalId,Board.paddedPosition,Fin.val_zero,Nat.zero_mod] using (data 0).2,arrs,regs⟩

theorem ram_seed_outer_disk (F : B.OrderedFilling o) (i : Fin o.rings.length) (row : i.val = 0)
    (star : hub (B.kind (o.rings.get i)) = true) {v : Fin (m+1) → Fin (n+1)}
    (snap : RimSnapshot v u (B.poly (o.rings.get i)))
    (S : Rotation (M-1) e f) (positive : 0 < M) (simple : S.Simple)
    (sparse : e ≤ 3*(M-1+1)) (width : wordSize 4 (M-1+1) ≤ w)
    (fit : M-1+1+2*e+100 < 2^w)
    (key : Fin (B.vertices.length-1+1) → Fin (M-1+1))
    (map : ∀ x, (u.arrs 708)[x.val]? = some (key x).val)
    (size : u.regs 650 = m+1) (order : u.regs 30 = M-1+1) (ends : Endpoints u S)
    (paint : Fin (M-1+1) → Fin 4)
    (word : B.vertices.length-1+1+(M-1+1)+n+1+30 < 2^w) :
    let face := o.rings.get i
    let k := B.kind face
    let b := B.poly face
    let idAt (a : Fin 5) := F.vi.key (.inl (H.tail (b.dart (a.val%rim k))))
    let apex := key (F.vi.key (.inr face))
    let c : Disk.Context := ⟨M-1,e,f,S,fun x => decide (x ≠ apex),fun a => key (idAt a),w,
      simple,sparse,width,fit⟩
    ∃ t time, Exec w seedMenuBoundary u t time ∧ time ≤ 400+30*(M+1) ∧ Disk.Memory c t ∧
      Disk.Names ⟨c,t,Disk.initialValues paint⟩ (fun a => (v (H.tail (b.dart (a.val%rim k)))).val) ∧
      (∀ a : Arr, a ≠ 727 → a ≠ 728 → a ≠ 400 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j ≠ 94 → j ≠ 799 → j ≠ 713 → t.regs j = u.regs j := by
  dsimp only
  let face := o.rings.get i
  let k := B.kind face
  let b := B.poly face
  let localId (j : Fin (rim k)) := F.vi.key (.inl (H.tail (b.dart j.val)))
  let globalId (j : Fin (rim k)) := v (H.tail (b.dart j.val))
  let apex := key (F.vi.key (.inr face))
  have rimBounds (k : Kind) : 0 < rim k ∧ rim k ≤ 5 := by fin_cases k <;> decide
  have positiveRim := (rimBounds k).1
  have short := (rimBounds k).2
  obtain ⟨a,time,run,tm,_,_,data,arrs,regs⟩ :=
    Board.ram_boundary_gather5 (w:=w) (filled:=709) (names:=710) (count:=711)
      localId globalId key positiveRim short snap.length (by decide) (by decide)
      (fun j => by change _ = some (F.vi.key (.inl (H.tail (b.dart j.val)))).val
                   rw [F.old_vertex_key]; exact snap.original j) snap.names map (by omega)
  have hubAt : (F.vi.key (.inr face)).val = m+1 := by
    rw [F.new_vertex_key i star,row]
    simp [Board.vertexBase,Board.vertexPrefix]
  have readHub : (a.arrs 708)[m+1]? = some apex.val := by
    rw [arrs 708 (by decide) (by decide),← hubAt]
    exact map _
  let d := a.setReg 713 apex.val
  have sizeA : a.regs 650 = m+1 := (regs 650 (by decide) (by decide)).trans size
  have hubBound : m+1 < B.vertices.length-1+1 := hubAt ▸ (F.vi.key (.inr face)).isLt
  have put : Exec w (.assign 713 (.read 708 (.reg 650))) a d 3 := .assign
    (eval_read (LookupEval.reg sizeA (show m+1 < 2^w by omega))
      readHub (apex.isLt.trans (by omega)))
  have orderD : d.regs 30 = M-1+1 := (regs 30 (by decide) (by decide)).trans order
  obtain ⟨t,kTime,active,kt,_,activeAt,actArr,actReg⟩ :=
    Board.ram_apex_active (w:=w) apex orderD (by simp [d]) (by omega)
  have rimAt : (Expr.reg 711).eval w u = some (rim k) := LookupEval.reg snap.length (by omega)
  have cap : a.regs 712 = k.val := (regs 712 (by decide) (by decide)).trans snap.code
  have yes : 2 < k.val := by unfold hub at star; exact of_decide_eq_true star
  have test := (eval_op (bop:=.lt) (eval_const (s:=a) (show 2 < 2^w by omega))
    (LookupEval.reg cap (k.isLt.trans (by omega)))).trans (binop_lt (show 1 < 2^w by omega))
  rw [ite_eq_left yes] at test
  have endsT : Endpoints t S := ⟨(actReg 37 (by decide)).trans ((regs 37 (by decide) (by decide)).trans ends.1),
    fun j => by rw [actArr _ (by cases j.2 <;> decide),State.setReg_arrs,
      arrs _ (by cases j.2 <;> decide) (by cases j.2 <;> decide)]; exact ends.2 j⟩
  refine ⟨t,1+(time+(3+(3+kTime))),.ite_true rimAt positiveRim.ne' (run.seq (.ite_true test (by decide) (put.seq active))),
    by omega,⟨(actReg 30 (by decide)).trans orderD,endsT,activeAt,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro j; rw [actArr 727 (by decide),State.setReg_arrs]; exact (data j).1
  · intro j; rw [actArr 728 (by decide),State.setReg_arrs]; exact (data j).2
  · intro j
    have limit := (v (H.tail (b.dart (j.val%rim k)))).isLt
    change (v (H.tail (b.dart (j.val%rim k)))).val+1 < 2^w
    omega
  · intro j n727 n728 n400
    exact (actArr j n400).trans (arrs j n727 n728)
  · intro j n94 n799 n713
    exact (actReg j n94).trans ((State.setReg_regs_ne _ _ n713).trans (regs j n94 n799))

end DFlat.Ram.Peel
