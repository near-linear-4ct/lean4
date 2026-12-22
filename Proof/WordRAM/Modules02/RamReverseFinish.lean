import RamReverseCell
import RamWriteArray

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical DFlat.Outside
  Recurrence.Tree

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s base : State} {o : Ordered G ds s} {bank : Bank n ds}

theorem reverse_own_sum (o : Ordered G ds s) (apart : Apart G ds) :
    ∑ j ∈ Finset.range (ds.length+1), (o.cellPostorder.reverse[j]?.map fun c => c.own.length).getD 0 = n+1 := by
  let x := o.cellPostorder.reverse
  have len : x.length = ds.length+1 := by simp [x,o.cell_postorder_length]
  have total := o.decomposition.vertices.length_eq
  rw [List.length_flatMap,List.length_finRange] at total
  have sum := ((o.reverse_perm apart).map fun c => c.own.length).sum_eq
  change (∑ j ∈ Finset.range (ds.length+1), (x[j]?.map fun c => c.own.length).getD 0) = n+1
  rw [← len,← Fin.sum_univ_eq_sum_range,← List.sum_ofFn]
  have eq : (List.ofFn fun j : Fin x.length => (x[j.val]?.map fun c => c.own.length).getD 0) =
      x.map (fun c => c.own.length) := by
    conv_rhs => rw [← List.ofFn_get x]
    rw [List.map_ofFn]
    congr
    funext j
    rw [List.getElem?_eq_getElem j.isLt]
    rfl
  rw [eq]
  exact sum.trans total

theorem reverse_fee (o : Ordered G ds s) (apart : Apart G ds) (C : ℕ) :
    ∑ j ∈ Finset.range (ds.length+1), (9+reverseCost o C j) =
      (ds.length+1)*(C+279)+50*(n+1) := by
  have costs : ∀ j, 9+reverseCost o C j = C+279+
      50*(o.cellPostorder.reverse[j]?.map fun c => c.own.length).getD 0 := by
    intro j
    unfold reverseCost
    omega
  simp only [costs,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  rw [reverse_own_sum o apart]
  simp only [Nat.mul_add]
  rfl

def returnOutput : Arr := 941

def finishRing (choose : Cmd) : Cmd :=
  .seq (reverseSweep returnOutput (reverseCell returnOutput choose))
    (writeArray 691 1 (.read returnOutput (.reg 94)))

theorem ram_finish_ring_with (ctx : ReturnContext o w bank base) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (choose : Cmd) {C : ℕ} (chooser : ChoosesPalettes choose C)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (paint : Palette n),
      Exec w (finishRing choose) base t time ∧ Coloring G.H paint ∧
      t.arrs 1 = List.ofFn (fun x => (paint x).val) ∧ time ≤ (C+400)*(n+1+ds.length+1) := by
  have width : n+1+ds.length+20 < 2^w := by
    unfold paletteStride at fit
    omega
  have process := reverse_cell_step ctx tri free apart cuts returnOutput (by decide) choose chooser fit
  have init : ReturnFrame base returnOutput ((base.setArr returnOutput (List.replicate (n+1) 0)).setReg 792 0) :=
    ⟨fun a ne _ _ => by simp [ne],fun j h => State.setReg_regs_ne _ _ (show j ≠ 792 by omega)⟩
  obtain ⟨a,k,paint,run,good,words,keep,tm⟩ := ram_reverse_sweep o tri obs free apart cuts (planOf bank) returnOutput
    (reverseCell returnOutput choose) (reverseCost o C) (ReturnFrame base returnOutput) ctx.capacity.order
    (fun u h => (h.2 692 (by decide)).trans ctx.capacity.ringCount) init width process
  have count : a.regs 691 = n+1 := (keep.2 691 (by decide)).trans ctx.capacity.order
  have atWord (j : Fin (n+1)) : (a.arrs returnOutput)[j.val]? = some (paint j).val := by
    rw [words,List.getElem?_eq_getElem (by simpa using j.isLt),List.getElem_ofFn]
  obtain ⟨t,copyTime,copy,tmCopy,len,exactRead,_,_⟩ := ram_write_array (w:=w)
    (dst:=1) (value:=.read returnOutput (.reg 94)) (fun x => (paint x).val) (by decide : (691 : Reg) ≠ 94)
    count (by omega) (by omega) (by decide) (fun i b here arrs _ =>
      eval_read (LookupEval.reg here (i.isLt.trans (by omega)))
        (by rw [arrs returnOutput (by decide)]; exact atWord i) ((paint i).isLt.trans (by omega)))
  have ans : t.arrs 1 = List.ofFn (fun x => (paint x).val) := by
    apply List.ext_getElem
    · simpa using len
    · intro j hj hl
      have got := exactRead ⟨j,len ▸ hj⟩
      have value : (t.arrs 1)[j]? = some ((paint ⟨j,len ▸ hj⟩).val) := got
      rw [List.getElem?_eq_getElem hj] at value
      rw [List.getElem_ofFn]
      exact Option.some.inj value
  rw [reverse_fee o apart C] at tm
  refine ⟨t,k+copyTime,paint,run.seq copy,good,ans,?_⟩
  have big := Nat.mul_le_mul_left C (show ds.length+1 ≤ n+1+ds.length+1 by omega)
  rw [Nat.mul_add,Nat.mul_comm (ds.length+1) C] at tm
  rw [Nat.add_mul]
  omega

theorem ram_finish_ring :
    ∃ choose C, ChoosesPalettes choose C := ram_choose_palette

end DFlat.Ram.Peel
