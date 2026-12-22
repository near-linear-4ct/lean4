import RamCellSave
import RamBoardRequests
import RamBoardScatter

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical

def requestSlots : List Arr := [685,686,687,688]

private def requestFields : List Reg := [696,697,698,695]

private def requestWrites : List Board.Write :=
  (requestSlots.zip requestFields).map fun (a,r) => ⟨a,.reg 689,.reg r⟩

def saveCellRequest : Cmd := Board.scatter requestWrites

structure RequestWords {n : ℕ} (s : State) (slot : ℕ) (r : RingRequest (Fin (n+1))) (count : ℕ) : Prop where
  kind : (s.arrs 685)[slot]? = some r.kind.val
  start : (s.arrs 686)[slot]? = some r.start.val
  drop : (s.arrs 687)[slot]? = some (requestDrop r.drop)
  menu : (s.arrs 688)[slot]? = some count

theorem ram_save_cell_request {n w slot count : ℕ} {s : State} (r : RingRequest (Fin (n+1)))
    (whereAt : s.regs 689 = slot) (kindAt : s.regs 696 = r.kind.val)
    (startAt : s.regs 697 = r.start.val) (dropAt : s.regs 698 = requestDrop r.drop)
    (countAt : s.regs 695 = count) (fit : n+slot+count+20 < 2^w)
    (room : ∀ a ∈ requestSlots, slot < (s.arrs a).length) :
    ∃ t time, Exec w saveCellRequest s t time ∧ time ≤ 13 ∧ RequestWords t slot r count ∧
      t.regs = s.regs ∧ (∀ a : Arr, a < 685 ∨ 688 < a → t.arrs a = s.arrs a) ∧
      (∀ a : Arr, (t.arrs a).length = (s.arrs a).length) ∧
      ∀ a j, j ≠ slot → (t.arrs a)[j]? = (s.arrs a)[j]? := by
  let es : List Board.Edit :=
    [⟨685,slot,r.kind.val⟩,⟨686,slot,r.start.val⟩,⟨687,slot,requestDrop r.drop⟩,⟨688,slot,count⟩]
  let Ready (p : Board.Write) (x : Board.Edit) :=
    p.array = x.array ∧ ¬ False ∧ x.index < (s.arrs x.array).length ∧
      ∀ t : State, t.regs = s.regs → (∀ a : Arr, False → t.arrs a = s.arrs a) →
        p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value
  have one (a : Arr) (field : Reg) (x : ℕ) (mem : a ∈ requestSlots) (value : s.regs field = x)
      (word : x < 2^w) : Ready ⟨a,.reg 689,.reg field⟩ ⟨a,slot,x⟩ := by
    refine ⟨rfl,id,room a mem,?_⟩
    intro t regs _
    exact ⟨LookupEval.reg ((congrFun regs 689).trans whereAt) (show slot < 2^w by omega),
      LookupEval.reg ((congrFun regs field).trans value) word⟩
  have dropFit : requestDrop r.drop < 2^w := by
    cases r.drop with
    | none => simp [requestDrop]
    | some y => simp [requestDrop]; have := y.isLt; omega
  have data : List.Forall₂ Ready requestWrites es :=
    .cons (one 685 696 r.kind.val (by simp [requestSlots]) kindAt (r.kind.isLt.trans (by omega)))
      (.cons (one 686 697 r.start.val (by simp [requestSlots]) startAt (r.start.isLt.trans (by omega)))
      (.cons (one 687 698 (requestDrop r.drop) (by simp [requestSlots]) dropAt dropFit)
      (.cons (one 688 695 count (by simp [requestSlots]) countAt (by omega)) .nil)))
  have run := Board.scatter_exec (fun _ => False) data
  let t := Board.applyEdits s es
  have table (a : Arr) (x : ℕ) (mem : (⟨a,slot,x⟩ : Board.Edit) ∈ es) (hi : slot < (s.arrs a).length) :
      (t.arrs a)[slot]? = some x := by
    apply Board.edits_written es s a slot x hi ⟨_,mem,rfl,rfl⟩
    intro e he ea _
    simp only [es,List.mem_cons,List.not_mem_nil,or_false] at mem he
    rcases mem with m|m|m|m <;> rcases he with rfl|rfl|rfl|rfl <;> simp_all
  refine ⟨t,Board.scatterCost requestWrites,run,by decide,⟨?_,?_,?_,?_⟩,Board.edits_regs es s,?_,Board.edits_length es s,?_⟩
  · exact table 685 _ (by simp [es]) (room 685 (by simp [requestSlots]))
  · exact table 686 _ (by simp [es]) (room 686 (by simp [requestSlots]))
  · exact table 687 _ (by simp [es]) (room 687 (by simp [requestSlots]))
  · exact table 688 _ (by simp [es]) (room 688 (by simp [requestSlots]))
  · intro a outside
    have ne (j : Arr) (lo : 685 ≤ j) (hi : j ≤ 688) : a ≠ j :=
      outside.elim (fun h => (h.trans_le lo).ne) (fun h => (hi.trans_lt h).ne.symm)
    apply Board.edits_frame es s a
    intro e he
    simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact ne 685 (by decide) (by decide)
    · exact ne 686 (by decide) (by decide)
    · exact ne 687 (by decide) (by decide)
    · exact ne 688 (by decide) (by decide)
  · intro a j ne
    apply Board.edits_cell es s a j
    intro e he
    simp only [es,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> exact .inr ne.symm

def initCellBank : Cmd :=
  .seq (.assign 691 (.reg 30)) (.seq (.assign 692 (.reg 600))
    (.seq (.assign 690 (.op .add (.reg 691) (.op .mul (.const 5) (.reg 692))))
      (.seq (.alloc 685 (.op .add (.reg 692) (.const 1))) (.seq (.alloc 686 (.op .add (.reg 692) (.const 1)))
        (.seq (.alloc 687 (.op .add (.reg 692) (.const 1))) (.seq (.alloc 688 (.op .add (.reg 692) (.const 1)))
          (.alloc 690 (.op .mul (.const 7) (.reg 690)))))))))

structure CellBankCapacity (s : State) (N rings : ℕ) : Prop where
  order : s.regs 691 = N
  ringCount : s.regs 692 = rings
  width : s.regs 690 = paletteStride N rings
  rows : ∀ a ∈ requestSlots, (s.arrs a).length = rings+1
  bank : (s.arrs 690).length = 7*paletteStride N rings

theorem ram_init_cell_bank {w N rings : ℕ} {s : State}
    (order : s.regs 30 = N) (count : s.regs 600 = rings)
    (fit : 7*paletteStride N rings+20 < 2^w) :
    ∃ t time, Exec w initCellBank s t time ∧ time ≤ 50*(N+rings+1) ∧ CellBankCapacity t N rings ∧
      (∀ a : Arr, a ∉ requestSlots → a ≠ 690 → t.arrs a = s.arrs a) ∧
      ∀ j : ℕ, j ≠ 690 → j ≠ 691 → j ≠ 692 → t.regs j = s.regs j := by
  let d := paletteStride N rings
  let a := s.setReg 691 N
  let b := a.setReg 692 rings
  let c := b.setReg 690 d
  let d₁ := c.setArr 685 (List.replicate (rings+1) 0)
  let d₂ := d₁.setArr 686 (List.replicate (rings+1) 0)
  let d₃ := d₂.setArr 687 (List.replicate (rings+1) 0)
  let d₄ := d₃.setArr 688 (List.replicate (rings+1) 0)
  let t := d₄.setArr 690 (List.replicate (7*d) 0)
  have hD : d = N+5*rings := rfl
  have big : 7*d+20 < 2^w := fit
  have first : Exec w (.assign 691 (.reg 30)) s a 2 := .assign (LookupEval.reg order (by omega))
  have second : Exec w (.assign 692 (.reg 600)) a b 2 := .assign (LookupEval.reg count (by omega))
  have extent : Exec w (.assign 690 (.op .add (.reg 691) (.op .mul (.const 5) (.reg 692)))) b c 6 := .assign
    (LookupEval.add (LookupEval.reg (show b.regs 691 = N by simp [b,a]) (by omega))
      (LookupEval.mul (eval_const (by omega)) (LookupEval.reg (show b.regs 692 = rings by simp [b]) (by omega)) (by omega))
      (by omega))
  have small (u : State) (known : u.regs 692 = rings) :
      (Expr.op .add (.reg 692) (.const 1)).eval w u = some (rings+1) :=
    LookupEval.add (LookupEval.reg known (by omega)) (eval_const (by omega)) (by omega)
  have k1 : c.regs 692 = rings := by simp [c,b]
  have k2 : d₁.regs 692 = rings := k1
  have k3 : d₂.regs 692 = rings := k1
  have k4 : d₃.regs 692 = rings := k1
  have large : (Expr.op .mul (.const 7) (.reg 690)).eval w d₄ = some (7*d) :=
    LookupEval.mul (eval_const (by omega)) (LookupEval.reg (show d₄.regs 690 = d by simp [d₄,d₃,d₂,d₁,c]) (by omega))
      (by omega)
  have run : Exec w initCellBank s t (2+(2+(6+((3+(rings+1))+((3+(rings+1))+((3+(rings+1))+((3+(rings+1))+(3+7*d)))))))) :=
    first.seq (second.seq (extent.seq ((Exec.alloc (small c k1)).seq ((Exec.alloc (small d₁ k2)).seq
      ((Exec.alloc (small d₂ k3)).seq ((Exec.alloc (small d₃ k4)).seq (Exec.alloc large)))))))
  refine ⟨t,_,run,by omega,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp [t,d₄,d₃,d₂,d₁,c,b,a]
  · exact k1
  · simp [t,d₄,d₃,d₂,d₁,c,d]
  · intro j h
    simp only [requestSlots,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [t,d₄,d₃,d₂,d₁]
  · simp [t,d]
  · intro j outside ne
    have disjoint (x : Arr) (inSlots : x ∈ requestSlots) : j ≠ x := fun eq => outside (eq.symm ▸ inSlots)
    simp [t,d₄,d₃,d₂,d₁,c,b,a,ne,disjoint 685 (by simp [requestSlots]),disjoint 686 (by simp [requestSlots]),
      disjoint 687 (by simp [requestSlots]),disjoint 688 (by simp [requestSlots])]
  · intro j n690 n691 n692
    simp [t,d₄,d₃,d₂,d₁,c,b,a,n690,n691,n692]

end DFlat.Ram.Peel
