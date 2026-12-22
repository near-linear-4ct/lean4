import RamDiskNode

/-! Compile a bounded boundary schedule into a uniform command. All
unbounded loops are over the local quotient's vertices or edges. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical
open DFlat.Cycles.Five Outside DFlat.Ram.Probe

noncomputable def replayValue (r : Replay (Fin 5)) (i : Instance) : List (Fin (i.c.n+1) → Color) :=
  Replay.eval (exactOracle i.c.graph) (r.map i.c.ring)
    i.values.bank i.values.mask i.values.alt

def ReplayOutput (r : Replay (Fin 5)) (i : Instance) (t : State) : Prop :=
  ∃ a : Values i.c, Stored i.c t a ∧ t.regs 695 ≤ 7 ∧
    (List.range (t.regs 695)).reverse.map a.bank = replayValue r i ∧ LayoutRegs i.s t ∧
    ∀ j, j ∉ replayScratch → t.arrs j = i.s.arrs j

private theorem combine_frame {s t u : State}
    (one : ∀ j, j ∉ replayScratch → t.arrs j = s.arrs j)
    (two : ∀ j, j ∉ replayScratch → u.arrs j = t.arrs j) :
    ∀ j, j ∉ replayScratch → u.arrs j = s.arrs j :=
  fun j h => (two j h).trans (one j h)

theorem ram_replay (r : Replay (Fin 5)) (placed : r.wellPlaced) :
    RealizesLinear probeModel valid (fun i => i.c.n) (ReplayOutput r) := by
  induction r with
  | returned l =>
    obtain ⟨order,short⟩ := placed
    refine ⟨.assign 695 (.const l.length),2,?_⟩
    intro i h
    let t := i.s.setReg 695 l.length
    have fit := i.c.fit
    have run : Exec i.c.w (.assign 695 (.const l.length)) i.s t 2 :=
      exec_setc (by omega)
    have memory := h.mem.of_frame (t:=t) rfl rfl rfl rfl rfl rfl
    refine ⟨t,2,run,by omega,i.values,⟨memory,h.palettes,h.mask,h.alt,h.proper,h.altProper⟩,
      short,?_,?_,fun _ _ => rfl⟩
    · change (List.range l.length).reverse.map i.values.bank = l.map i.values.bank
      exact congrArg (fun x => x.map i.values.bank) order.symm
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> rfl
  | probe cur a b x next ih =>
    obtain ⟨src,oka,okb,good⟩ := placed
    obtain ⟨front,p,run⟩ := ram_probe_node cur src a b x oka okb
    obtain ⟨tail,q,rest⟩ := ih good
    refine ⟨.seq front tail,p+q,?_⟩
    intro i h
    obtain ⟨t,j,ex,fee,mid,layout,frame⟩ := run i h
    let nextInput : Instance := ⟨i.c,t,probeResult i cur a b x⟩
    obtain ⟨u,k,ex',fee',v,valid,short,out,layout',kept⟩ := rest nextInput mid
    refine ⟨u,j+k,ex.seq ex',?_,v,valid,short,out,layout.trans layout',combine_frame frame kept⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add fee fee'
  | save slot next ih =>
    obtain ⟨room,good⟩ := placed
    obtain ⟨front,p,run⟩ := ram_save_node slot room
    obtain ⟨tail,q,rest⟩ := ih good
    refine ⟨.seq front tail,p+q,?_⟩
    intro i h
    obtain ⟨t,j,ex,fee,mid,layout,frame⟩ := run i h
    let nextInput : Instance := ⟨i.c,t,saveResult i slot⟩
    obtain ⟨u,k,ex',fee',v,valid,short,out,layout',kept⟩ := rest nextInput mid
    refine ⟨u,j+k,ex.seq ex',?_,v,valid,short,out,layout.trans layout',combine_frame frame kept⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add fee fee'
  | test x yes no ihYes ihNo =>
    obtain ⟨left,p,ranYes⟩ := ihYes placed.1
    obtain ⟨right,q,ranNo⟩ := ihNo placed.2
    let test := Expr.read 414 (ringWord x)
    refine ⟨.ite test left right,test.cost+max p q,?_⟩
    intro i h
    have fit := i.c.fit
    have cond : test.eval i.c.w i.s = some (i.values.mask (i.c.ring x)).toNat :=
      eval_read (ring_eval h x) (h.mask _) ((Bool.toNat_le _).trans_lt (by omega))
    have overhead : test.cost ≤ test.cost*(i.c.n+1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    cases equal : i.values.mask (i.c.ring x) with
    | false =>
      have read : test.eval i.c.w i.s = some 0 := by simpa only [equal,Bool.toNat_false] using cond
      obtain ⟨t,k,run,fee,a,store,short,out,layout,keep⟩ := ranNo i h
      refine ⟨t,_,.ite_false read run,?_,a,store,short,?_,layout,keep⟩
      · rw [Nat.add_mul]
        exact Nat.add_le_add overhead (fee.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
      · unfold replayValue at *
        simpa only [Replay.map,Replay.eval,equal,Bool.false_eq_true,↓reduceIte] using out
    | true =>
      have read : test.eval i.c.w i.s = some 1 := by simpa only [equal,Bool.toNat_true] using cond
      obtain ⟨t,k,run,fee,a,store,short,out,layout,keep⟩ := ranYes i h
      refine ⟨t,_,.ite_true read (by decide) run,?_,a,store,short,?_,layout,keep⟩
      · rw [Nat.add_mul]
        exact Nat.add_le_add overhead (fee.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
      · unfold replayValue at *
        simpa only [Replay.map,Replay.eval,equal,↓reduceIte] using out

end DFlat.Ram.Disk
