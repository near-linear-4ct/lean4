import DispatchFront
import RamRingPrelude
import RamRingSchedule
import RamRingBoot

/-! Decode the selected rings and prepare the read-only parent tables
before the ring frame starts its local sweeps. -/

namespace DFlat.Ram.Recovery.DriverLoop
open Dispatch Local Physical Plane Structure
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def prepareRingsRaw (b : Arr) : Cmd := .seq (CycleUnpack.unpackCycles b) Peel.ringPrelude

def prepareRings (b : Arr) : Cmd := .seq Peel.clearRing (prepareRingsRaw b)

private theorem prepare_rings_raw (D : FrontEnd) {n e f w cap : Nat} {G : Rotation n e f} {s : State}
    {old : List Nat} (tri : G.Triangulated) (order : s.regs 30 = n+1)
    (width : wordSize D.width (n+1) ≤ w) (rings : ChosenRings tri s D.rings w)
    (stack : held cap old s) :
    ∃ ds t k, Exec w (prepareRingsRaw D.rings) s t k ∧ k ≤ 10500*(n+1) ∧
      Nonempty (Peel.Prepared G ds t) ∧
      n+1 ≤ factor*ds.length ∧ Rotation.Laminar.Apart G ds ∧
      (∀ l ∈ ds, G.Obstructing l ∧ G.Chordless l ∧
        ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12) ∧
      held cap old t ∧ t.regs Dispatch.phase = s.regs Dispatch.phase := by
  obtain ⟨r,frame,words,ds,wire,_,many,sep,good⟩ := rings
  have low := (wordSize_mono_left
    ((show 4 ≤ 22 by decide).trans D.minimumWidth) _).trans width
  have wide := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (n+1))
    (Nat.pow_le_pow_right (by decide) low)
  have hi := tri.order
  have edges := tri.size_exact
  have cube : 216 ≤ (n+1+2)^3 := Nat.pow_le_pow_left (by omega : 6 ≤ n+1+2) 3
  have bound := Nat.mul_le_mul_right (n+1+2) cube
  rw [show 4=3+1 from rfl,Nat.pow_succ] at wide
  obtain ⟨u,ku,runU,feeU,tab,memU,regsU⟩ :=
    CycleUnpack.ram_cycle_unpack r tri ds good sep frame.tables.ends order
      ((show 700 < 800 by decide).trans D.ringsHigh) wire
      (by omega : 20*(n+1)+2*e+100 < 2^w) words
  have endsU : Endpoints u G := by
    refine ⟨(regsU 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      frame.tables.ends.1,?_⟩
    intro d
    have small : (if d.2 then 37 else 36 : Arr) ≤ 37 := by split <;> decide
    have away (j : Arr) (h : 37 < j) : (if d.2 then 37 else 36 : Arr) ≠ j :=
      (small.trans_lt h).ne
    rw [memU _ (away 600 (by decide)) (away 601 (by decide)) (away 602 (by decide))]
    exact frame.tables.ends.2 d
  have arraysU : Arrays u G := by
    intro d
    rw [memU 220 (by decide) (by decide) (by decide),memU 221 (by decide) (by decide) (by decide)]
    exact frame.tables.table d
  have orderU : u.regs 30 = n+1 :=
    (regsU 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans order
  obtain ⟨t,kt,runT,feeT,prep,arraysT,regsT,phaseT⟩ :=
    Peel.ram_ring_prelude tri (fun l h => (good l h).1)
      (fun l h => (good l h).2.1) sep tab orderU endsU arraysU low
  have stackU : held cap old u := by
    unfold held Stack.Holds at *
    rwa [memU buf (by decide) (by decide) (by decide),
      regsU sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  refine ⟨ds,t,ku+kt,runU.seq runT,by omega,prep,many,sep,good,
    holds_keep stackU runT ⟨arraysT,regsT⟩,?_⟩
  exact (runT.regs_eq_of_not_mem_writtenRegs phaseT).trans
    (regsU Dispatch.phase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem prepare_rings (D : FrontEnd) {n e f w cap : Nat} {G : Rotation n e f} {s : State}
    {old : List Nat} (tri : G.Triangulated) (order : s.regs 30 = n+1)
    (width : wordSize D.width (n+1) ≤ w) (rings : ChosenRings tri s D.rings w)
    (stack : held cap old s) :
    ∃ ds t k, Exec w (prepareRings D.rings) s t k ∧ k ≤ 10600*(n+1) ∧
      Nonempty (Peel.Prepared G ds t) ∧
      n+1 ≤ factor*ds.length ∧ Rotation.Laminar.Apart G ds ∧
      (∀ l ∈ ds, G.Obstructing l ∧ G.Chordless l ∧
        ∀ x ∈ l.map G.tail, tri.graph.degree x ≤ 12) ∧
      (∀ a ∈ Peel.scratchTables, ArrayFit w a t ∧ (t.arrs a).length ≤ 10600*(n+1)) ∧
      held cap old t ∧ t.regs Dispatch.phase = s.regs Dispatch.phase := by
  obtain ⟨u,j,clear,fee,register,cleared,mem⟩ := Peel.ram_clear_arrays (w := w) (s := s) Peel.scratchTables
  have range : ∀ a ∈ Peel.scratchTables, 600 ≤ a ∧ a ≤ 690 := by decide
  have lower (a : Arr) (lo : a < 600) : u.arrs a = s.arrs a :=
    mem a (fun m => (Nat.not_le_of_lt lo) (range a m).1)
  have higher (a : Arr) (hi : 690 < a) : u.arrs a = s.arrs a :=
    mem a (fun m => (Nat.not_le_of_lt hi) (range a m).2)
  have stackU : held cap old u := by
    unfold held Stack.Holds at *
    rwa [higher buf (by decide),register]
  obtain ⟨r,frame,words,ds,wire,count,many,sep,good⟩ := rings
  have frameU := frame.keep (congrFun register 37)
    (fun i h => lower i (h.trans_lt (by decide : 224 < 600)))
  have wireU : Written u D.rings (ds.map (cycleEntry r)) := by
    unfold Written
    rw [register,higher D.rings ((show 690 < 800 by decide).trans D.ringsHigh)]
    exact wire
  have ringsU : ChosenRings tri u D.rings w :=
    ⟨r,frameU,by rwa [register],ds,wireU,by rwa [register],many,sep,good⟩
  obtain ⟨ds',t,k,raw,cost,prep,many',apart,valid,heldT,phase⟩ :=
    prepare_rings_raw D tri (by rwa [register]) width ringsU stackU
  have feeClear : j = 33 := fee
  have size := tri.order
  refine ⟨ds',t,j+k,clear.seq raw,by omega,prep,many',apart,valid,?_,heldT,
    phase.trans (congrFun register _)⟩
  · intro a member
    have zero := cleared a member
    have len := Physical.Exec.array_length raw a
    rw [zero,List.length_nil,Nat.zero_add] at len
    exact ⟨Physical.Exec.array_fit raw a (Peel.clear_fits zero),len.trans (by omega)⟩

def ringStatus : Reg := 794
def localPending : Expr := .op .eq (.reg ringStatus) (.const 0)
def localFinished : Expr := .op .eq (.reg ringStatus) (.const 2)

structure RingCommands where
  boot : Cmd
  step : Cmd
  resume : Cmd
  finish : Cmd

def RingCommands.drive (C : RingCommands) : Cmd :=
  .seq (.while localPending C.step) (.ite localFinished C.finish .skip)

def RingCommands.enter (C : RingCommands) (b : Arr) : Cmd :=
  .seq (prepareRings b) (.seq C.boot C.drive)

def RingCommands.returning (C : RingCommands) : Cmd := .seq C.resume C.drive

theorem RingCommands.run_drive (C : RingCommands) {w : Nat} {s : State}
    (I done : State → Prop) (remaining credit : State → Nat) (width : 2 < 2^w)
    (status : ∀ u, I u → u.regs ringStatus ≤ 2)
    (tick : ∀ u, I u → u.regs ringStatus = 0 →
      ∃ t k, Exec w C.step u t k ∧ I t ∧ remaining t < remaining u ∧ 3+k+credit t ≤ credit u)
    (close : ∀ u, I u → u.regs ringStatus = 2 →
      ∃ t k, Exec w C.finish u t k ∧ done t ∧ k ≤ credit u)
    (init : I s) :
    ∃ t time, Exec w C.drive s t time ∧
      ((I t ∧ t.regs ringStatus = 1 ∧ time+credit t ≤ credit s+7) ∨
        (done t ∧ time ≤ credit s+7)) := by
  have read (u : State) (h : I u) : (Expr.reg ringStatus).eval w u = some (u.regs ringStatus) :=
    by simp [show u.regs ringStatus < 2^w from (status u h).trans_lt width]
  have pending (u : State) (h : I u) :
      localPending.eval w u = some (if u.regs ringStatus = 0 then 1 else 0) :=
    (eval_op (read u h) (eval_const (by omega : 0 < 2^w))).trans (binop_eq (by omega))
  obtain ⟨u,k,loop,inv,stop,bill⟩ := while_until_pause (test := localPending) (step := C.step)
    I remaining credit (fun t h => ⟨_,pending t h⟩) (by
      intro t x active eval nonzero
      have eq := Option.some.inj (eval.symm.trans (pending t active))
      have zero : t.regs ringStatus = 0 := by
        by_contra no
        exact nonzero (eq.trans (ite_eq_right no))
      exact tick t active zero) init
  have finale : localFinished.eval w u = some (if u.regs ringStatus = 2 then 1 else 0) :=
    (eval_op (read u inv) (eval_const width)).trans (binop_eq (by omega))
  have top := status u inv
  by_cases finished : u.regs ringStatus = 2
  · obtain ⟨t,j,run,result,fee⟩ := close u inv finished
    have branch : Exec w (.ite localFinished C.finish .skip) u t (3+j) :=
      .ite_true (by simpa [finished] using finale) (by decide) run
    change k+credit u ≤ credit s+3 at bill
    exact ⟨t,k+(3+j),loop.seq branch,.inr ⟨result,by omega⟩⟩
  · have positive : u.regs ringStatus ≠ 0 := fun zero => by
      have xs := Option.some.inj (stop.symm.trans (pending u inv))
      simp [zero] at xs
    have branch : Exec w (.ite localFinished C.finish .skip) u u 4 :=
      .ite_false (by simpa [finished] using finale) (.skip _)
    change k+credit u ≤ credit s+3 at bill
    exact ⟨u,k+4,loop.seq branch,.inl ⟨inv,by omega,by omega⟩⟩

theorem RingCommands.entry_prefix (C : RingCommands) (D : FrontEnd)
    {w : Nat} {s u v a : State} {i j k : Nat} (entry : D.ringStart = C.enter D.rings)
    (phaseS : s.regs Dispatch.phase = 0) (wide : 2 < 2^w)
    (inspect : Exec w D.inspect s u i) (flag : u.regs 146 = 0)
    (prepare : Exec w (prepareRings D.rings) u v j) (boot : Exec w C.boot v a k) :
    Prefix D.handlers w C.drive s a (5+i+j+k) := by
  intro t time drive
  have start : Exec w D.ringStart u t (j+(k+time)) :=
    entry ▸ prepare.seq (boot.seq drive)
  simpa only [Nat.add_assoc] using enter_ring D phaseS wide inspect flag start

theorem RingCommands.resume_prefix (C : RingCommands) (D : FrontEnd)
    {w cap prep : Nat} {s u : State} {xs : List Nat} (returning : D.ringReturn = C.returning)
    (atP : s.regs Dispatch.phase = 1) (hold : held cap (xs ++ [1]) s) (fit : cap+10 < 2^w)
    (run : Exec w C.resume (s.setReg sp xs.length) u prep) :
    Prefix D.handlers w C.drive s u (13+prep) :=
  ring_resume_prefix returning atP hold fit run

theorem RingCommands.target (C : RingCommands) {slots width ringBudget : Nat}
    (space : 51 ≤ slots)
    (rules : ∀ D : FrontEnd, D.ringStart = C.enter D.rings → D.ringReturn = C.returning →
      D.slots = slots → width ≤ D.width → RingRules D ringBudget) : DFlat.Ram.HasNLogNFourColoringAlgorithm := by
  obtain ⟨D,start,resume,words,wide⟩ := choose_front slots width space C.enter C.returning
  exact target_of_schedules D (rules D start resume words wide)

end DFlat.Ram.Recovery.DriverLoop
