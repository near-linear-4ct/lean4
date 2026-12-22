import Frames
import RamSchedule
import RamStackMeta

/-! The configuration handler of the single-loop solver. The ring
handler gets the same call/return protocol and the same shared stack. -/

namespace DFlat.Ram.Recovery.DriverLoop
open Dispatch Local Physical Plane Structure Recurrence GraphMinor.Compute GraphMinor.Compute.PlanarityRam
set_option maxRecDepth 2000

structure Query where
  input : Dispatch.Input
  cap : Nat
  caller : List Nat

def CallReady (width slots : Nat) (w : Nat) (q : Query) (s : State) : Prop :=
  q.input.rotation.Triangulated ∧ Dispatch.Ready q.input s ∧ s.regs Dispatch.phase = 0 ∧
    held q.cap q.caller s ∧ q.cap+100 < 2^w ∧ wordSize width (q.input.n+1) ≤ w ∧
    q.caller.length+slots*(2*factor*(q.input.n+1)) ≤ q.cap

def CallAnswer (q : Query) (s : State) : Prop :=
  Colored q.input s ∧ s.regs Dispatch.phase = 1 ∧ held q.cap q.caller s

def protocol (width slots : Nat) : Protocol Query :=
  ⟨fun q => q.input.n+1,CallReady width slots,fun _ => CallAnswer⟩

structure FrontEnd where
  inspect : Cmd
  replay : Cmd
  ringStart : Cmd
  ringReturn : Cmd
  rings : Arr
  ringsHigh : 800 < rings
  inspectTime : Nat
  replayTime : Nat
  width : Nat
  slots : Nat
  largeSlots : 51 ≤ slots
  minimumWidth : 22 ≤ width
  inspectFrame : Disjoint inspect buf sp ∧ Dispatch.phase ∉ inspect.writtenRegs
  replayFrame : Disjoint replay buf sp
  inspectSpec :
    ∀ {n e f w : Nat} {G : Rotation n e f} (tri : G.Triangulated) {s : State},
      wordSize width (n+1) ≤ w → s.regs 30 = n+1 → Endpoints s G → Arrays s G → Degrees s G →
      ∃ t k, Exec w inspect s t k ∧ k ≤ inspectTime*(n+1+1) ∧ Front tri t rings w
  replaySpec :
    ∀ {n e f w : Nat} {G : Rotation n e f} (tri : G.Triangulated)
      {xs : List (PlacementData n)} {s : State},
      wordSize width (n+1) ≤ w → Good tri xs → SavedParent G xs s →
      Solution (Restore.residual G xs) s →
      ∃ t k, Exec w replay s t k ∧ k ≤ Recurrence.frame replayTime (n+1) ∧ Solution G.H t

def markReturned : Cmd := .assign Dispatch.phase (.const 1)
def directTest : Expr := .op .lt (.const 3) (.reg 30)
def markSmall : Cmd := .ite directTest .skip markReturned

def leaveConfig : Cmd :=
  .seq (descendProgram buf sp) (.seq (pushTag false) markSmall)

def enterWith (D : FrontEnd) : Cmd :=
  .seq D.inspect (.ite (.reg 146) leaveConfig D.ringStart)

def finishConfig (D : FrontEnd) : Cmd :=
  .seq (Stack.popParent buf sp) (.seq D.replay markReturned)

def FrontEnd.handlers (D : FrontEnd) : Handlers :=
  ⟨enterWith D,finishConfig D,D.ringReturn⟩

def FrontEnd.I (D : FrontEnd) := protocol D.width D.slots

def FrontEnd.localBudget (D : FrontEnd) (ringBudget : Nat) : Nat :=
  2*D.inspectTime+D.replayTime+26000+ringBudget

private theorem positiveFactor : 0 < factor := by rw [factor,Structure.familyBound_value]; decide

private theorem size_space {slots n cap : Nat} {xs : List Nat}
    (large : 51 ≤ slots) (room : xs.length+slots*(2*factor*n) ≤ cap) :
    xs.length+50*factor*n ≤ cap := by
  have scale : 50*factor ≤ slots*(2*factor) := by
    have coeff : 50 ≤ slots*2 :=
      (show 50 ≤ 51 by decide).trans (large.trans (Nat.le_mul_of_pos_right slots (by decide : 0 < 2)))
    exact (Nat.mul_le_mul_right factor coeff).trans_eq (Nat.mul_assoc slots 2 factor)
  calc
    _ ≤ xs.length+(slots*(2*factor))*n := Nat.add_le_add_left (Nat.mul_le_mul_right n scale) _
    _ = xs.length+slots*(2*factor*n) := by rw [Nat.mul_assoc slots (2*factor) n]
    _ ≤ cap := room

private theorem child_cast {n m e f : Nat} {G : Rotation n e f} {xs : List (PlacementData n)}
    {H : Fin (m+1) → Fin (m+1) → Prop} {s : State}
    (size : (Restore.remaining xs).length = m+1)
    (sub : ∀ i j, Restore.residual G xs (Fin.cast size.symm i) (Fin.cast size.symm j) → H i j)
    (ans : Solution H s) : Solution (Restore.residual G xs) s := by
  obtain ⟨c,out,good⟩ := ans
  refine ⟨fun i => c (Fin.cast size i),?_,?_⟩
  · rw [out]
    apply List.ext_getElem (by simp [size])
    intro i hi hj
    rw [List.getElem_ofFn,List.getElem_ofFn];rfl
  · intro x y ex
    exact good _ _ (sub _ _ (by simpa using ex))

private theorem child_result {n e f : Nat} {G : Rotation n e f} {xs : List (PlacementData n)}
    {s : State} (h : ChildState G xs s) :
    ((Restore.remaining xs).length ≤ 3 ∧ Solution (Restore.residual G xs) s) ∨
    (∃ p : Dispatch.Input, p.rotation.Triangulated ∧ Dispatch.Ready p s ∧
      (Restore.remaining xs).length = p.n+1 ∧
      ∀ t, Colored p t → Solution (Restore.residual G xs) t) := by
  obtain ⟨m,size,num,_,_,_,_,_,H,_,_,adj,(⟨small,color⟩|⟨a,b,A,tri,_,aug,ends,arr,deg⟩)⟩ := h
  · exact .inl ⟨size.trans_le small,child_cast size (fun _ _ e => (adj _ _).mpr e) color⟩
  · exact .inr ⟨⟨m,a,b,A⟩,tri,⟨num,ends,arr,deg⟩,size,
      fun _ => child_cast size (fun i j e => aug.preserves.2.2 i j ((adj i j).mpr e))⟩

private theorem child_order {n e f : Nat} {G : Rotation n e f} {xs : List (PlacementData n)}
    {s : State} (h : ChildState G xs s) : s.regs 30 = (Restore.remaining xs).length := by
  obtain ⟨_,size,order,_⟩ := h
  exact order.trans size.symm

private theorem child_keep {n e f : Nat} {G : Rotation n e f} {xs : List (PlacementData n)}
    {s t : State} (h : ChildState G xs s) (same : t.regs 30 = s.regs 30)
    (count : t.regs 37 = s.regs 37) (tab : ∀ a : Arr, a ≤ 229 → t.arrs a = s.arrs a) :
    ChildState G xs t := by
  obtain ⟨m,size,order,mask,inv,forward,k,l,H,simple,sphere,adj,state⟩ := h
  refine ⟨m,size,same.trans order,?_,?_,?_,k,l,H,simple,sphere,adj,?_⟩
  · intro i; rw [tab 227 (by decide)]; exact mask i
  · intro i; rw [tab 229 (by decide)]; exact inv i
  · intro i; rw [tab 228 (by decide)]; exact forward i
  · rcases state with ⟨short,c,output,ok⟩|⟨M,g,A,tri,exactM,aug,ends,arr,deg⟩
    · exact .inl ⟨short,c,(tab outArr (by decide)).trans output,ok⟩
    · refine .inr ⟨M,g,A,tri,exactM,aug,⟨count.trans ends.1,?_⟩,?_,?_⟩
      · intro d
        rw [tab _ (by split <;> decide)]
        exact ends.2 d
      · intro d
        rw [tab 220 (by decide),tab 221 (by decide)]
        exact arr d
      · intro x
        rw [tab 223 (by decide)]
        exact deg x

private theorem phase_test {w N : Nat} {s : State} (order : s.regs 30 = N) (fit : N+4 < 2^w) :
    directTest.eval w s = some (if 3 < N then 1 else 0) :=
  (eval_op (eval_const (by omega : 3 < 2^w))
    (show (Expr.reg 30).eval w s = some N by simp [order,show N < 2^w by omega])).trans
      (binop_lt (by omega))

private theorem config_return (D : FrontEnd) {n e f w cap : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)} {old : List Nat} {s : State}
    (tri : G.Triangulated) (good : Good tri xs) (wide : wordSize D.width (n+1) ≤ w)
    (fit : cap+100 < 2^w) (atP : s.regs Dispatch.phase = 1)
    (saved : held cap ((old ++ context G xs) ++ [0]) s)
    (answer : Solution (Restore.residual G xs) s) :
    ∃ t fee, Walk w D.handlers s t fee ∧ fee ≤ 2210*(n+1)+frame D.replayTime (n+1) ∧
      Solution G.H t ∧ t.regs Dispatch.phase = 1 ∧ held cap old t := by
  let u := s.setReg sp (old ++ context G xs).length
  have stop : held cap (old ++ context G xs) u :=
    pulled_holds (w := w) false saved (by omega)
  obtain ⟨v,k,pop,time,oldStack,parent,child⟩ := pop_frame tri good
    (by decide : 800 < buf) (by decide : 800 < sp)
    ((wordSize_mono_left D.minimumWidth _).trans wide) fit stop answer
  obtain ⟨z,l,replay,cost,out⟩ := D.replaySpec tri wide good parent child
  let t := z.setReg Dispatch.phase 1
  have stackZ := holds_keep oldStack replay D.replayFrame
  have phaseT : Exec w markReturned z t 2 := exec_setc (by omega)
  have go : Exec w (if false then D.handlers.ring else D.handlers.config) u t (k+(l+2)) :=
    pop.seq (replay.seq phaseT)
  have walk := return_step false atP saved (by omega : cap+10 < 2^w) go
  have size := tri.order
  refine ⟨t,_,walk,by omega,out,rfl,?_⟩
  simpa [held,Stack.Holds,t,show sp ≠ Dispatch.phase by decide] using stackZ

private theorem descend_frame (D : FrontEnd) {n e f w cap : Nat} {G : Rotation n e f}
    {xs : List (PlacementData n)} {old : List Nat} {s y : State} {iseq : Nat}
    (tri : G.Triangulated) (good : Good tri xs) (wide : wordSize D.width (n+1) ≤ w)
    (fit : cap+100 < 2^w) (room : old.length+D.slots*(2*factor*(n+1)) ≤ cap)
    (phaseS : s.regs Dispatch.phase = 0) (run : Exec w D.inspect s y iseq)
    (stackY : held cap old y) (flag : y.regs 146 = 1)
    (parent : SavedParent G xs y) (tab : Arrays y G) :
    ∃ a fee, Walk w D.handlers s a fee ∧ fee ≤ iseq+22850*(n+1) ∧
      ChildState G xs a ∧ held cap ((old ++ context G xs) ++ [0]) a ∧
      (((Restore.remaining xs).length ≤ 3 ∧ a.regs Dispatch.phase = 1) ∨
        (4 ≤ (Restore.remaining xs).length ∧ a.regs Dispatch.phase = 0)) ∧
      ((old ++ context G xs) ++ [0]).length +
        D.slots*(2*factor*(Restore.remaining xs).length) ≤ cap := by
  have ws := (wordSize_mono_left D.minimumWidth _).trans wide
  have fitN := Reserve.fit ((wordSize_mono_left (by decide : 2 ≤ 22) _).trans ws)
  obtain ⟨v,kv,rv,tv,child,stackV,_⟩ := push_frame tri good parent tab
    (by decide : 800 < buf) (by decide : 800 < sp) (by constructor <;> decide) ws fit stackY
    (size_space D.largeSlots room)
  have boundLen : ((old ++ context G xs) ++ [0]).length ≤ old.length+D.slots*(n+1) := by
    have one := cost_context tri good
    have le := Nat.mul_le_mul_right (n+1) D.largeSlots
    have enough := tri.order
    simp only [List.length_append,List.length_singleton]
    clear ws fitN stackV tv child rv run tab parent flag stackY phaseS room wide fit
    omega
  have reserve := reserve_child good.branch positiveFactor List.mem_cons_self _ room
  have childRoom : ((old ++ context G xs) ++ [0]).length +
        D.slots*(2*factor*(Restore.remaining xs).length) ≤ cap :=
    (Nat.add_le_add_right boundLen _).trans reserve
  have beforeTag : (old ++ context G xs).length < cap := by
    have le := (Nat.le_add_right _ _).trans childRoom
    have next : (old ++ context G xs).length+1 ≤ cap := by
      simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using le
    exact next
  obtain ⟨u,tag,stackU,memU,regsU⟩ := push_tag (w := w) false stackV beforeTag (by omega)
  let m := (Restore.remaining xs).length
  have mLe : m ≤ n+1 := by
    have lower := (good.branch.child positiveFactor (Nat.succ_pos n) List.mem_cons_self).2
    exact lower.le
  have ordU := (tag.regs_eq_of_not_mem_writtenRegs (r := 30) (by decide)).trans (child_order child)
  have childU := child_keep child (regsU 30 (by decide)) (regsU 37 (by decide))
    (fun a lt => memU a (lt.trans_lt (by decide : 229 < buf)).ne)
  have guardU := phase_test (w := w) ordU (by omega)
  have atFlag : (Expr.reg 146).eval w y = some 1 := by simp [flag,show 1 < 2^w by omega]
  have phaseU : u.regs Dispatch.phase = 0 :=
    ((rv.seq tag).regs_eq_of_not_mem_writtenRegs (r := Dispatch.phase) (by decide)).trans
      ((run.regs_eq_of_not_mem_writtenRegs D.inspectFrame.2).trans phaseS)
  have transport {a : State} {k : Nat} (exec : Exec w markSmall u a k) :
      Walk w D.handlers s a (4+(iseq+(1+(kv+(7+k))))) := by
    have leave : Exec w leaveConfig y a (kv+(7+k)) := rv.seq (tag.seq exec)
    have entire : Exec w D.handlers.enter s a (iseq+(1+(kv+(7+k)))) :=
      run.seq (Exec.ite_true atFlag (by decide) leave)
    exact enter_step phaseS (by omega) entire
  have size := tri.order
  by_cases small : m ≤ 3
  · let a := u.setReg Dispatch.phase 1
    have short : ¬ 3 < (Restore.remaining xs).length := Nat.not_lt_of_ge small
    have test : directTest.eval w u = some 0 := by simpa [short] using guardU
    have mark : Exec w markSmall u a 5 := .ite_false test (exec_setc (by omega))
    have exactChild : ChildState G xs a := child_keep childU
      (State.setReg_regs_ne _ _ (by decide : 30 ≠ Dispatch.phase))
      (State.setReg_regs_ne _ _ (by decide : 37 ≠ Dispatch.phase)) (fun _ _ => rfl)
    exact ⟨a,_,transport mark,by omega,exactChild,
      by simpa [held,Stack.Holds,a,show sp ≠ Dispatch.phase by decide] using stackU,
      .inl ⟨small,rfl⟩,childRoom⟩
  · have big : 3 < (Restore.remaining xs).length := Nat.lt_of_not_ge small
    have test : directTest.eval w u = some 1 := by simpa [big] using guardU
    have mark : Exec w markSmall u u 4 := .ite_true test (by decide) (.skip _)
    exact ⟨u,_,transport mark,by omega,childU,stackU,.inr ⟨by omega,phaseU⟩,childRoom⟩

private theorem pay_frame (D : FrontEnd) {N amount enter back rings : Nat} (big : 4 ≤ N)
    (h : amount ≤ D.inspectTime*(N+1)) (e : enter ≤ amount+22850*N)
    (up : back ≤ 2210*N + frame D.replayTime N) :
    enter+back ≤ frame (D.localBudget rings) N := by
  have twice := Nat.mul_le_mul_left D.inspectTime (show N+1 ≤ 2*N by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm D.inspectTime 2] at twice
  have one : 1 ≤ N.log2+1 := by omega
  have base := Nat.le_mul_of_pos_right (2*D.inspectTime*N+26000*N) (by omega : 0 < N.log2+1)
  have limit := Nat.le_mul_of_pos_right (rings*N) (by omega : 0 < N.log2+1)
  unfold FrontEnd.localBudget frame at *
  simp only [Nat.add_mul] at *
  omega

theorem config_rule (D : FrontEnd) {w : Nat} {q : Query} {s y : State} {scan ringBudget : Nat}
    (ready : D.I.ready w q s) (inspect : Exec w D.inspect s y scan)
    (fee : scan ≤ D.inspectTime*(q.input.n+1+1)) (flag : y.regs 146 = 1)
    (xs : List (PlacementData q.input.n)) (good : Good (G := q.input.rotation) ready.1 xs)
    (parent : SavedParent q.input.rotation xs y) (arr : Arrays y q.input.rotation) :
    Work D.I D.handlers w factor (D.I.size q) (D.I.answer w q) s []
      (frame (D.localBudget ringBudget) (D.I.size q)) := by
  rcases q with ⟨⟨n,e,f,G⟩,cap,old⟩
  obtain ⟨tri,_,phaseS,stackS,fit,wide,room⟩ := ready
  have stackY := holds_keep stackS inspect D.inspectFrame.1
  obtain ⟨a,k,enter,down,child,hold,phaseA,roomA⟩ :=
    descend_frame D tri good wide fit room phaseS inspect stackY flag parent arr
  have parentSize : D.I.size ⟨⟨n,e,f,G⟩,cap,old⟩ = n+1 := rfl
  have enough : k ≤ frame (D.localBudget ringBudget) (n+1) := by
    simpa using pay_frame D tri.order fee down (rings := ringBudget)
      (back := 0) (by omega : 0 ≤ 2210*(n+1)+frame D.replayTime (n+1))
  rcases child_result child with ⟨small,answer⟩|⟨p,triP,readyP,size,translate⟩
  · have marked : a.regs Dispatch.phase = 1 := by
      rcases phaseA with h|h
      · exact h.2
      · omega
    obtain ⟨t,z,back,cost,out,phaseT,stackT⟩ := config_return D tri good wide fit marked hold answer
    exact .finish (enter.append back) ⟨out,phaseT,stackT⟩
      (pay_frame D tri.order fee down cost) (Branch.terminal (n+1))
  · have marked : a.regs Dispatch.phase = 0 := by
      have pSize := triP.order
      rcases phaseA with h|h
      · omega
      · exact h.2
    have shorter := (good.branch.child positiveFactor (Nat.succ_pos n) List.mem_cons_self).2
    rw [size] at shorter roomA
    let next : Query := ⟨p,cap,(old ++ context G xs) ++ [0]⟩
    have start : D.I.ready w next a :=
      ⟨triP,readyP,marked,hold,fit,(wordSize_mono_right D.width shorter.le).trans wide,roomA⟩
    refine .child enter enough (next := next) shorter start ?_
    intro z ans
    obtain ⟨color,phaseZ,stackZ⟩ := ans
    obtain ⟨t,feeBack,back,time,out,phaseT,stackT⟩ :=
      config_return D tri good wide fit phaseZ stackZ (translate z color)
    refine .finish back ⟨out,phaseT,stackT⟩ ?_ ?_
    · have limit := pay_frame D tri.order fee down time (rings := ringBudget)
      change feeBack ≤ frame (D.localBudget ringBudget) (n+1) - k
      exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using limit)
    · change Branch factor (n+1) [p.n+1]
      simpa only [size] using good.branch

theorem enter_ring (D : FrontEnd) {w : Nat} {s u t : State} {i j : Nat}
    (phaseS : s.regs Dispatch.phase = 0) (wide : 2 < 2^w)
    (front : Exec w D.inspect s u i) (flag : u.regs 146 = 0)
    (start : Exec w D.ringStart u t j) :
    Walk w D.handlers s t (5+i+j) := by
  have turn : Exec w D.handlers.enter s t (i+(1+j)) :=
    front.seq (.ite_false (by simp [flag]) start)
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using enter_step phaseS wide turn

/-- The ring branch gives a schedule of its own local commands and
recursive requests. Each request uses `D.I` and `D.handlers`. -/
def RingRules (D : FrontEnd) (ringBudget : Nat) : Prop :=
  ∀ {w : Nat} {q : Query} {s u : State} {i : Nat} (ready : D.I.ready w q s),
    Exec w D.inspect s u i → i ≤ D.inspectTime*(q.input.n+1+1) →
    u.regs 30 = q.input.n+1 → u.regs 146 = 0 → ChosenRings ready.1 u D.rings w →
    Work D.I D.handlers w factor (D.I.size q) (D.I.answer w q) s []
      (frame (D.localBudget ringBudget) (D.I.size q))

theorem frame_rules (D : FrontEnd) {ringBudget : Nat} (rings : RingRules D ringBudget) :
    FrameRules D.I D.handlers (D.localBudget ringBudget) factor := by
  intro w q s ready
  obtain ⟨order,ends,arrays,degrees⟩ := ready.2.1
  obtain ⟨u,i,run,fee,size,choice⟩ := D.inspectSpec ready.1 ready.2.2.2.2.2.1 order ends arrays degrees
  rcases choice with ⟨flag,picked⟩|⟨flag,xs,good,parent,table⟩
  · exact rings ready run fee size flag picked
  · exact config_rule D ready run fee flag xs good parent table

def FrontEnd.capacityCoeff (D : FrontEnd) : Nat := D.slots*(2*factor)
def FrontEnd.rootWidth (D : FrontEnd) : Nat := D.width+(D.capacityCoeff+101)

def FrontEnd.initialize (D : FrontEnd) : Cmd :=
  .seq (.alloc buf (.op .mul (.const D.capacityCoeff) (.reg 30)))
    (.seq (.assign sp (.const 0)) (.assign Dispatch.phase (.const 0)))

private theorem capacity_fit {w N coeff : Nat} (width : wordSize (coeff+101) N ≤ w) :
    coeff*N+100 < 2^w ∧ coeff < 2^w ∧ N < 2^w := by
  have big := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (show 1 ≤ coeff+101 by omega) N)
    (Nat.pow_le_pow_right (by decide) width)
  have grow : coeff+100 ≤ (N+2)^(coeff+100) :=
    (show coeff+100 < 2^(coeff+100) from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (by omega) _)
  have bound := Nat.mul_le_mul_right (N+2) grow
  rw [show coeff+101 = (coeff+100)+1 by omega,Nat.pow_succ] at big
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at bound
  have size : N < 2^w := Nat.lt_of_lt_of_le
    (lt_two_pow_wordSize_of_le (c := coeff+101) (by omega) (show N ≤ N+1 by omega))
    (Nat.pow_le_pow_right (by decide) width)
  exact ⟨by omega,by omega,size⟩

theorem launch (D : FrontEnd) :
    Launch D.I D.initialize (D.capacityCoeff+17) D.rootWidth := by
  intro p tri w s width ready
  obtain ⟨order,ends,arrays,degrees⟩ := ready
  let N := p.n+1
  let cap := D.capacityCoeff*N
  have wide := (wordSize_mono_left (Nat.le_add_left (D.capacityCoeff+101) D.width) N).trans width
  have localWidth := (wordSize_mono_left (Nat.le_add_right D.width (D.capacityCoeff+101)) N).trans width
  obtain ⟨fit,coeff,Nfit⟩ := capacity_fit wide
  let u := s.setArr buf (List.replicate cap 0)
  let v := u.setReg sp 0
  let a := v.setReg Dispatch.phase 0
  have capFit : cap < 2^w := by unfold cap; omega
  have length : (Expr.op .mul (.const D.capacityCoeff) (.reg 30)).eval w s = some cap :=
    (eval_op (eval_const coeff) (show (Expr.reg 30).eval w s = some N by simp [order,N,Nfit])).trans
      (binop_mul capFit)
  have alloc : Exec w (.alloc buf (.op .mul (.const D.capacityCoeff) (.reg 30))) s u (3+cap) := .alloc length
  have initSp : Exec w (.assign sp (.const 0)) u v 2 := exec_setc (by omega)
  have initPhase : Exec w (.assign Dispatch.phase (.const 0)) v a 2 := exec_setc (by omega)
  have run : Exec w D.initialize s a (3+cap+(2+2)) := alloc.seq (initSp.seq initPhase)
  let q : Query := ⟨p,cap,[]⟩
  have same (j : Arr) (ne : j ≠ buf) : a.arrs j = s.arrs j :=
    State.setArr_arrs_ne s (List.replicate cap 0) ne
  have start : Dispatch.Ready p a := by
    refine ⟨order,⟨ends.1,?_⟩,?_,?_⟩
    · intro x
      have apart : (if x.2 then 37 else 36 : Arr) ≠ buf := by split <;> decide
      simpa [a,v,u,apart] using ends.2 x
    · intro x
      rw [same 220 (by decide),same 221 (by decide)]
      exact arrays x
    · intro x
      rw [same 223 (by decide)]
      exact degrees x
  have h : held cap [] a := by simp [held,Stack.Holds,a,v,u,show sp ≠ Dispatch.phase by decide]
  have fits : 3+cap+(2+2)+10 ≤ frame (D.capacityCoeff+17) N := by
    have large : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    have x := Nat.mul_le_mul_left 17 large
    have y := Nat.le_mul_of_pos_right ((D.capacityCoeff+17)*N) (by omega : 0 < N.log2+1)
    unfold cap frame at *
    rw [Nat.add_mul] at y ⊢
    omega
  refine ⟨q,a,_,cap,rfl,run,fits,by omega,⟨tri,start,rfl,h,fit,localWidth,?_⟩,?_⟩
  · change [].length+D.slots*(2*factor*N) ≤ cap
    simpa only [List.length_nil,Nat.zero_add,cap,FrontEnd.capacityCoeff,Nat.mul_assoc] using (Nat.le_refl cap)
  · intro t ht
    exact ⟨ht.2.1,ht.2.2,ht.1⟩

theorem target_of_schedules (D : FrontEnd) {ringBudget : Nat} (rings : RingRules D ringBudget) :
    DFlat.Ram.HasNLogNFourColoringAlgorithm :=
  Dispatch.target positiveFactor (by unfold FrontEnd.rootWidth; omega) (frame_rules D rings) (launch D)

end DFlat.Ram.Recovery.DriverLoop
