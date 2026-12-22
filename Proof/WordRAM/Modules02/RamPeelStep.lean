import RamPeelQueue
import GraphMinor.Compute.Graph

/-! Peel one pending leaf. Its incident edge sum identifies the edge,
and the other endpoint gives its parent. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def findParent : Cmd :=
  .seq (.assign 613 (.read 604 (.reg 612)))
    (.ite (.op .eq (.reg 613) (.reg 611)) (.assign 613 (.read 605 (.reg 612))) .skip)

private def identify : Cmd :=
  .seq (.assign 611 (.read 612 (.reg 618)))
    (.seq (.assign 612 (.op .sub (.read 611 (.reg 611)) (.const 1))) findParent)

private def eraseEdge : Cmd :=
  .seq (.write 610 (.reg 611) (.const 0)) (.seq (.write 611 (.reg 611) (.const 0))
    (.seq (.write 610 (.reg 613) (.op .sub (.read 610 (.reg 613)) (.const 1)))
      (.write 611 (.reg 613) (.op .sub (.read 611 (.reg 613)) (.op .add (.reg 612) (.const 1))))))

private def emitEdge : Cmd :=
  .seq (.write 613 (.reg 618) (.reg 612))
    (.seq (.write 614 (.reg 618) (.reg 611)) (.write 615 (.reg 618) (.reg 613)))

def peelStep : Cmd := .seq identify (.seq eraseEdge (.seq emitEdge advanceQueue))

variable {w N m : Nat} {s : State}

private theorem regRead {r x : Nat} (eq : s.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w s = some x := by simp [eq,fit]

private theorem subRead {a b : Expr} {x y : Nat} (ha : a.eval w s = some x) (hb : b.eval w s = some y) :
    (Expr.op .sub a b).eval w s = some (x-y) :=
  (eval_op ha hb).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt (Expr.eval_lt ha)))

private def identified (s : State) (T : Tree N m) (i : Fin m) : State :=
  ((s.setReg 611 (T.child i).val).setReg 612 i.val).setReg 613 (T.parent i).val

private theorem identify_exec (T : Tree N m) (i : Fin m) {left right : Fin N} {head : Nat}
    (width : N+(m+1)^2+100 < 2^w) (headFit : head ≤ N) (headReg : s.regs 618 = head)
    (leaf : (s.arrs 612)[head]? = some (T.child i).val)
    (code : (s.arrs 611)[(T.child i).val]? = some (i.val+1))
    (leftAt : (s.arrs 604)[i.val]? = some left.val) (rightAt : (s.arrs 605)[i.val]? = some right.val)
    (orientation : (left = T.parent i ∧ right = T.child i) ∨ (left = T.child i ∧ right = T.parent i)) :
    ∃ k, Exec w identify s (identified s T i) k ∧ k ≤ 17 := by
  let a := s.setReg 611 (T.child i).val
  let b := a.setReg 612 i.val
  let c := b.setReg 613 left.val
  have mag : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have nFit : N < 2^w := by omega
  have one : 1 < 2^w := by omega
  have ix := i.isLt
  have codeFit : i.val+1 < 2^w := by omega
  have edgeFit : i.val < 2^w := by omega
  have headW := regRead (w := w) headReg (show head < 2^w by omega)
  have fetchLeaf : Exec w (.assign 611 (.read 612 (.reg 618))) s a 3 :=
    .assign (eval_read headW leaf ((T.child i).isLt.trans nFit))
  have leafRead : (Expr.reg 611).eval w a = some (T.child i).val := regRead rfl ((T.child i).isLt.trans nFit)
  have serial := eval_read leafRead (show (a.arrs 611)[(T.child i).val]? = _ from code) codeFit
  have edgeRead : (Expr.op .sub (.read 611 (.reg 611)) (.const 1)).eval w a = some i.val := by
    simpa only [Nat.add_sub_cancel] using subRead serial (eval_const one)
  have fetchEdge : Exec w (.assign 612 (.op .sub (.read 611 (.reg 611)) (.const 1))) a b 5 := .assign edgeRead
  have edgeB : (Expr.reg 612).eval w b = some i.val := regRead rfl edgeFit
  have fetchLeft : Exec w (.assign 613 (.read 604 (.reg 612))) b c 3 :=
    .assign (eval_read edgeB (show (b.arrs 604)[i.val]? = _ from leftAt) (left.isLt.trans nFit))
  have leftRead : (Expr.reg 613).eval w c = some left.val := regRead rfl (left.isLt.trans nFit)
  have leafReadC : (Expr.reg 611).eval w c = some (T.child i).val := leafRead
  have test := (eval_op leftRead leafReadC).trans (binop_eq one)
  rcases orientation with ⟨hp,hc⟩ | ⟨hc,hp⟩
  · have ne : left.val ≠ (T.child i).val := fun eq => T.parent_ne_child i (hp.symm.trans (Fin.ext eq))
    rw [ite_eq_right ne] at test
    have found : Exec w findParent b c 7 := fetchLeft.seq (.ite_false test (.skip c))
    have final : c = identified s T i := by simp [c,b,a,identified,hp]
    rw [final] at found
    exact ⟨15,fetchLeaf.seq (fetchEdge.seq found),by decide⟩
  · rw [ite_eq_left (congrArg Fin.val hc)] at test
    have edgeC : (Expr.reg 612).eval w c = some i.val := edgeB
    have fetchRight : Exec w (.assign 613 (.read 605 (.reg 612))) c (c.setReg 613 right.val) 3 :=
      .assign (eval_read edgeC (show (c.arrs 605)[i.val]? = _ from rightAt) (right.isLt.trans nFit))
    have found : Exec w findParent b (c.setReg 613 right.val) 9 :=
      fetchLeft.seq (.ite_true test (by decide) fetchRight)
    have final : c.setReg 613 right.val = identified s T i := by
      simp [c,b,a,identified,hp,State.setReg_setReg_same]
    rw [final] at found
    exact ⟨17,fetchLeaf.seq (fetchEdge.seq found),by decide⟩

private def erased (s : State) (T : Tree N m) (p : Status N m) (i : Fin m) : State :=
  (((s.writeArr 610 (T.child i).val 0).writeArr 611 (T.child i).val 0).writeArr
    610 (T.parent i).val (degree T p.remaining (T.parent i)-1)).writeArr
      611 (T.parent i).val (weight T p.remaining (T.parent i)-(i.val+1))

private theorem erase_exec (T : Tree N m) (p : Status N m) (i : Fin m)
    (width : N+(m+1)^2+100 < 2^w) (atChild : s.regs 611 = (T.child i).val)
    (atEdge : s.regs 612 = i.val) (atParent : s.regs 613 = (T.parent i).val)
    (degreeLen : (s.arrs 610).length = N) (weightLen : (s.arrs 611).length = N)
    (degreeAt : (s.arrs 610)[(T.parent i).val]? = some (degree T p.remaining (T.parent i)))
    (weightAt : (s.arrs 611)[(T.parent i).val]? = some (weight T p.remaining (T.parent i))) :
    Exec w eraseEdge s (erased s T p i) 20 := by
  let child := T.child i
  let parent := T.parent i
  let a := s.writeArr 610 child.val 0
  let b := a.writeArr 611 child.val 0
  let c := b.writeArr 610 parent.val (degree T p.remaining parent-1)
  have mag : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have square : m*m ≤ (m+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have nFit : N < 2^w := by omega
  have one : 1 < 2^w := by omega
  have zero : 0 < 2^w := by omega
  have childRead := regRead (w := w) atChild (child.isLt.trans nFit)
  have parentRead := regRead (w := w) atParent (parent.isLt.trans nFit)
  have edgeRead := regRead (w := w) atEdge (show i.val < 2^w by have := i.isLt; omega)
  have d := (degree_weight_bound T (R := p.remaining) parent).1
  have z := (degree_weight_bound T (R := p.remaining) parent).2
  have diff : child.val ≠ parent.val := fun eq => T.parent_ne_child i (Fin.ext eq.symm)
  have putD : Exec w (.write 610 (.reg 611) (.const 0)) s a 3 :=
    .write childRead (eval_const zero) (by rw [degreeLen]; exact child.isLt)
  have putW : Exec w (.write 611 (.reg 611) (.const 0)) a b 3 :=
    .write childRead (eval_const zero) (by simp [a,weightLen])
  have degreeB : (b.arrs 610)[parent.val]? = some (degree T p.remaining parent) := by
    rw [show b.arrs 610 = (s.arrs 610).set child.val 0 by simp [b,a],List.getElem?_set_ne diff]
    exact degreeAt
  have weightC : (c.arrs 611)[parent.val]? = some (weight T p.remaining parent) := by
    rw [show c.arrs 611 = (s.arrs 611).set child.val 0 by simp [c,b,a],List.getElem?_set_ne diff]
    exact weightAt
  have readD : (Expr.read 610 (.reg 613)).eval w b = some (degree T p.remaining parent) :=
    eval_read parentRead degreeB (by omega)
  have readW : (Expr.read 611 (.reg 613)).eval w c = some (weight T p.remaining parent) :=
    eval_read parentRead weightC (by omega)
  have serial : (Expr.op .add (.reg 612) (.const 1)).eval w c = some (i.val+1) :=
    (eval_op edgeRead (eval_const one)).trans (binop_add (by have := i.isLt; omega))
  have decD : Exec w (.write 610 (.reg 613) (.op .sub (.read 610 (.reg 613)) (.const 1))) b c 6 :=
    .write parentRead (subRead readD (eval_const one)) (by simp [b,a,degreeLen])
  have decW : Exec w (.write 611 (.reg 613) (.op .sub (.read 611 (.reg 613)) (.op .add (.reg 612) (.const 1))))
      c (erased s T p i) 8 := .write parentRead (subRead readW serial) (by simp [c,b,a,weightLen])
  exact putD.seq (putW.seq (decD.seq decW))

private def emitted (s : State) (T : Tree N m) (p : Status N m) (i : Fin m) : State :=
  (((s.writeArr 613 p.output.length i.val).writeArr 614 p.output.length (T.child i).val).writeArr
    615 p.output.length (T.parent i).val)

private theorem emit_exec (T : Tree N m) (p : Status N m) (i : Fin m)
    (width : N+(m+1)^2+100 < 2^w) (atChild : s.regs 611 = (T.child i).val)
    (atEdge : s.regs 612 = i.val) (atParent : s.regs 613 = (T.parent i).val) (atOut : s.regs 618 = p.output.length)
    (room : p.output.length < m) (lenE : (s.arrs 613).length = m) (lenC : (s.arrs 614).length = m)
    (lenP : (s.arrs 615).length = m) : Exec w emitEdge s (emitted s T p i) 9 := by
  let a := s.writeArr 613 p.output.length i.val
  let b := a.writeArr 614 p.output.length (T.child i).val
  have mag : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have nFit : N < 2^w := by omega
  have output := regRead (w := w) atOut (show p.output.length < 2^w by omega)
  have writeId : Exec w (.write 613 (.reg 618) (.reg 612)) s a 3 :=
    .write output (regRead atEdge (by have := i.isLt; omega)) (lenE.symm ▸ room)
  have writeChild : Exec w (.write 614 (.reg 618) (.reg 611)) a b 3 :=
    .write output (regRead atChild ((T.child i).isLt.trans nFit)) (by simpa [a,lenC] using room)
  have writeParent : Exec w (.write 615 (.reg 618) (.reg 613)) b (emitted s T p i) 3 :=
    .write output (regRead atParent ((T.parent i).isLt.trans nFit)) (by simpa [b,a,lenP] using room)
  exact writeId.seq (writeChild.seq writeParent)

private theorem erase_values {data : List Nat} {child parent : Fin N} {old new : Fin N → Nat}
    (delta : Nat) (size : data.length = N)
    (stored : ∀ v, data[v.val]? = some (old v)) (only : old child = delta)
    (rule : ∀ v, new v = old v - (if parent = v ∨ child = v then delta else 0)) :
    ∀ v, ((data.set child.val 0).set parent.val (old parent-delta))[v.val]? = some (new v) := by
  intro v
  by_cases atParent : parent = v
  · subst v
    have room : parent.val < (data.set child.val 0).length := by rw [List.length_set,size]; exact parent.isLt
    rw [List.getElem?_set_self room,rule,ite_eq_left (.inl rfl)]
  · rw [List.getElem?_set_ne (fun h => atParent (Fin.ext h))]
    by_cases atChild : child = v
    · subst v
      rw [List.getElem?_set_self (size.symm ▸ child.isLt),rule,ite_eq_left (.inr rfl),only,Nat.sub_self]
    · have miss : ¬(parent = v ∨ child = v) := fun h => h.elim atParent atChild
      rw [List.getElem?_set_ne (fun h => atChild (Fin.ext h)),stored,rule,ite_eq_right miss,Nat.sub_zero]

private theorem emit_values {data : List Nat} {prior : List (Fin m)} {i : Fin m}
    (value : Fin m → Nat) (room : prior.length < data.length)
    (stored : ∀ j : Fin prior.length, data[j.val]? = some (value (prior.get j))) :
    ∀ j : Fin (prior ++ [i]).length,
      (data.set prior.length (value i))[j.val]? = some (value ((prior ++ [i]).get j)) := by
  intro j
  by_cases early : j.val < prior.length
  · rw [List.getElem?_set_ne (by omega)]
    change data[j.val]? = some (value ((prior ++ [i])[j.val]))
    rw [List.getElem_append_left early]
    exact stored ⟨j.val,early⟩
  · have lt : j.val < prior.length+1 := by simpa only [List.length_append,List.length_singleton] using j.isLt
    have last : j.val = prior.length := by omega
    have element : (prior ++ [i]).get j = i := by
      change (prior ++ [i])[j.val] = i
      rw [List.getElem_append_right (by omega)]
      have zero : j.val-prior.length = 0 := by omega
      simp [zero]
    rw [element,last]
    exact List.getElem?_set_self room

theorem ram_peel_step (T : Tree N m) {p : Status N m} {v : Fin N} {rest : List (Fin N)} {i : Fin m}
    (memory : Memory T p s) (legal : Valid T p) (front : p.pending = v::rest)
    (live : i ∈ p.remaining) (leaf : T.child i = v)
    (endpoints : ∀ j : Fin m, ∃ a b : Fin N,
      (s.arrs 604)[j.val]? = some a.val ∧ (s.arrs 605)[j.val]? = some b.val ∧
      ((a = T.parent j ∧ b = T.child j) ∨ (a = T.child j ∧ b = T.parent j)))
    (fit : N+(m+1)^2+100 < 2^w) :
    ∃ t k, Exec w peelStep s t k ∧ k ≤ 120 ∧ Memory T (pop T p i rest) t ∧
      (∀ a : Arr, a ≠ 610 → a ≠ 611 → a ≠ 612 → a ≠ 613 → a ≠ 614 → a ≠ 615 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, (r < 611 ∨ 619 < r) → t.regs r = s.regs r := by
  let a := identified s T i
  let b := erased a T p i
  let u := emitted b T p i
  let next := pop T p i rest
  have leafNow : Leaf T p.remaining (T.child i) :=
    (legal.pending_spec _).mp (by rw [front,leaf]; exact List.mem_cons_self)
  have only := leaf_child_single T legal.closed leafNow
  have code : weight T p.remaining (T.child i) = i.val+1 := by simp [weight,only]
  have headAt : (s.arrs 612)[p.output.length]? = some (T.child i).val := by
    let j : Fin p.pending.length := ⟨0,by simp [front]⟩
    simpa [j,front,leaf] using memory.pending j
  obtain ⟨x,y,leftAt,rightAt,orientation⟩ := endpoints i
  have used := legal.output_length T
  have headFit := legal.queue_capacity T
  obtain ⟨k,find,timeFind⟩ := identify_exec T i fit (by omega) memory.head headAt
    ((memory.weight (T.child i)).trans (congrArg some code)) leftAt rightAt orientation
  have erase : Exec w eraseEdge a b 20 := erase_exec T p i fit rfl rfl rfl
    memory.degreeLength memory.weightLength (memory.degree _) (memory.weight _)
  have left : 0 < p.remaining.card := Finset.card_pos.mpr ⟨i,live⟩
  have room : p.output.length < m := by omega
  have emit : Exec w emitEdge b u 9 := emit_exec T p i fit rfl rfl rfl memory.head room
    memory.edgeLength memory.childLength memory.parentLength
  have len (j : Arr) : (u.arrs j).length = (s.arrs j).length := by
    simp only [u,emitted,b,erased,a,identified,State.writeArr_arrs_length,State.setReg_arrs]
  have keepArrays (j : Arr) (h610 : j ≠ 610) (h611 : j ≠ 611) (h613 : j ≠ 613)
      (h614 : j ≠ 614) (h615 : j ≠ 615) : u.arrs j = s.arrs j := by
    simp [u,emitted,b,erased,a,identified,h610,h611,h613,h614,h615]
  have keepRegs (r : Reg) (h611 : r ≠ 611) (h612 : r ≠ 612) (h613 : r ≠ 613) : u.regs r = s.regs r := by
    simp [u,emitted,b,erased,a,identified,h611,h612,h613]
  have degreeNow (v : Fin N) : (u.arrs 610)[v.val]? = some (degree T next.remaining v) := by
    have data := erase_values (child := T.child i) (parent := T.parent i) (new := degree T next.remaining)
      1 memory.degreeLength memory.degree leafNow.2 (fun v => (degree_weight_erase T live v).1) v
    simpa [u,emitted,b,erased,a,identified] using data
  have weightNow (v : Fin N) : (u.arrs 611)[v.val]? = some (weight T next.remaining v) := by
    have data := erase_values (child := T.child i) (parent := T.parent i) (new := weight T next.remaining)
      (i.val+1) memory.weightLength memory.weight code (fun v => (degree_weight_erase T live v).2) v
    simpa [u,emitted,b,erased,a,identified] using data
  have edgeNow (j : Fin next.output.length) : (u.arrs 613)[j.val]? = some (next.output.get j).val := by
    have data := emit_values (i := i) Fin.val (memory.edgeLength.symm ▸ room) memory.edge j
    simpa [u,emitted,b,erased,a,identified,next,pop] using data
  have childNow (j : Fin next.output.length) : (u.arrs 614)[j.val]? = some (T.child (next.output.get j)).val := by
    have data := emit_values (i := i) (fun x => (T.child x).val) (memory.childLength.symm ▸ room) memory.child j
    simpa [u,emitted,b,erased,a,identified,next,pop] using data
  have parentNow (j : Fin next.output.length) : (u.arrs 615)[j.val]? = some (T.parent (next.output.get j)).val := by
    have data := emit_values (i := i) (fun x => (T.parent x).val) (memory.parentLength.symm ▸ room) memory.parent j
    simpa [u,emitted,b,erased,a,identified,next,pop] using data
  have queueLen : (u.arrs 612).length = N := (len 612).trans memory.queueLength
  have rootAt : u.regs 610 = T.root.val := memory.root
  have parentAt : u.regs 613 = (T.parent i).val := rfl
  have headReg : u.regs 618 = p.output.length := memory.head
  have tailReg : u.regs 619 = p.output.length+p.pending.length := memory.tail
  have pending (j : Fin p.pending.length) : (u.arrs 612)[p.output.length+j.val]? = some p.pending[j.val].val := by
    rw [keepArrays 612 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact memory.pending j
  obtain ⟨t,l,queue,timeQueue,queueSize,head,tail,pendingNow,arrs,regs⟩ :=
    advance_queue_exec T legal front live leaf fit rootAt parentAt headReg tailReg (degreeNow (T.parent i)) queueLen pending
  refine ⟨t,_,find.seq (erase.seq (emit.seq queue)),by omega,?_,?_,?_⟩
  · refine ⟨(regs 610 (by decide) (by decide)).trans rootAt,?_,?_,?_,?_,queueSize,head,tail,pendingNow,?_,?_,?_,?_,?_,?_⟩
    · rw [arrs 610 (by decide),len]; exact memory.degreeLength
    · rw [arrs 611 (by decide),len]; exact memory.weightLength
    · intro v; rw [arrs 610 (by decide)]; exact degreeNow v
    · intro v; rw [arrs 611 (by decide)]; exact weightNow v
    · rw [arrs 613 (by decide),len]; exact memory.edgeLength
    · rw [arrs 614 (by decide),len]; exact memory.childLength
    · rw [arrs 615 (by decide),len]; exact memory.parentLength
    · intro j; rw [arrs 613 (by decide)]; exact edgeNow j
    · intro j; rw [arrs 614 (by decide)]; exact childNow j
    · intro j; rw [arrs 615 (by decide)]; exact parentNow j
  · intro j h610 h611 h612 h613 h614 h615
    exact (arrs j h612).trans (keepArrays j h610 h611 h613 h614 h615)
  · intro r h
    have safe (j : Reg) (lo : 611 ≤ j) (hi : j ≤ 619) : r ≠ j :=
      h.elim (fun l => (l.trans_le lo).ne) (fun u => (hi.trans_lt u).ne.symm)
    exact (regs r (safe 618 (by decide) (by decide)) (safe 619 (by decide) (by decide))).trans
      (keepRegs r (safe 611 (by decide) (by decide)) (safe 612 (by decide) (by decide)) (safe 613 (by decide) (by decide)))

end DFlat.Ram.Peel
