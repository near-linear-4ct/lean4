import TransferRam
import GraphMinor.Compute.PlanarityRamPrefix
import GraphMinor.Compute.PlanarityRamSolveList

/-! Save an array prefix on a preallocated word stack, with its length in
the last slot, then restore it into an exact-size array. -/

namespace DFlat.Ram.Stack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def Holds (buf : Arr) (sp : Reg) (capacity : Nat) (frames : List Nat) (s : State) : Prop :=
  (s.arrs buf).length = capacity ∧ s.regs sp = frames.length ∧ (s.arrs buf).take frames.length = frames

private def slot (sp : Reg) : Expr := .op .add (.reg sp) (.reg 94)
private def tailSlot (sp lengthReg : Reg) : Expr := .op .add (.reg sp) (.reg lengthReg)
private def advance (sp lengthReg : Reg) : Expr := .op .add (tailSlot sp lengthReg) (.const 1)
private def trailer (sp : Reg) : Expr := .op .sub (.reg sp) (.const 1)
private def retreat (sp lengthReg : Reg) : Expr := .op .sub (.op .sub (.reg sp) (.reg lengthReg)) (.const 1)

def push (buf : Arr) (sp lengthReg : Reg) (src : Arr) : Cmd :=
  .seq (Parts.transfer (.reg lengthReg) (slot sp) (.read src (.reg 94)) buf)
    (.seq (.write buf (tailSlot sp lengthReg) (.reg lengthReg)) (.assign sp (advance sp lengthReg)))

def pop (buf : Arr) (sp lengthReg : Reg) (dst : Arr) : Cmd :=
  .seq (.assign lengthReg (.read buf (trailer sp))) (.seq (.assign sp (retreat sp lengthReg))
    (.seq (.alloc dst (.reg lengthReg)) (Parts.transfer (.reg lengthReg) (.reg 94) (.read buf (slot sp)) dst)))

private theorem lookup_take {xs ys : List Nat} (prefixEq : xs.take ys.length = ys)
    {i : Nat} (hi : i < ys.length) : xs[i]? = ys[i]? := by
  simpa only [List.getElem?_take, hi, ↓reduceIte] using congrArg (fun l : List Nat => l[i]?) prefixEq

private theorem take_ext {xs ys : List Nat} (eq : ∀ i < ys.length, xs[i]? = ys[i]?) :
    xs.take ys.length = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < ys.length
  · simpa only [List.getElem?_take, hi, ↓reduceIte] using eq i hi
  · rw [List.getElem?_take, ite_eq_right hi, List.getElem?_eq_none (by omega)]

private theorem regRead {w : Nat} {s : State} {r : Reg} {v : Nat}
    (eq : s.regs r = v) (fit : v < 2^w) : (Expr.reg r).eval w s = some v := by simp [eq,fit]

private theorem subRead {w : Nat} {s : State} {a b : Expr} {x y : Nat}
    (ha : a.eval w s = some x) (hb : b.eval w s = some y) :
    (Expr.op .sub a b).eval w s = some (x-y) :=
  (eval_op ha hb).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt (Expr.eval_lt ha)))

theorem push_spec {w capacity : Nat} {buf src : Arr} {sp lengthReg : Reg}
    {frames words : List Nat} {s : State} (distinct : buf ≠ src)
    (spFresh : sp ≠ 94) (lenFresh : lengthReg ≠ 94) (_separate : sp ≠ lengthReg)
    (width : capacity+10 < 2^w) (held : Holds buf sp capacity frames s)
    (size : s.regs lengthReg = words.length) (source : (s.arrs src).take words.length = words)
    (room : frames.length+words.length+1 ≤ capacity) (fits : ∀ x ∈ words, x < 2^w) :
    ∃ t time, Exec w (push buf sp lengthReg src) s t time ∧ time ≤ 40*(words.length+1) ∧
      Holds buf sp capacity (frames ++ words ++ [words.length]) t ∧
      (∀ j : Arr, j ≠ buf → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  have sizeFit : words.length < 2^w := by omega
  have spFit : frames.length < 2^w := by omega
  have wide : 1 < 2^w := by omega
  let addr (i : Fin words.length) := frames.length+i.val
  have readLen (u : State) (f : Parts.Frame buf s u) : (Expr.reg lengthReg).eval w u = some words.length :=
    regRead ((f.2.2 lengthReg lenFresh).trans size) sizeFit
  have args (i : Fin words.length) (u : State) (f : Parts.Frame buf s u) (atI : u.regs 94 = i.val) :
      (slot sp).eval w u = some (addr i) ∧ (Expr.read src (.reg 94)).eval w u = some words[i.val] := by
    have cursor := regRead (w := w) atI (i.isLt.trans sizeFit)
    have pointer := regRead (w := w) ((f.2.2 sp spFresh).trans held.2.1) spFit
    have dest : (slot sp).eval w u = some (addr i) :=
      (eval_op pointer cursor).trans (binop_add (by have := i.isLt; omega))
    have data : (u.arrs src)[i.val]? = some words[i.val] := by
      rw [f.1 src distinct.symm, lookup_take source i.isLt, List.getElem?_eq_getElem i.isLt]
    exact ⟨dest, eval_read cursor data (fits _ (List.getElem_mem i.isLt))⟩
  obtain ⟨u,k,copy,cost,frame,cells,old⟩ := Parts.transfer_spec (target := buf) (a := s)
    (count := .reg lengthReg) (index := slot sp) (value := .read src (.reg 94)) addr
    (fun i => words[i.val]) sizeFit wide (fun i => by rw [held.1]; have := i.isLt; dsimp [addr]; omega)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (by change (1 : Nat) ≤ 8; decide)
    (by change (6 : Nat) ≤ 14; decide) readLen args
  let endOfData := frames.length+words.length
  let a := u.writeArr buf endOfData words.length
  let t := a.setReg sp (endOfData+1)
  have pointer := regRead (w := w) ((frame.2.2 sp spFresh).trans held.2.1) spFit
  have tailRead : (tailSlot sp lengthReg).eval w u = some endOfData :=
    (eval_op pointer (readLen u frame)).trans (binop_add (by omega))
  have tailRoom : endOfData < (u.arrs buf).length := by rw [frame.2.1,held.1]; dsimp [endOfData]; omega
  have writeLength : Exec w (.write buf (tailSlot sp lengthReg) (.reg lengthReg)) u a 5 :=
    .write tailRead (readLen u frame) tailRoom
  have next : (advance sp lengthReg).eval w a = some (endOfData+1) :=
    (eval_op (show (tailSlot sp lengthReg).eval w a = some endOfData from tailRead)
      (eval_const wide)).trans (binop_add (by dsimp [endOfData]; omega))
  have setPointer : Exec w (.assign sp (advance sp lengthReg)) a t 6 := .assign next
  have payload : PrefixAt u buf capacity (frames ++ words) := by
    refine ⟨frame.2.1.trans held.1,by simp; omega,?_⟩
    apply take_ext
    intro j hj
    by_cases earlier : j < frames.length
    · rw [old j (fun i => by dsimp [addr]; omega), lookup_take held.2.2 earlier, List.getElem?_append_left earlier]
    · have index : j-frames.length < words.length := by simp at hj; omega
      let i : Fin words.length := ⟨j-frames.length,index⟩
      have position : addr i = j := by dsimp [addr,i]; omega
      rw [← position, cells, position, List.getElem?_append_right (by omega), List.getElem?_eq_getElem index]
  have topped := payload.write_end (by simp; omega) words.length
  have full : Holds buf sp capacity (frames ++ words ++ [words.length]) t := by
    have topped' : PrefixAt a buf capacity (frames ++ words ++ [words.length]) := by
      simpa only [a,endOfData,List.length_append] using topped
    refine ⟨topped'.1,?_,topped'.2.2⟩
    simp [t,endOfData,Nat.add_assoc]
  refine ⟨t,_,copy.seq (writeLength.seq setPointer),by omega,full,?_,?_⟩
  · intro j ne
    exact (State.writeArr_arrs_ne _ _ _ ne).trans (frame.1 j ne)
  · intro r hsp h94
    exact (State.setReg_regs_ne _ _ hsp).trans (frame.2.2 r h94)

theorem pop_spec {w capacity : Nat} {buf dst : Arr} {sp lengthReg : Reg}
    {frames words : List Nat} {s : State} (distinct : buf ≠ dst)
    (spFresh : sp ≠ 94) (lenFresh : lengthReg ≠ 94) (separate : sp ≠ lengthReg)
    (width : capacity+10 < 2^w) (held : Holds buf sp capacity (frames ++ words ++ [words.length]) s)
    (fits : ∀ x ∈ words, x < 2^w) :
    ∃ t time, Exec w (pop buf sp lengthReg dst) s t time ∧ time ≤ 40*(words.length+1) ∧
      Holds buf sp capacity frames t ∧ t.arrs dst = words ∧ t.regs lengthReg = words.length ∧
      (∀ j : Arr, j ≠ dst → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ sp → r ≠ lengthReg → r ≠ 94 → t.regs r = s.regs r := by
  let data := frames ++ words
  let endOfData := frames.length+words.length
  let a := s.setReg lengthReg words.length
  let b := a.setReg sp frames.length
  let ready := b.setArr dst (List.replicate words.length 0)
  have cap : (data ++ [words.length]).length ≤ capacity := by
    have eq := congrArg List.length held.2.2
    rw [List.length_take, held.1] at eq
    change (frames ++ words ++ [words.length]).length ≤ capacity
    rw [← eq]
    exact Nat.min_le_right _ _
  have dataLen : data.length = endOfData := by simp [data,endOfData]
  have fullLen : (data ++ [words.length]).length = endOfData+1 := by simp [dataLen]
  have room : endOfData+1 ≤ capacity := by rw [← fullLen]; exact cap
  have sizeFit : words.length < 2^w := by dsimp [endOfData] at room; omega
  have spFit : endOfData+1 < 2^w := by omega
  have baseFit : frames.length < 2^w := by dsimp [endOfData] at room; omega
  have wide : 1 < 2^w := by omega
  have pointer : (Expr.reg sp).eval w s = some (endOfData+1) := regRead (held.2.1.trans fullLen) spFit
  have endAt : endOfData < (data ++ [words.length]).length := by rw [fullLen]; omega
  have header : (s.arrs buf)[endOfData]? = some words.length := by
    rw [lookup_take held.2.2 endAt]
    change (data ++ [words.length])[endOfData]? = _
    rw [List.getElem?_append_right (by rw [dataLen]),dataLen,Nat.sub_self]
    rfl
  have last : (trailer sp).eval w s = some endOfData := by
    simpa only [trailer, Nat.add_sub_cancel] using subRead pointer (eval_const wide)
  have loadLength : Exec w (.assign lengthReg (.read buf (trailer sp))) s a 5 :=
    .assign (eval_read last header sizeFit)
  have lenA : a.regs lengthReg = words.length := State.setReg_regs_self _ _ _
  have readSizeA : (Expr.reg lengthReg).eval w a = some words.length := regRead lenA sizeFit
  have readSpA : (Expr.reg sp).eval w a = some (endOfData+1) :=
    regRead ((State.setReg_regs_ne _ _ separate).trans (held.2.1.trans fullLen)) spFit
  have ptr : (retreat sp lengthReg).eval w a = some frames.length := by
    have value := subRead (subRead readSpA readSizeA) (eval_const (s := a) wide)
    have eq : endOfData+1-words.length-1 = frames.length := by dsimp [endOfData]; omega
    simpa only [retreat,eq] using value
  have movePointer : Exec w (.assign sp (retreat sp lengthReg)) a b 6 := .assign ptr
  have lenB : b.regs lengthReg = words.length :=
    (State.setReg_regs_ne _ _ separate.symm).trans lenA
  have baseB : ready.regs sp = frames.length := State.setReg_regs_self _ _ _
  have alloc : Exec w (.alloc dst (.reg lengthReg)) b ready (1+words.length) :=
    .alloc (regRead lenB sizeFit)
  have readLen (u : State) (f : Parts.Frame dst ready u) :
      (Expr.reg lengthReg).eval w u = some words.length :=
    regRead ((f.2.2 lengthReg lenFresh).trans lenB) sizeFit
  have args (i : Fin words.length) (u : State) (f : Parts.Frame dst ready u) (atI : u.regs 94 = i.val) :
      (Expr.reg 94).eval w u = some i.val ∧ (Expr.read buf (slot sp)).eval w u = some words[i.val] := by
    have cursor := regRead (w := w) atI (i.isLt.trans sizeFit)
    have stackPtr : (Expr.reg sp).eval w u = some frames.length :=
      regRead ((f.2.2 sp spFresh).trans baseB) baseFit
    have address : (slot sp).eval w u = some (frames.length+i.val) :=
      (eval_op stackPtr cursor).trans (binop_add (by have := i.isLt; dsimp [endOfData] at spFit; omega))
    have below : frames.length+i.val < data.length := by rw [dataLen]; dsimp [endOfData]; exact Nat.add_lt_add_left i.isLt _
    have word : (u.arrs buf)[frames.length+i.val]? = some words[i.val] := by
      rw [f.1 buf distinct, State.setArr_arrs_ne _ _ distinct]
      change (s.arrs buf)[frames.length+i.val]? = _
      rw [lookup_take held.2.2 (show frames.length+i.val < (data ++ [words.length]).length by simp; omega)]
      change (data ++ [words.length])[frames.length+i.val]? = _
      rw [List.getElem?_append_left below]
      change (frames ++ words)[frames.length+i.val]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.isLt]
    exact ⟨cursor,eval_read address word (fits _ (List.getElem_mem i.isLt))⟩
  obtain ⟨t,k,copy,cost,frame,cells,_⟩ := Parts.transfer_spec (target := dst) (a := ready)
    (count := .reg lengthReg) (index := .reg 94) (value := .read buf (slot sp)) Fin.val
    (fun i => words[i.val]) sizeFit wide (fun i => by simp [ready]) Fin.val_injective
    (by change (1 : Nat) ≤ 8; decide) (by change (6 : Nat) ≤ 14; decide) readLen args
  have stackArr : t.arrs buf = s.arrs buf :=
    (frame.1 buf distinct).trans (State.setArr_arrs_ne _ _ distinct)
  have previous : Holds buf sp capacity frames t := by
    refine ⟨by rw [stackArr]; exact held.1,(frame.2.2 sp spFresh).trans baseB,?_⟩
    rw [stackArr]
    apply take_ext
    intro j hj
    have before : j < data.length := by rw [dataLen]; dsimp [endOfData]; omega
    rw [lookup_take held.2.2 (show j < (data ++ [words.length]).length by simp; omega)]
    change (data ++ [words.length])[j]? = _
    rw [List.getElem?_append_left before]
    change (frames ++ words)[j]? = _
    rw [List.getElem?_append_left hj]
  have len : (t.arrs dst).length = words.length := by simpa [ready] using frame.2.1
  have output : t.arrs dst = words := by
    have prefixEq : (t.arrs dst).take words.length = words := by
      apply take_ext
      intro i hi
      rw [List.getElem?_eq_getElem hi]
      exact cells ⟨i,hi⟩
    rw [List.take_of_length_le len.le] at prefixEq
    exact prefixEq
  refine ⟨t,_,loadLength.seq (movePointer.seq (alloc.seq copy)),by omega,previous,output,
    (frame.2.2 lengthReg lenFresh).trans lenB,?_,?_⟩
  · intro j ne
    exact (frame.1 j ne).trans (State.setArr_arrs_ne _ _ ne)
  · intro r hsp hlen h94
    exact (frame.2.2 r h94).trans ((State.setReg_regs_ne _ _ hsp).trans (State.setReg_regs_ne _ _ hlen))

end DFlat.Ram.Stack
