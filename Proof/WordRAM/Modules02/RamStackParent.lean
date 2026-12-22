import RamStackBatch
import RamProgress
import RamBridge
import DFlat.Plane.EdgeBound

/-! The configuration branch saves the original endpoints, placement
records, and survivor mask across its recursive call. -/

namespace DFlat.Ram.Stack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

variable {α : Type} {n e f : Nat} {G : Rotation n e f}
    {F : Batch.Format α (n+1) 8202} {xs : List α} {flags : Fin (n+1) → Bool}

structure Parent (G : Rotation n e f) (F : Batch.Format α (n+1) 8202)
    (xs : List α) (flags : Fin (n+1) → Bool) (s : State) : Prop where
  order : s.regs 30 = n+1
  ends : Physical.Endpoints s G
  rows : Batch.Stored F xs s
  mask : ∀ i : Fin (n+1), (s.arrs 227)[i.val]? = some (flags i).toNat

private def endpointWords (G : Rotation n e f) (side : Bool) : List Nat :=
  List.ofFn (fun i : Fin e => (G.tail (i,side)).val)

private def rowIndex {m : Nat} (i : Fin (40*m)) : Fin m :=
  ⟨i.val/40, by have := i.isLt; omega⟩

private def columnIndex {m : Nat} (i : Fin (40*m)) : Fin 40 :=
  ⟨i.val%40, Nat.mod_lt _ (by decide)⟩

private def rowWord (F : Batch.Format α (n+1) 8202) (xs : List α)
    (i : Fin (40*xs.length)) : Nat := F.row (xs.get (rowIndex i)) (columnIndex i)

private def rowWords (F : Batch.Format α (n+1) 8202) (xs : List α) : List Nat :=
  List.ofFn (rowWord F xs)

private def maskWords (flags : Fin (n+1) → Bool) : List Nat := List.ofFn fun i => (flags i).toNat

def parentEntries (G : Rotation n e f) (F : Batch.Format α (n+1) 8202)
    (xs : List α) (flags : Fin (n+1) → Bool) : List Entry :=
  [⟨36,37,endpointWords G false⟩, ⟨37,37,endpointWords G true⟩,
    ⟨403,511,rowWords F xs⟩, ⟨227,30,maskWords flags⟩]

def serializeParent (G : Rotation n e f) (F : Batch.Format α (n+1) 8202)
    (xs : List α) (flags : Fin (n+1) → Bool) : List Nat :=
  serialized (parentEntries G F xs flags)

theorem serializeParent_length : (serializeParent G F xs flags).length = 2*e+40*xs.length+(n+1)+4 := by
  simp [serializeParent, parentEntries, serialized, endpointWords, rowWords, maskWords]
  omega

theorem serializeParent_bound (tri : G.Triangulated) (short : xs.length ≤ n+1) :
    (serializeParent G F xs flags).length ≤ 50*(n+1) := by
  rw [serializeParent_length, tri.size_exact]
  omega

private def selection : List (Arr × Reg) := [(36,37),(37,37),(403,511),(227,30)]

def pushParent (buf : Arr) (sp : Reg) : Cmd :=
  .seq (.assign 511 (.op .mul (.const 40) (.reg 455))) (pushAll buf sp selection)

def popParent (buf : Arr) (sp : Reg) : Cmd :=
  .seq (popAll buf sp selection) (.assign 455 (.op .div (.reg 511) (.const 40)))

private theorem read_ofFn {m : Nat} (g : Fin m → Nat) (i : Fin m) :
    (List.ofFn g)[i.val]? = some (g i) := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

private theorem prefix_ofFn {m : Nat} {data : List Nat} (g : Fin m → Nat)
    (read : ∀ i : Fin m, data[i.val]? = some (g i)) : data.take m = List.ofFn g := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m
  · rw [List.getElem?_take, ite_eq_left hi]
    exact (read ⟨i,hi⟩).trans (read_ofFn g ⟨i,hi⟩).symm
  · rw [List.getElem?_take, ite_eq_right hi, List.getElem?_eq_none (by simpa using hi)]

private theorem recordWord (i : Fin xs.length) (j : Fin 40) :
    (rowWords F xs)[40*i.val+j.val]? = some (F.row (xs.get i) j) := by
  let p : Fin (40*xs.length) := ⟨40*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩
  have row : rowIndex p = i := by
    apply Fin.ext
    change (40*i.val+j.val)/40 = i.val
    have := j.isLt
    omega
  have col : columnIndex p = j := by
    apply Fin.ext
    change (40*i.val+j.val)%40 = j.val
    have := j.isLt
    omega
  have get := read_ofFn (rowWord F xs) p
  simpa only [p, rowWord, row, col, rowWords] using get

private theorem parentSafe {buf : Arr} {sp : Reg} (freshBuf : 800 < buf) (freshSp : 800 < sp) :
    ∀ x ∈ parentEntries G F xs flags, buf ≠ x.arr ∧ x.lengthReg ≠ 94 ∧ sp ≠ x.lengthReg := by
  intro x mem
  simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals exact ⟨(Nat.lt_trans (by dsimp only; decide) freshBuf).ne.symm,by dsimp only; decide,
    (Nat.lt_trans (by dsimp only; decide) freshSp).ne.symm⟩

private theorem parentFits {w : Nat} (vertexFit : n+1 < 2^w) (one : 1 < 2^w)
    (fits : ∀ x ∈ xs, ∀ j, F.row x j < 2^w) :
    ∀ x ∈ parentEntries G F xs flags, ∀ a ∈ x.words, a < 2^w := by
  intro x mem a word
  simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp word
    exact (G.tail (i,false)).isLt.trans vertexFit
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp word
    exact (G.tail (i,true)).isLt.trans vertexFit
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp word
    exact fits _ (xs.get_mem (rowIndex i)) (columnIndex i)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp word
    exact (Bool.toNat_le (flags i)).trans_lt one

private theorem parentSource {s : State} (parent : Parent G F xs flags s) (rowLen : s.regs 511 = 40*xs.length) :
    ∀ x ∈ parentEntries G F xs flags,
      s.regs x.lengthReg = x.words.length ∧ (s.arrs x.arr).take x.words.length = x.words := by
  intro x mem
  simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · refine ⟨by simpa [endpointWords] using parent.ends.1,?_⟩
    simpa only [endpointWords, List.length_ofFn] using
      prefix_ofFn (fun i : Fin e => (G.tail (i,false)).val) (fun i => parent.ends.2 (i,false))
  · refine ⟨by simpa [endpointWords] using parent.ends.1,?_⟩
    simpa only [endpointWords, List.length_ofFn] using
      prefix_ofFn (fun i : Fin e => (G.tail (i,true)).val) (fun i => parent.ends.2 (i,true))
  · refine ⟨by simpa [rowWords] using rowLen,?_⟩
    have read (i : Fin (40*xs.length)) : (s.arrs 403)[i.val]? = some (rowWord F xs i) := by
      have eq : 40*(rowIndex i).val+(columnIndex i).val = i.val := by
        change 40*(i.val/40)+i.val%40 = i.val
        omega
      have data := parent.rows.data (rowIndex i) (columnIndex i)
      rw [eq] at data
      exact data
    simpa only [rowWords, List.length_ofFn] using prefix_ofFn (rowWord F xs) read
  · refine ⟨by simpa [maskWords] using parent.order,?_⟩
    simpa only [maskWords, List.length_ofFn] using prefix_ofFn (fun i => (flags i).toNat) parent.mask

theorem push_parent_spec {w cap : Nat} {buf : Arr} {sp : Reg} {frames : List Nat} {s : State}
    (tri : G.Triangulated) (short : xs.length ≤ n+1) (freshBuf : 800 < buf) (freshSp : 800 < sp)
    (width : cap+100 < 2^w) (room : frames.length+50*(n+1) ≤ cap)
    (parent : Parent G F xs flags s) (held : Holds buf sp cap frames s)
    (fits : ∀ x ∈ xs, ∀ j, F.row x j < 2^w) :
    ∃ t time, Exec w (pushParent buf sp) s t time ∧ time ≤ 2200*(n+1) ∧
      Holds buf sp cap (frames ++ serializeParent G F xs flags) t ∧
      (∀ j : Arr, j ≠ buf → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ 511 → r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  let a := s.setReg 511 (40*xs.length)
  have capBound : (serializeParent G F xs flags).length ≤ 50*(n+1) := serializeParent_bound tri short
  have nFit : n+1 < 2^w := by omega
  have readCount : (Expr.reg 455).eval w s = some xs.length := by
    simp [parent.rows.count, show xs.length < 2^w by omega]
  have scale : (Expr.op .mul (.const 40) (.reg 455)).eval w s = some (40*xs.length) :=
    (eval_op (eval_const (show 40 < 2^w by omega)) readCount).trans (checkWord_of_lt (by omega))
  have prepare : Exec w (.assign 511 (.op .mul (.const 40) (.reg 455))) s a 4 := .assign scale
  have init : Parent G F xs flags a :=
    ⟨parent.order,parent.ends,⟨parent.rows.count,parent.rows.cap,parent.rows.data⟩,parent.mask⟩
  have not511 : sp ≠ 511 := ((show 511 < 800 by decide).trans freshSp).ne.symm
  have heldA : Holds buf sp cap frames a :=
    ⟨held.1,(State.setReg_regs_ne _ _ not511).trans held.2.1,held.2.2⟩
  have space : frames.length+(serialized (parentEntries G F xs flags)).length ≤ cap :=
    (Nat.add_le_add_left capBound frames.length).trans room
  obtain ⟨t,k,run,time,stack,arrs,regs⟩ := push_all_spec
    ((show 94 < 800 by decide).trans freshSp).ne.symm (by omega) heldA (parentSafe freshBuf freshSp)
    (parentSource init (State.setReg_regs_self _ _ _)) space
    (parentFits nFit (by omega) fits)
  refine ⟨t,_,prepare.seq run,?_,stack,arrs,?_⟩
  · change k ≤ 40*(serializeParent G F xs flags).length+1 at time
    omega
  · intro r h511 hsp h94
    exact (regs r hsp h94).trans (State.setReg_regs_ne _ _ h511)

theorem pop_parent_spec {w cap : Nat} {buf : Arr} {sp : Reg} {frames : List Nat} {s : State}
    (tri : G.Triangulated) (short : xs.length ≤ n+1) (freshBuf : 800 < buf) (freshSp : 800 < sp)
    (width : cap+100 < 2^w) (held : Holds buf sp cap (frames ++ serializeParent G F xs flags) s)
    (fits : ∀ x ∈ xs, ∀ j, F.row x j < 2^w) :
    ∃ t time, Exec w (popParent buf sp) s t time ∧ time ≤ 2200*(n+1) ∧
      Parent G F xs flags t ∧ Holds buf sp cap frames t ∧
      (∀ j : Arr, j ≠ 36 → j ≠ 37 → j ≠ 403 → j ≠ 227 → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ 30 → r ≠ 37 → r ≠ 455 → r ≠ 511 → r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  have capBound : (serializeParent G F xs flags).length ≤ 50*(n+1) := serializeParent_bound tri short
  have used : (frames ++ serializeParent G F xs flags).length ≤ cap := by
    have length := congrArg List.length held.2.2
    rw [List.length_take,held.1] at length
    rw [← length]
    exact Nat.min_le_right _ _
  have nFit : n+1 < 2^w := by
    rw [List.length_append, serializeParent_length] at used
    omega
  have distinct : ((parentEntries G F xs flags).map Entry.arr).Nodup := by
    change ([36,37,403,227] : List Arr).Nodup
    decide
  have agree : ∀ a ∈ parentEntries G F xs flags, ∀ b ∈ parentEntries G F xs flags,
      a.lengthReg = b.lengthReg → a.words.length = b.words.length := by
    intro a ha b hb eq
    simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [endpointWords, rowWords, maskWords] at eq ⊢
  obtain ⟨u,k,run,time,stack,restored,arrs,regs⟩ := pop_all_spec
    ((show 94 < 800 by decide).trans freshSp).ne.symm (by omega) held (parentSafe freshBuf freshSp)
    distinct agree (parentFits nFit (by omega) fits)
  have left := restored ⟨36,37,endpointWords G false⟩ (by simp [parentEntries])
  have right := restored ⟨37,37,endpointWords G true⟩ (by simp [parentEntries])
  have rows := restored ⟨403,511,rowWords F xs⟩ (by simp [parentEntries])
  have mask := restored ⟨227,30,maskWords flags⟩ (by simp [parentEntries])
  have rowSize : u.regs 511 = 40*xs.length := by simpa [rowWords] using rows.2
  have rowFit : 40*xs.length < 2^w := by
    rw [List.length_append, serializeParent_length] at used
    omega
  have readRows : (Expr.reg 511).eval w u = some (40*xs.length) := by simp [rowSize,rowFit]
  have sizeExpr : (Expr.op .div (.reg 511) (.const 40)).eval w u = some xs.length := by
    rw [eval_op readRows (eval_const (show 40 < 2^w by omega))]
    simp [BinOp.eval, BinOp.raw, show (40*xs.length)/40 = xs.length by omega,
      checkWord_of_lt (short.trans_lt nFit)]
  let t := u.setReg 455 xs.length
  have finish : Exec w (.assign 455 (.op .div (.reg 511) (.const 40))) u t 4 := .assign sizeExpr
  have again : Parent G F xs flags t := by
    refine ⟨?_,⟨?_,?_⟩,⟨rfl,?_,?_⟩,?_⟩
    · simpa [t,maskWords] using mask.2
    · simpa [t,endpointWords] using left.2
    · rintro ⟨i,side⟩
      cases side
      · change (u.arrs 36)[i.val]? = some (G.tail (i,false)).val
        rw [left.1]
        exact read_ofFn (fun j : Fin e => (G.tail (j,false)).val) i
      · change (u.arrs 37)[i.val]? = some (G.tail (i,true)).val
        rw [right.1]
        exact read_ofFn (fun j : Fin e => (G.tail (j,true)).val) i
    · change 40*xs.length ≤ (u.arrs 403).length
      rw [rows.1,rowWords,List.length_ofFn]
    · intro i j
      change (u.arrs 403)[40*i.val+j.val]? = _
      rw [rows.1]
      exact recordWord i j
    · intro i
      change (u.arrs 227)[i.val]? = _
      rw [mask.1]
      exact read_ofFn (fun j => (flags j).toNat) i
  refine ⟨t,_,run.seq finish,?_,again,?_,?_,?_⟩
  · change k ≤ 40*(serializeParent G F xs flags).length+1 at time
    omega
  · refine ⟨stack.1,?_,stack.2.2⟩
    exact (State.setReg_regs_ne _ _ ((show 455 < 800 by decide).trans freshSp).ne.symm).trans stack.2.1
  · intro j h36 h37 h403 h227
    apply arrs j
    intro x mem
    simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> assumption
  · intro r h30 h37 h455 h511 hsp h94
    apply (State.setReg_regs_ne _ _ h455).trans (regs r hsp h94 ?_)
    intro x mem
    simp only [parentEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> assumption

end DFlat.Ram.Stack
