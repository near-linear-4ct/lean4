import RamPeelCount
import RamCompact
import GraphMinor.Compute.PlanarityRamPrefix

/-! Select the root and initialize the degree-one queue for leaf peeling. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical

variable {w N m : Nat} {s : State}

def RootChoice (off : Fin N → Prop) (label : Fin N → Fin N) (root : Fin N) : Prop :=
  ∃ x : Fin N, off x ∧ root = label x ∧ ∀ y : Fin N, off y → y.val ≤ x.val

private def rootStep : Cmd := .ite (.op .eq (.read 602 (.reg 611)) (.const 0))
  (.assign 610 (.read 603 (.reg 611))) .skip

private def findRoot : Cmd := .seq (.assign 611 (.const 0)) (forUp 611 (.reg 30) rootStep)

private theorem ram_find_root (label : Fin N → Fin N) (off : Fin N → Prop)
    (order : s.regs 30 = N) (marks : ∀ x : Fin N, ∃ b, (s.arrs 602)[x.val]? = some b ∧ b < 2^w ∧ (b = 0 ↔ off x))
    (labels : ∀ x : Fin N, off x → (s.arrs 603)[x.val]? = some (label x).val)
    (offExists : ∃ x : Fin N, off x) (fit : N+10 < 2^w) :
    ∃ t time root, Exec w findRoot s t time ∧ time ≤ 20*(N+1) ∧ t.regs 610 = root.val ∧
      RootChoice off label root ∧ t.arrs = s.arrs ∧ ∀ r : Reg, r ≠ 610 → r ≠ 611 → t.regs r = s.regs r := by
  let initial := s.setReg 611 0
  let Found (i : Nat) (u : State) :=
    (∃ x : Fin N, x.val < i ∧ off x ∧ u.regs 610 = (label x).val ∧
      ∀ y : Fin N, y.val < i → off y → y.val ≤ x.val) ∨ (∀ x : Fin N, x.val < i → ¬ off x)
  let Inv (i : Nat) (u : State) := u.regs 611 = i ∧ u.regs 30 = N ∧ u.arrs = s.arrs ∧ Found i u
  have start : Inv 0 initial := ⟨rfl,order,rfl,.inr (fun _ h => (Nat.not_lt_zero _ h).elim)⟩
  have nFit : N < 2^w := by omega
  have one : 1 < 2^w := by omega
  have zero : 0 < 2^w := by omega
  have test (i : Nat) (_ : i ≤ N) (u : State) (h : Inv i u) :
      u.regs 611 = i ∧ (Expr.reg 30).eval w u = some N := ⟨h.1,by simp [h.2.1,nFit]⟩
  have step : ∀ i < N, ⦃Inv i⦄[w] rootStep
      ⦃fun t => Inv (i+1) (t.setReg 611 (i+1)) ∧ t.regs 611 = i⦄ ≤ fun _ => 7 := by
    rintro i hi u ⟨cursor,count,arrs,best⟩
    let x : Fin N := ⟨i,hi⟩
    obtain ⟨b,mark,hFit,active⟩ := marks x
    have ix : (Expr.reg 611).eval w u = some i := by simp [cursor,hi.trans nFit]
    have markRead : (Expr.read 602 (.reg 611)).eval w u = some b := eval_read ix (by rw [arrs]; exact mark) hFit
    have gate := (eval_op markRead (eval_const zero)).trans (binop_eq one)
    by_cases blank : b = 0
    · have live := active.mp blank
      let t := u.setReg 610 (label x).val
      have get := eval_read ix (by rw [arrs]; exact labels x live) ((label x).isLt.trans nFit)
      rw [ite_eq_left blank] at gate
      have run : Exec w rootStep u t 7 := .ite_true gate (by decide) (Exec.assign get)
      refine ⟨t,7,run,le_rfl,⟨rfl,count,arrs,.inl ⟨x,Nat.lt_succ_self i,live,rfl,?_⟩⟩,cursor⟩
      exact fun _ h _ => Nat.le_of_lt_succ h
    · have prior (y : Fin N) (h : y.val < i+1) (live : off y) : y.val < i := by
        apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h)
        intro eq
        have same : y = x := Fin.ext eq
        exact blank (active.mpr (same ▸ live))
      rw [ite_eq_right blank] at gate
      have run : Exec w rootStep u u 5 := .ite_false gate (Exec.skip u)
      refine ⟨u,5,run,by change (5 : Nat) ≤ 7; decide,⟨rfl,count,arrs,?_⟩,cursor⟩
      rcases best with ⟨y,seen,live,value,last⟩ | none
      · exact .inl ⟨y,by omega,live,value,fun z h offZ => last z (prior z h offZ) offZ⟩
      · exact .inr (fun y h live => none y (prior y h live) live)
  obtain ⟨t,k,loop,cost,_,_,arrs,best⟩ :=
    Triple.forUp_const Inv N 7 one nFit test step _ start
  have init : Exec w (.assign 611 (.const 0)) s initial 2 := exec_setc zero
  have run : Exec w findRoot s t (2+k) := init.seq loop
  rcases best with ⟨x,_,live,value,last⟩ | none
  · refine ⟨t,_,label x,run,?_,value,⟨x,live,rfl,fun y => last y y.isLt⟩,arrs,?_⟩
    · change k ≤ 3+N*14 at cost
      omega
    · intro r h610 h611
      apply run.regs_eq_of_not_mem_writtenRegs
      simp [findRoot, rootStep, forUp, h610, h611]
  · obtain ⟨x,live⟩ := offExists
    exact (none x x.isLt live).elim

private def leafFlag (left right : Fin m → Fin N) (root v : Fin N) : Bool :=
  decide (v ≠ root ∧ degreePrefix left right m v = 1)

def initialLeaves (left right : Fin m → Fin N) (root : Fin N) : List (Fin N) :=
  survivors (leafFlag left right root)

structure QueueAt (q : List (Fin N)) (s : State) : Prop where
  capacity : (s.arrs 612).length = N
  head : s.regs 618 = 0
  tail : s.regs 619 = q.length
  read : ∀ i : Fin q.length, (s.arrs 612)[i.val]? = some q[i.val].val

private def appendLeaf : Cmd := .seq (.write 612 (.reg 619) (.reg 613))
  (.assign 619 (.op .add (.reg 619) (.const 1)))

private def queueStep : Cmd := .ite (.op .eq (.reg 613) (.reg 610)) .skip
  (.ite (.op .eq (.read 610 (.reg 613)) (.const 1)) appendLeaf .skip)

private def initQueue : Cmd := .seq (.alloc 612 (.reg 30)) (.seq (.assign 618 (.const 0))
  (.seq (.assign 619 (.const 0)) (.seq (.assign 613 (.const 0)) (forUp 613 (.reg 30) queueStep))))

private theorem queue_step {left right : Fin m → Fin N} {root : Fin N}
    (v : Fin N) (fit : N+10 < 2^w) (rootReg : s.regs 610 = root.val) (cursor : s.regs 613 = v.val)
    (degree : (s.arrs 610)[v.val]? = some (degreePrefix left right m v))
    (degreeFit : degreePrefix left right m v < 2^w)
    (current : s.regs 619 = (survivingPrefix (leafFlag left right root) v.val).length)
    (prefixAt : PrefixAt s 612 N ((survivingPrefix (leafFlag left right root) v.val).map Fin.val)) :
    ∃ t time, Exec w queueStep s t time ∧ time ≤ 14 ∧
      t.regs 619 = (survivingPrefix (leafFlag left right root) (v.val+1)).length ∧
      PrefixAt t 612 N ((survivingPrefix (leafFlag left right root) (v.val+1)).map Fin.val) ∧
      (∀ a : Arr, a ≠ 612 → t.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 619 → t.regs r = s.regs r := by
  let keep := leafFlag left right root
  let q := survivingPrefix keep v.val
  have one : 1 < 2^w := by omega
  have nFit : N < 2^w := by omega
  have cur : (Expr.reg 613).eval w s = some v.val := by simp [cursor,v.isLt.trans nFit]
  have rootRead : (Expr.reg 610).eval w s = some root.val := by simp [rootReg,root.isLt.trans nFit]
  have isRoot := (eval_op cur rootRead).trans (binop_eq one)
  have d := eval_read cur degree degreeFit
  have isLeaf := (eval_op d (eval_const one)).trans (binop_eq one)
  have skip (no : leafFlag left right root v = false) {k : Nat} (run : Exec w queueStep s s k) (cost : k ≤ 14) :
      ∃ t time, Exec w queueStep s t time ∧ time ≤ 14 ∧
        t.regs 619 = (survivingPrefix keep (v.val+1)).length ∧
        PrefixAt t 612 N ((survivingPrefix keep (v.val+1)).map Fin.val) ∧
        (∀ a : Arr, a ≠ 612 → t.arrs a = s.arrs a) ∧ ∀ r : Reg, r ≠ 619 → t.regs r = s.regs r := by
    have same : survivingPrefix keep (v.val+1) = q := by simp [survivingPrefix_succ,keep,q,no]
    rw [same]
    exact ⟨s,k,run,cost,current,prefixAt,fun _ _ => rfl,fun _ _ => rfl⟩
  by_cases same : v = root
  · rw [ite_eq_left (congrArg Fin.val same)] at isRoot
    exact skip (by simp [leafFlag,same]) (.ite_true isRoot (by decide) (.skip s)) (by decide)
  rw [ite_eq_right (mt Fin.ext same)] at isRoot
  by_cases leaf : degreePrefix left right m v = 1
  · let a := s.writeArr 612 q.length v.val
    let t := a.setReg 619 (q.length+1)
    have limit : q.length ≤ v.val := survivingPrefix_length keep v.val
    have addr : (Expr.reg 619).eval w s = some q.length := by simp [current,q,keep,show q.length < 2^w by omega]
    have room : q.length < (s.arrs 612).length := by rw [prefixAt.1]; exact limit.trans_lt v.isLt
    have put : Exec w (.write 612 (.reg 619) (.reg 613)) s a 3 := .write addr cur room
    have inc : (Expr.op .add (.reg 619) (.const 1)).eval w a = some (q.length+1) :=
      (eval_op (show (Expr.reg 619).eval w a = some q.length from addr) (eval_const one)).trans (binop_add (by omega))
    have next : Exec w appendLeaf s t 7 := put.seq (.assign inc)
    rw [ite_eq_left leaf] at isLeaf
    have no : leafFlag left right root v = true := by simp [leafFlag,same,leaf]
    have suffix : survivingPrefix keep (v.val+1) = q ++ [v] := by simp [survivingPrefix_succ,keep,q,no]
    have prefixNew := prefixAt.write_end (show ((survivingPrefix keep v.val).map Fin.val).length < N by
      rw [List.length_map]; exact limit.trans_lt v.isLt) v.val
    rw [List.length_map] at prefixNew
    have prefT : PrefixAt t 612 N ((survivingPrefix keep (v.val+1)).map Fin.val) := by
      rw [suffix,List.map_append,List.map_singleton]
      exact prefixNew.of_arr_eq rfl
    refine ⟨t,14,.ite_false isRoot (.ite_true isLeaf (by decide) next),by decide,?_,prefT,?_,?_⟩
    · change q.length+1 = (survivingPrefix keep (v.val+1)).length
      rw [suffix,List.length_append,List.length_singleton]
    · intro j ne; exact State.writeArr_arrs_ne _ _ _ ne
    · intro r ne; exact State.setReg_regs_ne _ _ ne
  · rw [ite_eq_right leaf] at isLeaf
    exact skip (by simp [leafFlag,leaf]) (.ite_false isRoot (.ite_false isLeaf (.skip s))) (by decide)

private theorem ram_queue {left right : Fin m → Fin N} (root : Fin N) (order : s.regs 30 = N)
    (rootReg : s.regs 610 = root.val) (counts : Counts left right m s)
    (degreeFit : ∀ v : Fin N, degreePrefix left right m v < 2^w) (fit : N+10 < 2^w) :
    ∃ t time, Exec w initQueue s t time ∧ time ≤ 30*(N+1) ∧ QueueAt (initialLeaves left right root) t ∧
      (∀ j : Arr, j ≠ 612 → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ 613 → r ≠ 618 → r ≠ 619 → t.regs r = s.regs r := by
  let keep := leafFlag left right root
  let q := survivingPrefix keep
  let a := s.setArr 612 (List.replicate N 0)
  let b := a.setReg 618 0
  let c := b.setReg 619 0
  let initial := c.setReg 613 0
  let Inv (i : Nat) (u : State) : Prop :=
    u.regs 613 = i ∧ u.regs 618 = 0 ∧ u.regs 619 = (q i).length ∧ PrefixAt u 612 N ((q i).map Fin.val) ∧
      (∀ j : Arr, j ≠ 612 → u.arrs j = s.arrs j) ∧
      (∀ r : Reg, r ≠ 613 → r ≠ 618 → r ≠ 619 → u.regs r = s.regs r)
  have boot : Inv 0 initial := by
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simp [initial,c,q,survivingPrefix]
    · simp [PrefixAt,initial,c,b,a,q,survivingPrefix]
    · intro j ne; simp [initial,c,b,a,ne]
    · intro r h₁ h₂ h₃; simp [initial,c,b,a,h₁,h₂,h₃]
  have nFit : N < 2^w := by omega
  have test (i : Nat) (_ : i ≤ N) (u : State) (h : Inv i u) :
      u.regs 613 = i ∧ (Expr.reg 30).eval w u = some N := by
    exact ⟨h.1,by simp [(h.2.2.2.2.2 30 (by decide) (by decide) (by decide)).trans order,nFit]⟩
  have step : ∀ i < N, ⦃Inv i⦄[w] queueStep
      ⦃fun t => Inv (i+1) (t.setReg 613 (i+1)) ∧ t.regs 613 = i⦄ ≤ fun _ => 14 := by
    rintro i hi u ⟨cursor,head,count,words,arrs,regs⟩
    let v : Fin N := ⟨i,hi⟩
    have read : (u.arrs 610)[i]? = some (degreePrefix left right m v) := by
      rw [arrs 610 (by decide)]; exact counts.degree v
    obtain ⟨t,k,run,time,tail,stored,arr,reg⟩ := queue_step v fit
      ((regs 610 (by decide) (by decide) (by decide)).trans rootReg) cursor
      read (degreeFit v) count words
    refine ⟨t,k,run,time,⟨rfl,?_,?_,stored.of_arr_eq rfl,?_,?_⟩,?_⟩
    · simpa using (reg 618 (by decide)).trans head
    · simpa using tail
    · intro j ne; exact (arr j ne).trans (arrs j ne)
    · intro r h₁ h₂ h₃
      exact (State.setReg_regs_ne _ _ h₁).trans ((reg r h₃).trans (regs r h₁ h₂ h₃))
    · exact (reg 613 (by decide)).trans cursor
  obtain ⟨t,k,loop,time,_,head,tail,stored,arrs,regs⟩ :=
    Triple.forUp_const Inv N 14 (by omega) nFit test step _ boot
  have orderRead : (Expr.reg 30).eval w s = some N := by simp [order,nFit]
  have alloc : Exec w (.alloc 612 (.reg 30)) s a (1+N) := .alloc orderRead
  have zero : 0 < 2^w := by omega
  have setHead : Exec w (.assign 618 (.const 0)) a b 2 := exec_setc zero
  have setTail : Exec w (.assign 619 (.const 0)) b c 2 := exec_setc zero
  have setIndex : Exec w (.assign 613 (.const 0)) c initial 2 := exec_setc zero
  have full : q N = initialLeaves left right root := by
    simp [q,keep,survivingPrefix,initialLeaves,survivors,List.take_of_length_le]
  rw [full] at tail stored
  refine ⟨t,_,alloc.seq (setHead.seq (setTail.seq (setIndex.seq loop))),?_,
    ⟨stored.1,head,tail,?_⟩,arrs,regs⟩
  · change k ≤ 3+N*21 at time
    omega
  · intro j
    have read := stored.getElem? (show j.val < ((initialLeaves left right root).map Fin.val).length by simp)
    simpa only [List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some] using read

def peelInit : Cmd := .seq findRoot (.seq countIncidences initQueue)

theorem ram_peel_init (left right : Fin m → Fin N) (label : Fin N → Fin N) (off : Fin N → Prop)
    (order : s.regs 30 = N) (count : s.regs 600 = m)
    (edgeData : ∀ i : Fin m, (s.arrs 604)[i.val]? = some (left i).val ∧ (s.arrs 605)[i.val]? = some (right i).val)
    (distinct : ∀ i, left i ≠ right i)
    (marks : ∀ x : Fin N, ∃ b, (s.arrs 602)[x.val]? = some b ∧ b < 2^w ∧ (b = 0 ↔ off x))
    (labels : ∀ x : Fin N, off x → (s.arrs 603)[x.val]? = some (label x).val)
    (offExists : ∃ x : Fin N, off x) (fit : N+(m+1)^2+100 < 2^w) :
    ∃ t time root, Exec w peelInit s t time ∧ time ≤ 100*(N+m+1) ∧ t.regs 610 = root.val ∧
      RootChoice off label root ∧ Counts left right m t ∧ QueueAt (initialLeaves left right root) t ∧
      (∀ a : Arr, a ≠ 610 → a ≠ 611 → a ≠ 612 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, (r < 610 ∨ 619 < r) → t.regs r = s.regs r := by
  have width : N+10 < 2^w := by omega
  obtain ⟨a,k,root,runRoot,timeRoot,rootReg,choice,arrsA,regsA⟩ :=
    ram_find_root label off order marks labels offExists width
  have orderA := (regsA 30 (by decide) (by decide)).trans order
  have countA := (regsA 600 (by decide) (by decide)).trans count
  obtain ⟨b,j,runCounts,timeCounts,counts,arrsB,regsB⟩ := ram_count_incidence left right orderA countA
    (fun i => by rw [arrsA]; exact edgeData i) distinct fit
  have orderB := (regsB 30 (by decide)).trans orderA
  have rootB := (regsB 610 (by decide)).trans rootReg
  have squareLe : m ≤ (m+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have degreeFit (v : Fin N) : degreePrefix left right m v < 2^w := by
    have := degreePrefix_bound left right m v
    omega
  obtain ⟨t,p,runQueue,timeQueue,queue,arrsT,regsT⟩ := ram_queue root orderB rootB counts degreeFit width
  refine ⟨t,_,root,runRoot.seq (runCounts.seq runQueue),by omega,
    (regsT 610 (by decide) (by decide) (by decide)).trans rootB,choice,?_,queue,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · rw [arrsT 610 (by decide)]; exact counts.degreeLength
    · rw [arrsT 611 (by decide)]; exact counts.weightLength
    · intro v; rw [arrsT 610 (by decide)]; exact counts.degree v
    · intro v; rw [arrsT 611 (by decide)]; exact counts.weight v
  · intro a' h₁ h₂ h₃
    exact (arrsT a' h₃).trans ((arrsB a' h₁ h₂).trans (congrFun arrsA a'))
  · intro r h
    have outside (a : Reg) (lo : 610 ≤ a) (hi : a ≤ 619) : r ≠ a :=
      h.elim (fun l => (l.trans_le lo).ne) (fun u => (hi.trans_lt u).ne.symm)
    exact (regsT r (outside 613 (by decide) (by decide)) (outside 618 (by decide) (by decide))
      (outside 619 (by decide) (by decide))).trans ((regsB r (outside 612 (by decide) (by decide))).trans
        (regsA r (outside 610 (by decide) (by decide)) (outside 611 (by decide) (by decide))))

end DFlat.Ram.Peel
