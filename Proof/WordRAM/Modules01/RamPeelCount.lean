import RamTreeEdges

/-! Count incident edges and sum their one-based IDs in a single edge scan. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {N m : Nat}

def incidentPrefix (left right : Fin m → Fin N) (k : Nat) (v : Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val < k ∧ (left i = v ∨ right i = v)

def degreePrefix (left right : Fin m → Fin N) (k : Nat) (v : Fin N) : Nat :=
  (incidentPrefix left right k v).card

def weightPrefix (left right : Fin m → Fin N) (k : Nat) (v : Fin N) : Nat :=
  ∑ i ∈ incidentPrefix left right k v, (i.val+1)

structure Counts (left right : Fin m → Fin N) (k : Nat) (s : State) : Prop where
  degreeLength : (s.arrs 610).length = N
  weightLength : (s.arrs 611).length = N
  degree : ∀ v : Fin N, (s.arrs 610)[v.val]? = some (degreePrefix left right k v)
  weight : ∀ v : Fin N, (s.arrs 611)[v.val]? = some (weightPrefix left right k v)

private def bump (values : Fin N → Nat) (v : Fin N) (delta : Nat) (x : Fin N) : Nat :=
  values x + if v = x then delta else 0

private theorem incident_succ (left right : Fin m → Fin N) (i : Fin m) (v : Fin N) :
    incidentPrefix left right (i.val+1) v = if left i = v ∨ right i = v then
      insert i (incidentPrefix left right i.val v) else incidentPrefix left right i.val v := by
  ext j
  by_cases eq : j = i
  · subst j
    by_cases hit : left i = v ∨ right i = v <;> simp [incidentPrefix,hit]
  · have lt : j ≤ i ↔ j < i := ⟨fun h => lt_of_le_of_ne h eq,le_of_lt⟩
    by_cases hit : left i = v ∨ right i = v <;> simp [incidentPrefix,hit,eq,lt]

private theorem totals_succ (left right : Fin m → Fin N) (i : Fin m) (different : left i ≠ right i)
    (v : Fin N) :
    degreePrefix left right (i.val+1) v = bump (bump (degreePrefix left right i.val) (left i) 1) (right i) 1 v ∧
    weightPrefix left right (i.val+1) v =
      bump (bump (weightPrefix left right i.val) (left i) (i.val+1)) (right i) (i.val+1) v := by
  have fresh : i ∉ incidentPrefix left right i.val v := by simp [incidentPrefix]
  unfold degreePrefix weightPrefix
  rw [incident_succ]
  by_cases l : left i = v <;> by_cases r : right i = v
  · exact (different (l.trans r.symm)).elim
  · simp [l,r,bump,fresh,Finset.sum_insert,Nat.add_comm]
  · simp [l,r,bump,fresh,Finset.sum_insert,Nat.add_comm]
  · simp [l,r,bump]

theorem degreePrefix_bound (left right : Fin m → Fin N) (k : Nat) (v : Fin N) :
    degreePrefix left right k v ≤ m := by
  simpa [degreePrefix, incidentPrefix] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => i.val < k ∧ (left i = v ∨ right i = v)))

private theorem weight_bound (left right : Fin m → Fin N) (k : Nat) (v : Fin N) :
    weightPrefix left right k v ≤ m*m := by
  unfold weightPrefix
  calc
    _ ≤ ∑ _ ∈ incidentPrefix left right k v, m := Finset.sum_le_sum fun i _ => i.isLt
    _ = degreePrefix left right k v * m := by simp [Finset.sum_const, degreePrefix]
    _ ≤ _ := Nat.mul_le_mul_right _ (degreePrefix_bound left right k v)

private def endpointWord (input : Arr) : Expr := .read input (.reg 612)
private def serialWord : Expr := .op .add (.reg 612) (.const 1)

private def addIncidence (input : Arr) : Cmd :=
  .seq (.write 610 (endpointWord input) (.op .add (.read 610 (endpointWord input)) (.const 1)))
    (.write 611 (endpointWord input) (.op .add (.read 611 (endpointWord input)) serialWord))

private def countStep : Cmd := .seq (addIncidence 604) (addIncidence 605)

def countIncidences : Cmd :=
  .seq (.alloc 610 (.reg 30)) (.seq (.alloc 611 (.reg 30))
    (.seq (.assign 612 (.const 0)) (forUp 612 (.reg 600) countStep)))

private theorem read_bump {data : List Nat} {values : Fin N → Nat} (v : Fin N) (delta : Nat)
    (read : ∀ x : Fin N, data[x.val]? = some (values x)) :
    ∀ x : Fin N, (data.set v.val (values v+delta))[x.val]? = some (bump values v delta x) := by
  intro x
  by_cases same : v = x
  · subst x
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp (read v)).choose]
    simp [bump]
  · rw [List.getElem?_set_ne (fun h => same (Fin.ext h)), read]
    simp [bump,same]

private theorem incidence_write {w : Nat} {s : State} {input : Arr} {i : Fin m} {v : Fin N}
    {d a : Nat} (other : input ≠ 610) (cursor : s.regs 612 = i.val)
    (data : (s.arrs input)[i.val]? = some v.val)
    (degree : (s.arrs 610)[v.val]? = some d) (weight : (s.arrs 611)[v.val]? = some a)
    (ifit : i.val+1 < 2^w) (vfit : v.val < 2^w) (dfit : d+1 < 2^w) (afit : a+(i.val+1) < 2^w)
    (one : 1 < 2^w) :
    Exec w (addIncidence input) s ((s.writeArr 610 v.val (d+1)).writeArr 611 v.val (a+(i.val+1))) 18 := by
  let u := s.writeArr 610 v.val (d+1)
  have atI : (Expr.reg 612).eval w s = some i.val := by simp [cursor,show i.val < 2^w by omega]
  have addr : (endpointWord input).eval w s = some v.val := eval_read atI data vfit
  have dRead := eval_read addr degree (show d < 2^w by omega)
  have dInc := (eval_op dRead (eval_const one)).trans (binop_add dfit)
  have putD : Exec w (.write 610 (endpointWord input) (.op .add (.read 610 (endpointWord input)) (.const 1)))
      s u 8 := .write addr dInc (List.getElem?_eq_some_iff.mp degree).choose
  have dataU : (u.arrs input)[i.val]? = some v.val := by simpa [u,other] using data
  have addrU : (endpointWord input).eval w u = some v.val := eval_read atI dataU vfit
  have weightU : (u.arrs 611)[v.val]? = some a := by simpa [u] using weight
  have readA := eval_read addrU weightU (show a < 2^w by omega)
  have serial : serialWord.eval w u = some (i.val+1) := (eval_op atI (eval_const one)).trans (binop_add ifit)
  have addA := (eval_op readA serial).trans (binop_add afit)
  exact putD.seq (.write addrU addA (List.getElem?_eq_some_iff.mp weightU).choose)

private theorem count_progress {w : Nat} {s : State} {left right : Fin m → Fin N} (i : Fin m)
    (different : left i ≠ right i) (width : N+(m+1)^2+100 < 2^w) (cursor : s.regs 612 = i.val)
    (leftAt : (s.arrs 604)[i.val]? = some (left i).val) (rightAt : (s.arrs 605)[i.val]? = some (right i).val)
    (counts : Counts left right i.val s) :
    ∃ t, Exec w countStep s t 36 ∧ Counts left right (i.val+1) t ∧
      (∀ a : Arr, a ≠ 610 → a ≠ 611 → t.arrs a = s.arrs a) ∧ t.regs = s.regs := by
  let d := degreePrefix left right i.val
  let wgt := weightPrefix left right i.val
  let x := left i
  let y := right i
  let a := (s.writeArr 610 x.val (d x+1)).writeArr 611 x.val (wgt x+(i.val+1))
  let t := (a.writeArr 610 y.val (d y+1)).writeArr 611 y.val (wgt y+(i.val+1))
  have limit : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have sumLimit : m*m+m ≤ (m+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have iLe : i.val+1 ≤ m := i.isLt
  have ifit : i.val+1 < 2^w := by omega
  have vfit (v : Fin N) : v.val < 2^w := by have := v.isLt; omega
  have dfit (v : Fin N) : d v+1 < 2^w := by
    have h : d v ≤ m := degreePrefix_bound left right i.val v
    omega
  have afit (v : Fin N) : wgt v+(i.val+1) < 2^w := by
    have h : wgt v ≤ m*m := weight_bound left right i.val v
    omega
  have one : 1 < 2^w := by omega
  have first : Exec w (addIncidence 604) s a 18 :=
    incidence_write (by decide) cursor leftAt (counts.degree x) (counts.weight x) ifit (vfit x) (dfit x) (afit x) one
  have firstDegree : ∀ v : Fin N, (a.arrs 610)[v.val]? = some (bump d x 1 v) := by
    simpa [a] using read_bump x 1 counts.degree
  have firstWeight : ∀ v : Fin N, (a.arrs 611)[v.val]? = some (bump wgt x (i.val+1) v) := by
    simpa [a] using read_bump x (i.val+1) counts.weight
  have degreeY : (a.arrs 610)[y.val]? = some (d y) := by simpa [bump,x,y,different] using firstDegree y
  have weightY : (a.arrs 611)[y.val]? = some (wgt y) := by simpa [bump,x,y,different] using firstWeight y
  have second : Exec w (addIncidence 605) a t 18 :=
    incidence_write (by decide) cursor (by simpa [a] using rightAt) degreeY weightY ifit (vfit y) (dfit y) (afit y) one
  have nextDegree : ∀ v : Fin N, (t.arrs 610)[v.val]? = some (bump (bump d x 1) y 1 v) := by
    simpa [t,bump,x,y,different] using read_bump y 1 firstDegree
  have nextWeight : ∀ v : Fin N, (t.arrs 611)[v.val]? = some (bump (bump wgt x (i.val+1)) y (i.val+1) v) := by
    simpa [t,bump,x,y,different] using read_bump y (i.val+1) firstWeight
  refine ⟨t,first.seq second,⟨?_,?_,?_,?_⟩,?_,rfl⟩
  · simp [t,a,counts.degreeLength]
  · simp [t,a,counts.weightLength]
  · intro v
    rw [(totals_succ left right i different v).1]
    exact nextDegree v
  · intro v
    rw [(totals_succ left right i different v).2]
    exact nextWeight v
  · intro aId neD neA
    simp [t,a,neD,neA]

theorem ram_count_incidence {w : Nat} {s : State} (left right : Fin m → Fin N)
    (order : s.regs 30 = N) (count : s.regs 600 = m)
    (edgeData : ∀ i : Fin m, (s.arrs 604)[i.val]? = some (left i).val ∧ (s.arrs 605)[i.val]? = some (right i).val)
    (distinct : ∀ i, left i ≠ right i) (fit : N+(m+1)^2+100 < 2^w) :
    ∃ t time, Exec w countIncidences s t time ∧ time ≤ 45*(N+m+1) ∧ Counts left right m t ∧
      (∀ a : Arr, a ≠ 610 → a ≠ 611 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 612 → t.regs r = s.regs r := by
  let a := s.setArr 610 (List.replicate N 0)
  let b := a.setArr 611 (List.replicate N 0)
  let initial := b.setReg 612 0
  let Inv (j : Nat) (u : State) : Prop :=
    u.regs 612 = j ∧ Counts left right j u ∧
      (∀ a : Arr, a ≠ 610 → a ≠ 611 → u.arrs a = s.arrs a) ∧ (∀ r : Reg, r ≠ 612 → u.regs r = s.regs r)
  have start : Inv 0 initial := by
    refine ⟨rfl,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · simp [initial,b,a]
    · simp [initial,b,a]
    · intro v; simp [initial,b,a,degreePrefix,incidentPrefix,v.isLt]
    · intro v; simp [initial,b,a,weightPrefix,incidentPrefix,v.isLt]
    · intro j h₁ h₂; simp [initial,b,a,h₁,h₂]
    · intro j h; simp [initial,b,a,h]
  have large : m+1 ≤ (m+1)^2 := Nat.le_self_pow (by decide) _
  have mFit : m < 2^w := by omega
  have test (j : Nat) (_ : j ≤ m) (u : State) (h : Inv j u) :
      u.regs 612 = j ∧ (Expr.reg 600).eval w u = some m := by
    refine ⟨h.1,?_⟩
    simp [(h.2.2.2 600 (by decide)).trans count,mFit]
  have step : ∀ i < m, ⦃Inv i⦄[w] countStep
      ⦃fun t => Inv (i+1) (t.setReg 612 (i+1)) ∧ t.regs 612 = i⦄ ≤ fun _ => 36 := by
    rintro i hi u ⟨cursor,counts,arrs,regs⟩
    let j : Fin m := ⟨i,hi⟩
    have leftAt : (u.arrs 604)[i]? = some (left j).val := by
      rw [arrs 604 (by decide) (by decide)]; exact (edgeData j).1
    have rightAt : (u.arrs 605)[i]? = some (right j).val := by
      rw [arrs 605 (by decide) (by decide)]; exact (edgeData j).2
    obtain ⟨t,run,next,arr,reg⟩ := count_progress j (distinct j) fit cursor leftAt rightAt counts
    refine ⟨t,36,run,le_rfl,⟨rfl,⟨next.degreeLength,next.weightLength,next.degree,next.weight⟩,?_,?_⟩,?_⟩
    · intro a h₁ h₂; exact (arr a h₁ h₂).trans (arrs a h₁ h₂)
    · intro r h; rw [State.setReg_regs_ne _ _ h,reg]; exact regs r h
    · rw [reg]; exact cursor
  obtain ⟨t,k,loop,cost,_,tallied,arrs,regs⟩ :=
    Triple.forUp_const Inv m 36 (by omega) mFit test step _ start
  have size : (Expr.reg 30).eval w s = some N := by simp [order,show N < 2^w by omega]
  have allocD : Exec w (.alloc 610 (.reg 30)) s a (1+N) := .alloc size
  have allocA : Exec w (.alloc 611 (.reg 30)) a b (1+N) := .alloc size
  have select : Exec w (.assign 612 (.const 0)) b initial 2 := exec_setc (by omega)
  refine ⟨t,_,allocD.seq (allocA.seq (select.seq loop)),?_,tallied,arrs,regs⟩
  change k ≤ 3+m*43 at cost
  omega

end DFlat.Ram.Peel
