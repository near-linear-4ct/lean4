import RamCycleUnpackPacket

/-! Mark the old vertices that occur on each decoded ring. Disjointness
of the ring boundaries is the invariant that prevents a later overwrite. -/

namespace DFlat.Ram.CycleUnpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane Plane.Rotation

variable {n e f w : ℕ} {G : Rotation n e f} {s : State}
variable {ds : List (List (Plane.Dart e))}

structure Rings (G : Rotation n e f) (ds : List (List (Plane.Dart e))) (s : State) : Prop where
  count : s.regs 600 = ds.length
  lengths : ∀ i : Fin ds.length, (s.arrs 600)[i.val]? = some (ds.get i).length
  darts : ∀ (i : Fin ds.length) (j : Fin (ds.get i).length),
    (s.arrs 601)[5*i.val+j.val]? = some (idx ((ds.get i).get j))

structure Tables (G : Rotation n e f) (ds : List (List (Plane.Dart e))) (s : State) : Prop
    extends Rings G ds s where
  memberCapacity : (s.arrs 602).length = n+1
  member : ∀ (i : Fin ds.length) (x : Fin (n+1)),
    (s.arrs 602)[x.val]? = some (i.val+1) ↔ x ∈ (ds.get i).map G.tail
  outside : ∀ x : Fin (n+1), (∀ i : Fin ds.length, x ∉ (ds.get i).map G.tail) →
    (s.arrs 602)[x.val]? = some 0

private def dartAddress : Expr :=
  .op .add (.op .mul (.const 5) (.reg 601)) (.reg 603)
private def oldEdge : Expr := .op .div (.reg 604) (.const 2)
private def oldBit : Expr := .op .mod (.reg 604) (.const 2)
private def ringNumber : Expr := .op .add (.reg 601) (.const 1)
private def paintDart : Cmd :=
  .seq (.assign 604 (.read 601 dartAddress))
    (.ite oldBit (.write 602 (.read 37 oldEdge) ringNumber)
      (.write 602 (.read 36 oldEdge) ringNumber))
private def paintRing : Cmd :=
  .seq (.assign 603 (.const 0)) (forUp 603 (.read 600 (.reg 601)) paintDart)

def markMembers : Cmd :=
  .seq (.alloc 602 (.reg 30))
    (.seq (.assign 601 (.const 0)) (forUp 601 (.reg 600) paintRing))

private theorem regRead {r x : ℕ} (h : s.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w s = some x := by simp [h,fit]

private theorem paint_dart (a : Plane.Dart e) {i j : ℕ}
    (ix : s.regs 601 = i) (pos : s.regs 603 = j)
    (len : (s.arrs 602).length = n+1)
    (read : (s.arrs 601)[5*i+j]? = some (idx a)) (ends : Endpoints s G)
    (fit : 5*i+j+2*e+n+10 < 2^w) :
    Exec w paintDart s ((s.setReg 604 (idx a)).writeArr 602 (G.tail a).val (i+1)) 18 := by
  let u := s.setReg 604 (idx a)
  have ri := regRead ix (show i < 2^w by omega)
  have rj := regRead pos (show j < 2^w by omega)
  have off := (eval_op (bop := .mul) (eval_const (show 5 < 2^w by omega)) ri).trans
    (checkWord_of_lt (show 5*i < 2^w by omega))
  have idxRead := (eval_op (bop := .add) off rj).trans (binop_add (show 5*i+j < 2^w by omega))
  have dartFit : idx a < 2^w := (Add.bound a).trans (by omega)
  have get := eval_read idxRead read dartFit
  have code : (Expr.reg 604).eval w u = some (idx a) := by simp [u,dartFit]
  have two := eval_const (s := u) (show 2 < 2^w by omega)
  have edge : oldEdge.eval w u = some a.1.val := by
    rw [oldEdge, eval_op code two]
    simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^w by omega]
  have bit : oldBit.eval w u = some a.2.toNat := by
    rw [oldBit, eval_op code two]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,(Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)]
  have atI : (Expr.reg 601).eval w u = some i := ri
  have number := (eval_op (bop := .add) atI (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (show i+1 < 2^w by omega))
  have tail (b : Bool) (hb : a.2 = b) :
      (Expr.read (if b then 37 else 36) oldEdge).eval w u = some (G.tail a).val :=
    eval_read edge (by simpa [hb,u] using ends.2 a) ((G.tail a).isLt.trans (by omega))
  have valid : (G.tail a).val < (u.arrs 602).length := len.symm ▸ (G.tail a).isLt
  cases sign : a.2 with
  | false =>
    rw [sign] at bit
    exact (Exec.assign get).seq (Exec.ite_false bit (Exec.write (tail false sign) number valid))
  | true =>
    rw [sign] at bit
    exact (Exec.assign get).seq (Exec.ite_true bit (by decide) (Exec.write (tail true sign) number valid))

private theorem paint_ring (l : List (Plane.Dart e)) (i : ℕ) (short : l.length ≤ 5)
    (index : s.regs 601 = i) (length : (s.arrs 600)[i]? = some l.length)
    (cells : ∀ j (hj : j < l.length), (s.arrs 601)[5*i+j]? = some (idx l[j]))
    (len : (s.arrs 602).length = n+1) (ends : Endpoints s G) (fit : 5*i+2*e+n+20 < 2^w) :
    ∃ t time, Exec w paintRing s t time ∧ time ≤ 136 ∧
      (t.arrs 602).length = n+1 ∧
      (∀ x : Fin (n+1), (t.arrs 602)[x.val]? =
        if x ∈ l.map G.tail then some (i+1) else (s.arrs 602)[x.val]?) ∧
      (∀ j, j ≠ 602 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 603 → j ≠ 604 → t.regs j = s.regs j := by
  let init := s.setReg 603 0
  let I (k : ℕ) (u : State) :=
    u.regs 603 = k ∧ u.regs 601 = i ∧ (u.arrs 602).length = n+1 ∧ Endpoints u G ∧
      u.arrs 600 = s.arrs 600 ∧ u.arrs 601 = s.arrs 601 ∧
      ∀ x : Fin (n+1), (u.arrs 602)[x.val]? =
        if x ∈ (l.take k).map G.tail then some (i+1) else (s.arrs 602)[x.val]?
  have start : I 0 init := by
    refine ⟨by simp [init], by simpa [init] using index, len, ?_, rfl, rfl, by simp [init]⟩
    exact ⟨by simpa [init] using ends.1, ends.2⟩
  have fitI : i < 2^w := by omega
  have fitL : l.length < 2^w := by omega
  have test (k : ℕ) (_ : k ≤ l.length) (u : State) (h : I k u) :
      u.regs 603 = k ∧ (Expr.read 600 (.reg 601)).eval w u = some l.length :=
    ⟨h.1, eval_read (regRead h.2.1 fitI) (by rw [h.2.2.2.2.1]; exact length) fitL⟩
  have step : ∀ k < l.length, ⦃I k⦄[w] paintDart
      ⦃fun t => I (k+1) (t.setReg 603 (k+1)) ∧ t.regs 603 = k⦄ ≤ fun _ => 18 := by
    rintro k hk u ⟨cursor, idxI, size, endsU, a600, a601, mark⟩
    let a := l[k]
    have run := paint_dart (w := w) a idxI cursor size (by rw [a601]; exact cells k hk) endsU (by omega)
    let t := (u.setReg 604 (idx a)).writeArr 602 (G.tail a).val (i+1)
    refine ⟨t, 18, run, le_rfl, ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [t] using idxI
    · simpa [t] using size
    · refine ⟨by simpa [t] using endsU.1, ?_⟩
      rintro ⟨j,b⟩
      cases b
      · simpa [t] using endsU.2 (j,false)
      · simpa [t] using endsU.2 (j,true)
    · simpa [t] using a600
    · simpa [t] using a601
    · intro x
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons, List.map_nil]
      simp only [t,State.setReg_arrs,State.writeArr_arrs_self]
      by_cases eq : G.tail a = x
      · subst x
        rw [List.getElem?_set_self (size.symm ▸ (G.tail a).isLt)]
        simp [a]
      · rw [List.getElem?_set_ne (fun he => eq (Fin.ext he)), mark]
        simp only [List.mem_append, List.mem_singleton,
          show x ≠ G.tail l[k] from fun h => eq h.symm, or_false]
    · simpa [t] using cursor
  obtain ⟨t,k,loop,cost,_,_,size,_,_,_,result⟩ :=
    Triple.forUp_const I l.length 18 (by omega) fitL test step _ start
  have boot : Exec w (.assign 603 (.const 0)) s init 2 := exec_setc (by omega)
  have run : Exec w paintRing s t (2+k) := boot.seq loop
  change k ≤ 4+l.length*26 at cost
  refine ⟨t,_,run,by omega,size,?_,?_,?_⟩
  · simpa using result
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [paintRing,paintDart,forUp,ne]
  · intro j h₁ h₂
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [paintRing,paintDart,forUp,h₁,h₂]

private theorem ring_disjoint (apart : Laminar.Apart G ds) {i j : Fin ds.length} (ne : i ≠ j)
    {x : Fin (n+1)} (left : x ∈ (ds.get i).map G.tail) (right : x ∈ (ds.get j).map G.tail) :
    False := by
  rcases Nat.lt_or_gt_of_ne (fun eq => ne (Fin.ext eq)) with lt | gt
  · exact (List.pairwise_iff_getElem.mp apart _ _ i.isLt j.isLt lt _ _ left right).1 rfl
  · exact (List.pairwise_iff_getElem.mp apart _ _ j.isLt i.isLt gt _ _ right left).1 rfl

theorem cycle_count_le (obs : ∀ l ∈ ds, G.Obstructing l) (apart : Laminar.Apart G ds) :
    ds.length ≤ n+1 := by
  have ne (i : Fin ds.length) : ds.get i ≠ [] := by
    obtain ⟨a,ha⟩ := (obs _ (ds.get_mem i)).1.nonempty
    exact fun eq => by rw [eq] at ha; exact List.not_mem_nil ha
  let first (i : Fin ds.length) := G.tail ((ds.get i).head (ne i))
  have mem (i : Fin ds.length) : first i ∈ (ds.get i).map G.tail :=
    List.mem_map_of_mem (List.head_mem (ne i))
  have inj : Function.Injective first := by
    intro i j eq
    by_contra different
    exact ring_disjoint apart different (mem i) (eq.symm ▸ mem j)
  simpa using Fintype.card_le_of_injective first inj

theorem mark_members (rings : Rings G ds s) (short : ∀ l ∈ ds, l.length ≤ 5)
    (apart : Laminar.Apart G ds) (ends : Endpoints s G) (order : s.regs 30 = n+1)
    (fit : 5*ds.length+2*e+n+30 < 2^w) :
    ∃ t time, Exec w markMembers s t time ∧ time ≤ n+1+143*ds.length+6 ∧
      Tables G ds t ∧ (∀ j, j ≠ 602 → t.arrs j = s.arrs j) ∧
      ∀ j, j ≠ 601 → j ≠ 603 → j ≠ 604 → t.regs j = s.regs j := by
  let I (k : ℕ) (u : State) :=
    u.regs 601 = k ∧ u.regs 600 = ds.length ∧ (u.arrs 602).length = n+1 ∧ Endpoints u G ∧
    u.arrs 600 = s.arrs 600 ∧ u.arrs 601 = s.arrs 601 ∧
    (∀ (i : Fin ds.length), i.val < k → ∀ x : Fin (n+1),
      (u.arrs 602)[x.val]? = some (i.val+1) ↔ x ∈ (ds.get i).map G.tail) ∧
    (∀ x : Fin (n+1), (∀ i : Fin ds.length, i.val < k → x ∉ (ds.get i).map G.tail) →
      (u.arrs 602)[x.val]? = some 0) ∧
    ∀ x : Fin (n+1), ∃ v ≤ k, (u.arrs 602)[x.val]? = some v
  let a := s.setArr 602 (List.replicate (n+1) 0)
  let init := a.setReg 601 0
  have start : I 0 init := by
    refine ⟨by simp [init], rings.count, by simp [init,a], ?_, ?_, ?_, by simp, ?_, ?_⟩
    · refine ⟨ends.1, ?_⟩
      rintro ⟨j,b⟩
      cases b
      · simpa [init,a] using ends.2 (j,false)
      · simpa [init,a] using ends.2 (j,true)
    · simp [init,a]
    · simp [init,a]
    · intro x _
      simp [init,a,x.isLt]
    · intro x
      exact ⟨0, le_rfl, by simp [init,a,x.isLt]⟩
  have fitL : ds.length < 2^w := by omega
  have test (k : ℕ) (_ : k ≤ ds.length) (u : State) (h : I k u) :
      u.regs 601 = k ∧ (Expr.reg 600).eval w u = some ds.length :=
    ⟨h.1, regRead h.2.1 fitL⟩
  have body : ∀ k < ds.length, ⦃I k⦄[w] paintRing
      ⦃fun t => I (k+1) (t.setReg 601 (k+1)) ∧ t.regs 601 = k⦄ ≤ fun _ => 136 := by
    rintro k hk u ⟨cursor,count,len,endsU,a600,a601,member,off,number⟩
    let i : Fin ds.length := ⟨k,hk⟩
    have readSize : (u.arrs 600)[k]? = some (ds.get i).length := by rw [a600]; exact rings.lengths i
    have readDart (j : ℕ) (hj : j < (ds.get i).length) :
        (u.arrs 601)[5*k+j]? = some (idx (ds.get i)[j]) := by
      rw [a601]
      exact rings.darts i ⟨j,hj⟩
    obtain ⟨t,time,run,cost,size,marks,arrs,regs⟩ :=
      paint_ring (w := w) (ds.get i) k (short _ (ds.get_mem i)) cursor readSize readDart len endsU (by omega)
    refine ⟨t,time,run,cost,⟨by simp, ?_,size,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa using (regs 600 (by decide) (by decide)).trans count
    · refine ⟨?_,?_⟩
      · simpa using (regs 37 (by decide) (by decide)).trans endsU.1
      · rintro ⟨j,b⟩
        cases b
        · change (t.arrs 36)[j.val]? = _
          rw [arrs 36 (by decide)]
          exact endsU.2 (j,false)
        · change (t.arrs 37)[j.val]? = _
          rw [arrs 37 (by decide)]
          exact endsU.2 (j,true)
    · exact (arrs 600 (by decide)).trans a600
    · exact (arrs 601 (by decide)).trans a601
    · intro j hj x
      rw [State.setReg_arrs, marks x]
      by_cases eq : j = i
      · subst j
        by_cases yes : x ∈ (ds.get i).map G.tail
        · rw [ite_eq_left yes]
          exact ⟨fun _ => yes, fun _ => rfl⟩
        · obtain ⟨v, bound, read⟩ := number x
          rw [ite_eq_right yes, read]
          exact ⟨fun eq => False.elim (by have := Option.some.inj eq; dsimp [i] at this; omega),
            fun hx => False.elim (yes hx)⟩
      · have before : j.val < k := by
          have diff : j.val ≠ k := fun same => eq (Fin.ext same)
          omega
        by_cases yes : x ∈ (ds.get i).map G.tail
        · have no : x ∉ (ds.get j).map G.tail := fun hx => ring_disjoint apart eq hx yes
          rw [ite_eq_left yes]
          exact ⟨fun eq => False.elim (by have := Option.some.inj eq; omega),
            fun hx => False.elim (no hx)⟩
        · rw [ite_eq_right yes]
          exact member j before x
    · intro x miss
      rw [State.setReg_arrs, marks x, ite_eq_right (miss i (by simp [i]))]
      exact off x (fun j hj => miss j (hj.trans (Nat.lt_succ_self _)))
    · intro x
      rw [State.setReg_arrs, marks x]
      split
      · exact ⟨k+1,le_rfl,rfl⟩
      · obtain ⟨v, bound, read⟩ := number x
        exact ⟨v,bound.trans (Nat.le_succ _),read⟩
    · exact (regs 601 (by decide) (by decide)).trans cursor
  obtain ⟨t,k,loop,cost,_,count,size,_,a600,a601,member,off,_⟩ :=
    Triple.forUp_const I ds.length 136 (by omega) fitL test body _ start
  have alloc : Exec w (.alloc 602 (.reg 30)) s a (1+(n+1)) :=
    .alloc (regRead order (by omega))
  have boot : Exec w (.assign 601 (.const 0)) a init 2 := exec_setc (by omega)
  have run : Exec w markMembers s t (1+(n+1)+(2+k)) := alloc.seq (boot.seq loop)
  change k ≤ 3+ds.length*143 at cost
  refine ⟨t,_,run,by omega,⟨⟨count,?_,?_⟩,size,?_,?_⟩,?_,?_⟩
  · intro i
    rw [a600]; exact rings.lengths i
  · intro i j
    rw [a601]; exact rings.darts i j
  · intro i
    exact member i i.isLt
  · intro x h
    exact off x (fun i _ => h i)
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [markMembers,paintRing,paintDart,forUp,ne]
  · intro j h₁ h₂ h₃
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [markMembers,paintRing,paintDart,forUp,h₁,h₂,h₃]

end DFlat.Ram.CycleUnpack
