import RamPieceLookupForward

/-! Translate an original number into a piece-local one. The inverse
bucket word first decides whether simple subtraction suffices; otherwise
the search scans the at-most-five positions on the parent ring. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane

private def bucketCount (kind : LookupKind) : Expr := .read kind.counts (.reg 640)
private def intervalTest (kind : LookupKind) : Expr :=
  .op .mul (.op .le (.reg 644) (.reg 643))
    (.op .lt (.reg 643) (.op .add (.reg 644) (bucketCount kind)))
private def setParent : Cmd := .assign 645 (.op .sub (.read 628 (.reg 640)) (.const 1))
private def setBoundarySize : Cmd := .assign 648 (.read 600 (.reg 645))
private def boundaryTest (kind : LookupKind) : Cmd :=
  .ite (.op .eq (.reg 649) (.reg 641)) (.assign 642 (.op .add (bucketCount kind) (.reg 646))) .skip
private def boundaryStep (kind : LookupKind) : Cmd := .seq (readBoundary kind) (boundaryTest kind)
private def boundaryScan (kind : LookupKind) : Cmd :=
  .seq (.assign 646 (.const 0)) (forUp 646 (.reg 648) (boundaryStep kind))

def lookupInverse (kind : LookupKind) : Cmd :=
  .seq (.assign 643 (.read kind.inverse (.reg 641)))
    (.seq (.assign 644 (.read kind.starts (.reg 640)))
      (.ite (intervalTest kind) (.assign 642 (.op .sub (.reg 643) (.reg 644)))
        (.seq setParent (.seq setBoundarySize (boundaryScan kind)))))

variable {n e f : ℕ} {G : Rotation n e f} {kind : LookupKind}

/-- The physical inverse word either gives a slot of the current
bucket, or certifies that the short suffix must be searched. -/
def LookupView.InverseCase (v : LookupView kind G) (global localIndex pos : ℕ) : Prop :=
  (v.start ≤ pos ∧ pos < v.start+v.bucket.length ∧ localIndex = pos-v.start) ∨
    (¬ (v.start ≤ pos ∧ pos < v.start+v.bucket.length) ∧
      ∃ j : Fin v.boundary.length, kind.project G (v.boundary.get j) = global ∧
        localIndex = v.bucket.length+j.val)

private theorem scan_boundary (v : LookupView kind G) {s : State} (arrs : s.arrs = v.s.arrs)
    (componentAt : s.regs 640 = v.component.val) {global : ℕ} (query : s.regs 641 = global)
    (globalFit : global < 2^v.w) (ringAt : s.regs 645 = v.parentCode-1)
    (endAt : s.regs 648 = v.boundary.length) (matchAt : Fin v.boundary.length)
    (matchEq : kind.project G (v.boundary.get matchAt) = global)
    (nodup : (v.boundary.map (kind.project G)).Nodup) :
    ∃ t time, Exec v.w (boundaryScan kind) s t time ∧ time ≤ 171 ∧
      t.regs 642 = v.bucket.length+matchAt.val := by
  let I (j : ℕ) (u : State) :=
    u.regs 646 = j ∧ u.regs 648 = v.boundary.length ∧ u.regs 645 = v.parentCode-1 ∧
    u.regs 640 = v.component.val ∧ u.regs 641 = global ∧ u.arrs = v.s.arrs ∧
    (matchAt.val < j → u.regs 642 = v.bucket.length+matchAt.val)
  let init := s.setReg 646 0
  have width := v.fit
  have short := v.short
  have sizeFit : v.boundary.length < 2^v.w := by omega
  have one : 1 < 2^v.w := by omega
  have begin : I 0 init :=
    ⟨by simp [init], endAt, ringAt, componentAt, query, arrs, by simp⟩
  have test (j : ℕ) (_ : j ≤ v.boundary.length) (u : State) (h : I j u) :
      u.regs 646 = j ∧ (Expr.reg 648).eval v.w u = some v.boundary.length :=
    ⟨h.1,LookupEval.reg h.2.1 sizeFit⟩
  have step : ∀ j < v.boundary.length, ⦃I j⦄[v.w] boundaryStep kind
      ⦃fun t => I (j+1) (t.setReg 646 (j+1)) ∧ t.regs 646 = j⦄ ≤ fun _ => 26 := by
    rintro j hj u ⟨pos,last,ring,comp,query,data,found⟩
    obtain ⟨a,k,read,cost,value,arr,regs⟩ := read_boundary v data ring j pos hj
    have loc := (regs 646 (by decide) (by decide)).trans pos
    have endA := (regs 648 (by decide) (by decide)).trans last
    have ringA := (regs 645 (by decide) (by decide)).trans ring
    have compA := (regs 640 (by decide) (by decide)).trans comp
    have queryA := (regs 641 (by decide) (by decide)).trans query
    have dataA := arr.trans data
    have bound : kind.project G v.boundary[j] < 2^v.w := by
      cases kind
      · exact (G.tail v.boundary[j]).isLt.trans (by omega)
      · exact v.boundary[j].1.isLt.trans (by omega)
    have val := LookupEval.reg value bound
    have inWord := LookupEval.reg queryA globalFit
    have hit := (eval_op (bop := .eq) val inWord).trans (binop_eq one)
    by_cases eq : j = matchAt.val
    · have same : kind.project G v.boundary[j] = global := by
        simpa only [List.get_eq_getElem, ← eq] using matchEq
      rw [ite_eq_left same] at hit
      have keyRead := LookupEval.reg (w := v.w) compA (v.component.isLt.trans (by omega))
      have lenRead := eval_read keyRead
        (show (a.arrs kind.counts)[v.component.val]? = some v.bucket.length by rw [dataA]; exact v.count)
        (show v.bucket.length < 2^v.w by omega)
      have posRead := LookupEval.reg loc (show j < 2^v.w by omega)
      have out := LookupEval.add lenRead posRead (show v.bucket.length+j < 2^v.w by omega)
      let t := a.setReg 642 (v.bucket.length+j)
      have run : Exec v.w (boundaryStep kind) u t (k+8) :=
        read.seq (.ite_true hit (by decide) (.assign out))
      refine ⟨t,_,run,by change k+8 ≤ 26; omega,⟨by simp,?_ ,?_ ,?_ ,?_ ,dataA,?_⟩,?_⟩
      · simpa [t] using endA
      · simpa [t] using ringA
      · simpa [t] using compA
      · simpa [t] using queryA
      · intro _
        simp [t,eq]
      · simpa [t] using loc
    · have different : kind.project G v.boundary[j] ≠ global := by
        intro same
        have eqMap : (v.boundary.map (kind.project G))[j]'(by simpa using hj) =
            (v.boundary.map (kind.project G))[matchAt.val]'(by simp) := by
          rw [List.getElem_map, List.getElem_map, same]
          exact matchEq.symm
        exact eq (nodup.getElem_inj.mp eqMap)
      rw [ite_eq_right different] at hit
      have run : Exec v.w (boundaryStep kind) u a (k+4) :=
        read.seq (.ite_false hit (.skip a))
      refine ⟨a,_,run,by change k+4 ≤ 26; omega,
        ⟨by simp,endA,ringA,compA,queryA,dataA,?_⟩,loc⟩
      · intro passed
        rw [State.setReg_regs_ne _ _ (by decide), regs 642 (by decide) (by decide)]
        exact found (by omega)
  obtain ⟨t,time,loop,cost,_,_,_,_,_,_,found⟩ :=
    Triple.forUp_const I v.boundary.length 26 one sizeFit test step _ begin
  have boot : Exec v.w (.assign 646 (.const 0)) s init 2 := exec_setc (by omega)
  change time ≤ 3+v.boundary.length*33 at cost
  exact ⟨t,2+time,boot.seq loop,by omega,found matchAt.isLt⟩

theorem lookup_inverse (v : LookupView kind G) {global localIndex pos : ℕ}
    (componentAt : v.s.regs 640 = v.component.val) (query : v.s.regs 641 = global)
    (globalFit : global < 2^v.w) (posRead : (v.s.arrs kind.inverse)[global]? = some pos)
    (posFit : pos < 2^v.w) (location : v.InverseCase global localIndex pos)
    (nodup : (v.boundary.map (kind.project G)).Nodup) :
    ∃ t time, Exec v.w (lookupInverse kind) v.s t time ∧ time ≤ 210 ∧
      t.regs 642 = localIndex ∧ t.arrs = v.s.arrs ∧ ∀ r, r < 642 ∨ 649 < r → t.regs r = v.s.regs r := by
  let a := v.s.setReg 643 pos
  let b := a.setReg 644 v.start
  have width := v.fit
  have one : 1 < 2^v.w := by omega
  have keyFit : v.component.val < 2^v.w := v.component.isLt.trans (by omega)
  have abs : Exec v.w (.assign 643 (.read kind.inverse (.reg 641))) v.s a 3 :=
    .assign (eval_read (LookupEval.reg query globalFit) posRead posFit)
  have keyA : (Expr.reg 640).eval v.w a = some v.component.val := by
    exact LookupEval.reg (by simpa [a] using componentAt) keyFit
  have startFit : v.start < 2^v.w := by omega
  have load : Exec v.w (.assign 644 (.read kind.starts (.reg 640))) a b 3 :=
    .assign (eval_read keyA v.beginAt startFit)
  have keyB : (Expr.reg 640).eval v.w b = some v.component.val := keyA
  have low : (Expr.reg 644).eval v.w b = some v.start := LookupEval.reg (by simp [b]) startFit
  have atPos : (Expr.reg 643).eval v.w b = some pos := LookupEval.reg (by simp [b,a]) posFit
  have size := eval_read keyB v.count (show v.bucket.length < 2^v.w by omega)
  have stop := LookupEval.add low size (show v.start+v.bucket.length < 2^v.w by omega)
  have fromStart : (Expr.op .le (.reg 644) (.reg 643)).eval v.w b =
      some (if v.start ≤ pos then 1 else 0) := by
    rw [eval_op low atPos]
    by_cases h : v.start ≤ pos <;> simp [BinOp.eval,BinOp.raw,h,one,show 0 < 2^v.w by omega]
  have beforeEnd := (eval_op (bop := .lt) atPos stop).trans (binop_lt one)
  have guard : (intervalTest kind).eval v.w b = some (if v.start ≤ pos ∧ pos < v.start+v.bucket.length then 1 else 0) := by
    unfold intervalTest bucketCount
    rw [eval_op (bop := .mul) fromStart beforeEnd]
    by_cases h : v.start ≤ pos <;> by_cases e : pos < v.start+v.bucket.length <;>
      simp [BinOp.eval,BinOp.raw,h,e,one,show 0 < 2^v.w by omega]
  have raw : ∃ t time, Exec v.w (lookupInverse kind) v.s t time ∧ time ≤ 210 ∧
      t.regs 642 = localIndex := by
    rcases location with ⟨lo,hi,rfl⟩ | ⟨outside,k,hit,rfl⟩
    · rw [ite_eq_left ⟨lo,hi⟩] at guard
      have direct := LookupEval.sub atPos low
      exact ⟨_,20,abs.seq (load.seq (.ite_true guard (by decide) (.assign direct))),by decide,by simp⟩
    · rw [ite_eq_right outside] at guard
      let c := b.setReg 645 (v.parentCode-1)
      let d := c.setReg 648 v.boundary.length
      have parent := eval_read keyB v.incoming (show v.parentCode < 2^v.w by omega)
      have parentRun : Exec v.w setParent b c 5 :=
        .assign (LookupEval.sub parent (eval_const one))
      have parentAt := LookupEval.reg (s := c) (r := 645) (by simp [c]) (show v.parentCode-1 < 2^v.w by omega)
      have len := v.ringSize (v.boundaryLive (Nat.zero_lt_of_lt k.isLt))
      have lenRun : Exec v.w setBoundarySize c d 3 :=
        .assign (eval_read parentAt len (show v.boundary.length < 2^v.w by have := v.short; omega))
      obtain ⟨t,time,run,cost,out⟩ := scan_boundary v (s := d) rfl
        (by simpa [d,c,b,a] using componentAt) (by simpa [d,c,b,a] using query)
        globalFit (by simp [d,c]) (by simp [d]) k hit nodup
      exact ⟨t,3+(3+(10+(5+(3+time)))),abs.seq (load.seq
        (.ite_false guard (parentRun.seq (lenRun.seq run)))),by omega,out⟩
  obtain ⟨t,time,run,cost,value⟩ := raw
  refine ⟨t,time,run,cost,value,?_,?_⟩
  · funext a
    apply run.arrs_eq_of_not_mem_writtenArrs
    cases kind <;> simp [lookupInverse,setParent,setBoundarySize,boundaryScan,boundaryStep,boundaryTest,readBoundary,forUp]
  · intro r h
    have ne (x : ℕ) (lo : 642 ≤ x) (hi : x ≤ 649) : r ≠ x := by
      rcases h with h|h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply run.regs_eq_of_not_mem_writtenRegs
    cases kind <;> simp [lookupInverse,setParent,setBoundarySize,boundaryScan,boundaryStep,boundaryTest,readBoundary,
      forUp,ne 642 le_rfl (by decide),ne 643 (by decide) (by decide),ne 644 (by decide) (by decide),
      ne 645 (by decide) (by decide),ne 646 (by decide) (by decide),ne 647 (by decide) (by decide),
      ne 648 (by decide) (by decide),ne 649 (by decide) le_rfl]

/-- A search with no match leaves the result word untouched. -/
private theorem scan_boundary_none (v : LookupView kind G) {s : State} (arrs : s.arrs = v.s.arrs)
    {global : ℕ} (query : s.regs 641 = global) (globalFit : global < 2^v.w)
    (ringAt : s.regs 645 = v.parentCode-1) (endAt : s.regs 648 = v.boundary.length)
    (miss : ∀ j : Fin v.boundary.length, kind.project G (v.boundary.get j) ≠ global) :
    ∃ t time, Exec v.w (boundaryScan kind) s t time ∧ time ≤ 171 ∧ t.regs 642 = s.regs 642 := by
  let I (j : ℕ) (u : State) :=
    u.regs 646 = j ∧ u.regs 648 = v.boundary.length ∧ u.regs 645 = v.parentCode-1 ∧
    u.regs 641 = global ∧ u.arrs = v.s.arrs ∧ u.regs 642 = s.regs 642
  let init := s.setReg 646 0
  have width := v.fit
  have short := v.short
  have sizeFit : v.boundary.length < 2^v.w := by omega
  have one : 1 < 2^v.w := by omega
  have begin : I 0 init := ⟨by simp [init],endAt,ringAt,query,arrs,rfl⟩
  have test (j : ℕ) (_ : j ≤ v.boundary.length) (u : State) (h : I j u) :
      u.regs 646 = j ∧ (Expr.reg 648).eval v.w u = some v.boundary.length :=
    ⟨h.1,LookupEval.reg h.2.1 sizeFit⟩
  have step : ∀ j < v.boundary.length, ⦃I j⦄[v.w] boundaryStep kind
      ⦃fun t => I (j+1) (t.setReg 646 (j+1)) ∧ t.regs 646 = j⦄ ≤ fun _ => 26 := by
    rintro j hj u ⟨pos,last,ring,query,data,result⟩
    obtain ⟨a,k,read,cost,value,arr,regs⟩ := read_boundary v data ring j pos hj
    have loc := (regs 646 (by decide) (by decide)).trans pos
    have bound : kind.project G v.boundary[j] < 2^v.w := by
      cases kind
      · exact (G.tail v.boundary[j]).isLt.trans (by omega)
      · exact v.boundary[j].1.isLt.trans (by omega)
    have val := LookupEval.reg value bound
    have target := LookupEval.reg ((regs 641 (by decide) (by decide)).trans query) globalFit
    have test := (eval_op (bop := .eq) val target).trans (binop_eq one)
    have absent : kind.project G v.boundary[j] ≠ global := miss ⟨j,hj⟩
    rw [ite_eq_right absent] at test
    have run : Exec v.w (boundaryStep kind) u a (k+4) := read.seq (.ite_false test (.skip a))
    exact ⟨a,_,run,by change k+4 ≤ 26; omega,⟨by simp,
      (regs 648 (by decide) (by decide)).trans last,(regs 645 (by decide) (by decide)).trans ring,
      (regs 641 (by decide) (by decide)).trans query,arr.trans data,
      (regs 642 (by decide) (by decide)).trans result⟩,loc⟩
  obtain ⟨t,time,loop,cost,_,_,_,_,_,out⟩ :=
    Triple.forUp_const I v.boundary.length 26 one sizeFit test step _ begin
  have boot : Exec v.w (.assign 646 (.const 0)) s init 2 := exec_setc (by omega)
  change time ≤ 3+v.boundary.length*33 at cost
  exact ⟨t,2+time,boot.seq loop,by omega,out⟩

private def optionalSuffix (kind : LookupKind) : Cmd :=
  .ite (.read 628 (.reg 640))
    (.seq setParent (.seq setBoundarySize (boundaryScan kind))) .skip

/-- Like the inverse lookup, but preserve the sentinel from register
653 when the number is absent. An absent parent ring is never read. -/
def lookupOptional (kind : LookupKind) : Cmd :=
  .seq (.assign 642 (.reg 653))
    (.seq (.assign 643 (.read kind.inverse (.reg 641)))
      (.seq (.assign 644 (.read kind.starts (.reg 640)))
        (.ite (intervalTest kind) (.assign 642 (.op .sub (.reg 643) (.reg 644))) (optionalSuffix kind))))

def LookupView.Miss (v : LookupView kind G) (global pos : ℕ) : Prop :=
  ¬ (v.start ≤ pos ∧ pos < v.start+v.bucket.length) ∧
    ∀ j : Fin v.boundary.length, kind.project G (v.boundary.get j) ≠ global

theorem lookup_optional (v : LookupView kind G) {global pos : ℕ} (result : Option ℕ)
    (componentAt : v.s.regs 640 = v.component.val) (query : v.s.regs 641 = global)
    (globalFit : global < 2^v.w) (posRead : (v.s.arrs kind.inverse)[global]? = some pos)
    (posFit : pos < 2^v.w) (sentinel : v.s.regs 653 < 2^v.w)
    (location : result.elim (v.Miss global pos) (fun j => v.InverseCase global j pos))
    (nodup : (v.boundary.map (kind.project G)).Nodup) :
    ∃ t time, Exec v.w (lookupOptional kind) v.s t time ∧ time ≤ 210 ∧
      t.regs 642 = result.getD (v.s.regs 653) ∧ t.arrs = v.s.arrs ∧
        ∀ r, r < 642 ∨ 649 < r → t.regs r = v.s.regs r := by
  let s := v.s.setReg 642 (v.s.regs 653)
  let a := s.setReg 643 pos
  let b := a.setReg 644 v.start
  have width := v.fit
  have one : 1 < 2^v.w := by omega
  have keyFit : v.component.val < 2^v.w := v.component.isLt.trans (by omega)
  have seed : Exec v.w (.assign 642 (.reg 653)) v.s s 2 := .assign (LookupEval.reg rfl sentinel)
  have abs : Exec v.w (.assign 643 (.read kind.inverse (.reg 641))) s a 3 :=
    .assign (eval_read (LookupEval.reg (by simpa [s] using query) globalFit) posRead posFit)
  have keyA : (Expr.reg 640).eval v.w a = some v.component.val := by
    exact LookupEval.reg (by simpa [a,s] using componentAt) keyFit
  have startFit : v.start < 2^v.w := by omega
  have load : Exec v.w (.assign 644 (.read kind.starts (.reg 640))) a b 3 :=
    .assign (eval_read keyA v.beginAt startFit)
  have keyB : (Expr.reg 640).eval v.w b = some v.component.val := keyA
  have low : (Expr.reg 644).eval v.w b = some v.start := LookupEval.reg (by simp [b]) startFit
  have atPos : (Expr.reg 643).eval v.w b = some pos := LookupEval.reg (by simp [b,a]) posFit
  have size := eval_read keyB v.count (show v.bucket.length < 2^v.w by omega)
  have stop := LookupEval.add low size (show v.start+v.bucket.length < 2^v.w by omega)
  have fromStart : (Expr.op .le (.reg 644) (.reg 643)).eval v.w b =
      some (if v.start ≤ pos then 1 else 0) := by
    rw [eval_op low atPos]
    by_cases h : v.start ≤ pos <;> simp [BinOp.eval,BinOp.raw,h,one,show 0 < 2^v.w by omega]
  have beforeEnd := (eval_op (bop := .lt) atPos stop).trans (binop_lt one)
  have guard : (intervalTest kind).eval v.w b = some (if v.start ≤ pos ∧ pos < v.start+v.bucket.length then 1 else 0) := by
    unfold intervalTest bucketCount
    rw [eval_op (bop := .mul) fromStart beforeEnd]
    by_cases h : v.start ≤ pos <;> by_cases e : pos < v.start+v.bucket.length <;>
      simp [BinOp.eval,BinOp.raw,h,e,one,show 0 < 2^v.w by omega]
  have parent := eval_read keyB v.incoming (show v.parentCode < 2^v.w by omega)
  let c := b.setReg 645 (v.parentCode-1)
  let d := c.setReg 648 v.boundary.length
  have parentRun : Exec v.w setParent b c 5 :=
    .assign (LookupEval.sub parent (eval_const one))
  have parentAt := LookupEval.reg (s := c) (r := 645) (by simp [c]) (show v.parentCode-1 < 2^v.w by omega)
  have lengthRun (nonzero : v.parentCode ≠ 0) : Exec v.w setBoundarySize c d 3 :=
    .assign (eval_read parentAt (v.ringSize nonzero) (show v.boundary.length < 2^v.w by have := v.short; omega))
  let choose : Cmd := .ite (intervalTest kind) (.assign 642 (.op .sub (.reg 643) (.reg 644))) (optionalSuffix kind)
  have finish : ∃ t k, Exec v.w choose b t k ∧ k ≤ 202 ∧ t.regs 642 = result.getD (v.s.regs 653) := by
    cases result with
    | none =>
      obtain ⟨outside,miss⟩ := location
      rw [ite_eq_right outside] at guard
      by_cases absent : v.parentCode = 0
      · rw [absent] at parent
        exact ⟨b,13,Exec.ite_false guard (.ite_false parent (.skip b)),by decide,by simp [b,a,s]⟩
      · obtain ⟨t,time,run,cost,out⟩ := scan_boundary_none v (s := d) rfl
          (by simpa [d,c,b,a,s] using query) globalFit (by simp [d,c]) (by simp [d]) miss
        refine ⟨t,10+(2+(5+(3+time))),Exec.ite_false guard (.ite_true parent absent
          (parentRun.seq ((lengthRun absent).seq run))),by omega,?_⟩
        simpa [d,c,b,a,s] using out
    | some j =>
      rcases location with ⟨lo,hi,rfl⟩|⟨outside,k,hit,rfl⟩
      · rw [ite_eq_left ⟨lo,hi⟩] at guard
        exact ⟨_,14,Exec.ite_true guard (by decide) (.assign (LookupEval.sub atPos low)),by decide,by simp⟩
      · rw [ite_eq_right outside] at guard
        have nonzero := v.boundaryLive (Nat.zero_lt_of_lt k.isLt)
        obtain ⟨t,time,run,cost,out⟩ := scan_boundary v (s := d) rfl
          (by simpa [d,c,b,a,s] using componentAt) (by simpa [d,c,b,a,s] using query)
          globalFit (by simp [d,c]) (by simp [d]) k hit nodup
        exact ⟨t,10+(2+(5+(3+time))),Exec.ite_false guard (.ite_true parent nonzero
          (parentRun.seq ((lengthRun nonzero).seq run))),by omega,out⟩
  obtain ⟨t,time,run,cost,value⟩ := finish
  have full : Exec v.w (lookupOptional kind) v.s t (2+(3+(3+time))) :=
    seed.seq (abs.seq (load.seq run))
  refine ⟨t,_,full,by omega,value,?_,?_⟩
  · funext a
    apply full.arrs_eq_of_not_mem_writtenArrs
    cases kind <;> simp [lookupOptional,optionalSuffix,setParent,setBoundarySize,boundaryScan,
      boundaryStep,boundaryTest,readBoundary,forUp]
  · intro r h
    have ne (x : ℕ) (lo : 642 ≤ x) (hi : x ≤ 649) : r ≠ x := by
      rcases h with h|h
      · exact (h.trans_le lo).ne
      · exact (hi.trans_lt h).ne.symm
    apply full.regs_eq_of_not_mem_writtenRegs
    cases kind <;> simp [lookupOptional,optionalSuffix,setParent,setBoundarySize,boundaryScan,
      boundaryStep,boundaryTest,readBoundary,forUp,ne 642 le_rfl (by decide),
      ne 643 (by decide) (by decide),ne 644 (by decide) (by decide),
      ne 645 (by decide) (by decide),ne 646 (by decide) (by decide),
      ne 647 (by decide) (by decide),ne 648 (by decide) (by decide),ne 649 (by decide) le_rfl]

end DFlat.Ram.Peel
