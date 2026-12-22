import RamCycleUnpack
import DFlat.Plane.CutDetour
import DFlat.Plane.CutTree

/-! Read the component on each side of a selected cycle from the two
triangular faces incident to its first dart. -/

namespace DFlat.Ram.TreeEdges
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane Plane.Rotation

variable {n e f w : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s : State}

def firstDart (ds : List (List (Plane.Dart e))) (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length)
    (i : Fin ds.length) : Plane.Dart e := (ds.get i).get ⟨0,positive i⟩

structure Incidences (G : Rotation n e f) (ds : List (List (Plane.Dart e)))
    (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length) (label : Fin (n+1) → Fin (n+1))
    (t : State) : Prop where
  leftLength : (t.arrs 604).length = ds.length
  rightLength : (t.arrs 605).length = ds.length
  left : ∀ i : Fin ds.length, (t.arrs 604)[i.val]? = some (label (G.opposite (firstDart ds positive i))).val
  right : ∀ i : Fin ds.length,
    (t.arrs 605)[i.val]? = some (label (G.opposite (Plane.rev (firstDart ds positive i)))).val

private def edgeWord (r : Reg) : Expr := .op .div (.reg r) (.const 2)
private def bitWord (r : Reg) : Expr := .op .mod (.reg r) (.const 2)

private def writeIncident (out : Arr) (r : Reg) : Cmd :=
  .ite (bitWord r)
    (.write out (.reg 606) (.read 603 (.read 36 (edgeWord r))))
    (.write out (.reg 606) (.read 603 (.read 37 (edgeWord r))))

private def firstSlot : Expr := .op .mul (.const 5) (.reg 606)

private def incidenceStep : Cmd :=
  .seq (.assign 607 (.read 601 firstSlot))
    (.seq (.assign 608 (.read 221 (.reg 607)))
      (.seq (.assign 609 (.read 221 (Add.opposite 607)))
        (.seq (writeIncident 604 608) (writeIncident 605 609))))

def treeEdges : Cmd := .seq (.alloc 604 (.reg 600)) (.seq (.alloc 605 (.reg 600))
  (.seq (.assign 606 (.const 0)) (forUp 606 (.reg 600) incidenceStep)))

private theorem regWord {r x : Nat} (eq : s.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w s = some x := by simp [eq, fit]

private theorem splitWord {r : Reg} {d : Plane.Dart e} (input : (Expr.reg r).eval w s = some (idx d))
    (two : 2 < 2^w) (bound : d.1.val < 2^w) :
    (edgeWord r).eval w s = some d.1.val ∧ (bitWord r).eval w s = some d.2.toNat := by
  constructor
  · rw [edgeWord, eval_op input (eval_const two)]
    simp [BinOp.eval, BinOp.raw, Add.half, bound]
  · rw [bitWord, eval_op input (eval_const two)]
    simp [BinOp.eval, BinOp.raw, Add.tailBit,
      (Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)]

private theorem reverseWord {r : Reg} {d : Plane.Dart e} (input : (Expr.reg r).eval w s = some (idx d))
    (width : 2*e+10 < 2^w) : (Add.opposite r).eval w s = some (idx (Plane.rev d)) := by
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have eFit := d.1.isLt
  obtain ⟨edge,bit⟩ := splitWord input two (show d.1.val < 2^w by omega)
  have twice : (Expr.op .mul (.const 2) (edgeWord r)).eval w s = some (2*d.1.val) :=
    (eval_op (eval_const two) edge).trans (checkWord_of_lt (by omega))
  have base := (eval_op twice (eval_const one)).trans (binop_add (show 2*d.1.val+1 < 2^w by omega))
  have eq : 2*d.1.val+1-d.2.toNat = idx (Plane.rev d) := by cases side : d.2 <;> simp [idx, Plane.rev, side]
  have read : (Add.opposite r).eval w s = some (2*d.1.val+1-d.2.toNat) :=
    (eval_op (bop := .sub) base bit).trans (checkWord_of_lt (by omega))
  exact read.trans (congrArg some eq)

private theorem write_incident {out : Arr} {r : Reg} {i : Nat} {d : Plane.Dart e}
    {label : Fin (n+1) → Fin (n+1)} (width : i+2*e+n+20 < 2^w)
    (cursor : s.regs 606 = i) (dart : s.regs r = idx d) (room : i < (s.arrs out).length)
    (ends : Endpoints s G) (off : Laminar.offRings G ds (G.head d))
    (labels : ∀ x, Laminar.offRings G ds x → (s.arrs 603)[x.val]? = some (label x).val) :
    Exec w (writeIncident out r) s (s.writeArr out i (label (G.head d)).val) 10 := by
  have hi := d.1.isLt
  have index := regWord (w := w) cursor (by omega)
  have code := regWord (w := w) dart ((Add.bound d).trans (by omega))
  obtain ⟨edge,bit⟩ := splitWord code (show 2 < 2^w by omega) (show d.1.val < 2^w by omega)
  have headAt := ends.2 (Plane.rev d)
  change (s.arrs (if !d.2 then 37 else 36))[d.1.val]? = some (G.head d).val at headAt
  have address (b : Bool) (eq : d.2 = b) :
      (Expr.read (if b then 36 else 37) (edgeWord r)).eval w s = some (G.head d).val := by
    apply eval_read edge _ ((G.head d).isLt.trans (by omega))
    rw [eq] at headAt
    cases b <;> exact headAt
  have value (b : Bool) (eq : d.2 = b) :=
    eval_read (address b eq) (labels _ off) ((label (G.head d)).isLt.trans (by omega))
  cases sign : d.2 with
  | false =>
    rw [sign] at bit
    exact Exec.ite_false bit (Exec.write index (value false sign) room)
  | true =>
    rw [sign] at bit
    exact Exec.ite_true bit (by decide) (Exec.write index (value true sign) room)

private theorem incidence_step {i : Nat} {d : Plane.Dart e} {label : Fin (n+1) → Fin (n+1)}
    (width : 5*i+2*e+n+30 < 2^w) (cursor : s.regs 606 = i)
    (leftRoom : i < (s.arrs 604).length) (rightRoom : i < (s.arrs 605).length)
    (first : (s.arrs 601)[5*i]? = some (idx d)) (ends : Endpoints s G) (arrays : Arrays s G)
    (labels : ∀ x, Laminar.offRings G ds x → (s.arrs 603)[x.val]? = some (label x).val)
    (leftOff : Laminar.offRings G ds (G.opposite d)) (rightOff : Laminar.offRings G ds (G.opposite (Plane.rev d))) :
    ∃ t, Exec w incidenceStep s t 41 ∧
      t.arrs = ((s.writeArr 604 i (label (G.opposite d)).val).writeArr 605 i
        (label (G.opposite (Plane.rev d))).val).arrs ∧
      ∀ r : Reg, r ≠ 607 → r ≠ 608 → r ≠ 609 → t.regs r = s.regs r := by
  let a := s.setReg 607 (idx d)
  let b := a.setReg 608 (idx (G.step d))
  let c := b.setReg 609 (idx (G.step (Plane.rev d)))
  let u := c.writeArr 604 i (label (G.opposite d)).val
  let t := u.writeArr 605 i (label (G.opposite (Plane.rev d))).val
  have dartFit (p : Plane.Dart e) : idx p < 2^w := (Add.bound p).trans (by omega)
  have index := regWord (w := w) cursor (by omega)
  have firstAddress : firstSlot.eval w s = some (5*i) :=
    (eval_op (eval_const (show 5 < 2^w by omega)) index).trans (checkWord_of_lt (by omega))
  have fetch : Exec w (.assign 607 (.read 601 firstSlot)) s a 5 :=
    .assign (eval_read firstAddress first (dartFit _))
  have stepLeft : Exec w (.assign 608 (.read 221 (.reg 607))) a b 3 :=
    .assign (eval_read (regWord rfl (dartFit d)) (arrays d).2 (dartFit _))
  have dB : (Expr.reg 607).eval w b = some (idx d) := regWord (by simp [a,b]) (dartFit d)
  have stepRight : Exec w (.assign 609 (.read 221 (Add.opposite 607))) b c 13 :=
    .assign (eval_read (reverseWord dB (by omega)) (arrays (Plane.rev d)).2 (dartFit _))
  have endsC : Endpoints c G := ends
  have endsU : Endpoints u G := by
    refine ⟨ends.1,?_⟩
    rintro ⟨j,bit⟩
    cases bit
    · simpa [u,c,b,a] using ends.2 (j,false)
    · simpa [u,c,b,a] using ends.2 (j,true)
  have labelU (x : Fin (n+1)) (off : Laminar.offRings G ds x) :
      (u.arrs 603)[x.val]? = some (label x).val := by simpa [u,c,b,a] using labels x off
  have left : Exec w (writeIncident 604 608) c u 10 :=
    write_incident (by omega) (by simpa [c,b,a] using cursor) (by simp [c,b]) leftRoom endsC leftOff labels
  have right : Exec w (writeIncident 605 609) u t 10 :=
    write_incident (by omega) (by simpa [u,c,b,a] using cursor) rfl
      (by simpa [u,c,b,a] using rightRoom) endsU rightOff labelU
  refine ⟨t,fetch.seq (stepLeft.seq (stepRight.seq (left.seq right))),rfl,?_⟩
  intro r h₁ h₂ h₃
  simp [t,u,c,b,a,h₁,h₂,h₃]

private theorem write_entry {m : Nat} {data : List Nat} (value : Fin m → Nat) (i : Fin m)
    (room : i.val < data.length) (before : ∀ j : Fin m, j.val < i.val → data[j.val]? = some (value j)) :
    ∀ j : Fin m, j.val < i.val+1 → (data.set i.val (value i))[j.val]? = some (value j) := by
  intro j hj
  by_cases same : i = j
  · subst j
    exact List.getElem?_set_self room
  · have unequal : i.val ≠ j.val := fun h => same (Fin.ext h)
    rw [List.getElem?_set_ne unequal]
    exact before j (by omega)

theorem ram_incident_labels (positive : ∀ i : Fin ds.length, 0 < (ds.get i).length)
    (label : Fin (n+1) → Fin (n+1)) (tables : CycleUnpack.Tables G ds s)
    (ends : Endpoints s G) (arrays : Arrays s G)
    (labels : ∀ x, Laminar.offRings G ds x → (s.arrs 603)[x.val]? = some (label x).val)
    (leftOff : ∀ i, Laminar.offRings G ds (G.opposite (firstDart ds positive i)))
    (rightOff : ∀ i, Laminar.offRings G ds (G.opposite (Plane.rev (firstDart ds positive i))))
    (width : 5*ds.length+2*e+n+30 < 2^w) :
    ∃ t time, Exec w treeEdges s t time ∧ time ≤ 80*(ds.length+1) ∧ Incidences G ds positive label t ∧
      (∀ j : Arr, j ≠ 604 → j ≠ 605 → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ 606 → r ≠ 607 → r ≠ 608 → r ≠ 609 → t.regs r = s.regs r := by
  let m := ds.length
  let left (i : Fin m) := (label (G.opposite (firstDart ds positive i))).val
  let right (i : Fin m) := (label (G.opposite (Plane.rev (firstDart ds positive i)))).val
  let a := s.setArr 604 (List.replicate m 0)
  let b := a.setArr 605 (List.replicate m 0)
  let initial := b.setReg 606 0
  let Inv (k : Nat) (u : State) : Prop :=
    u.regs 606 = k ∧ (u.arrs 604).length = m ∧ (u.arrs 605).length = m ∧
      (∀ j : Arr, j ≠ 604 → j ≠ 605 → u.arrs j = s.arrs j) ∧
      (∀ r : Reg, r ≠ 606 → r ≠ 607 → r ≠ 608 → r ≠ 609 → u.regs r = s.regs r) ∧
      (∀ i : Fin m, i.val < k → (u.arrs 604)[i.val]? = some (left i)) ∧
      (∀ i : Fin m, i.val < k → (u.arrs 605)[i.val]? = some (right i))
  have boot : Inv 0 initial := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [initial,b,a]
    · simp [initial,b]
    · intro j h₁ h₂; simp [initial,b,a,h₁,h₂]
    · intro r h _ _ _; simp [initial,b,a,h]
    · intro i h; omega
    · intro i h; omega
  have fits : m < 2^w := by dsimp [m]; omega
  have readCount (u : State) (h : u.regs 600 = m) : (Expr.reg 600).eval w u = some m := regWord h fits
  have test (i : Nat) (_ : i ≤ m) (u : State) (h : Inv i u) :
      u.regs 606 = i ∧ (Expr.reg 600).eval w u = some m :=
    ⟨h.1,readCount u ((h.2.2.2.2.1 600 (by decide) (by decide) (by decide) (by decide)).trans tables.count)⟩
  have body : ∀ i < m, ⦃Inv i⦄[w] incidenceStep
      ⦃fun t => Inv (i+1) (t.setReg 606 (i+1)) ∧ t.regs 606 = i⦄ ≤ fun _ => 41 := by
    rintro i hi u ⟨cursor,leftSize,rightSize,arrs,regs,leftBefore,rightBefore⟩
    let j : Fin m := ⟨i,hi⟩
    have oldEnds : Endpoints u G := by
      refine ⟨(regs 37 (by decide) (by decide) (by decide) (by decide)).trans ends.1,?_⟩
      intro d
      rw [arrs _ (by split <;> decide) (by split <;> decide)]
      exact ends.2 d
    have oldArrays : Arrays u G := fun d => by
      rw [arrs 220 (by decide) (by decide),arrs 221 (by decide) (by decide)]
      exact arrays d
    have oldLabels (x : Fin (n+1)) (h : Laminar.offRings G ds x) :
        (u.arrs 603)[x.val]? = some (label x).val := by
      rw [arrs 603 (by decide) (by decide)]
      exact labels x h
    have first : (u.arrs 601)[5*i]? = some (idx (firstDart ds positive j)) := by
      rw [arrs 601 (by decide) (by decide)]
      simpa [firstDart,j] using tables.darts j ⟨0,positive j⟩
    have leftRoom : i < (u.arrs 604).length := leftSize.symm ▸ hi
    have rightRoom : i < (u.arrs 605).length := rightSize.symm ▸ hi
    obtain ⟨t,run,write,keep⟩ := incidence_step (w := w) (by dsimp [m] at hi; omega) cursor leftRoom rightRoom
      first oldEnds oldArrays oldLabels (leftOff j) (rightOff j)
    have leftNow : t.arrs 604 = (u.arrs 604).set i (left j) := by rw [write]; simp [left,j]
    have rightNow : t.arrs 605 = (u.arrs 605).set i (right j) := by rw [write]; simp [right,j]
    refine ⟨t,41,run,le_rfl,⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change (t.arrs 604).length = m
      rw [leftNow,List.length_set,leftSize]
    · change (t.arrs 605).length = m
      rw [rightNow,List.length_set,rightSize]
    · intro r h₁ h₂
      change t.arrs r = s.arrs r
      rw [write,State.writeArr_arrs_ne _ _ _ h₂,State.writeArr_arrs_ne _ _ _ h₁]
      exact arrs r h₁ h₂
    · intro r h₀ h₁ h₂ h₃
      exact (State.setReg_regs_ne _ _ h₀).trans ((keep r h₁ h₂ h₃).trans (regs r h₀ h₁ h₂ h₃))
    · intro x hx
      change (t.arrs 604)[x.val]? = _
      rw [leftNow]
      exact write_entry left j leftRoom leftBefore x hx
    · intro x hx
      change (t.arrs 605)[x.val]? = _
      rw [rightNow]
      exact write_entry right j rightRoom rightBefore x hx
    · exact (keep 606 (by decide) (by decide) (by decide)).trans cursor
  obtain ⟨t,k,loop,time,_,leftLen,rightLen,arrs,regs,leftAll,rightAll⟩ :=
    Triple.forUp_const Inv m 41 (by omega) fits test body _ boot
  have allocL : Exec w (.alloc 604 (.reg 600)) s a (1+m) := .alloc (readCount s tables.count)
  have allocR : Exec w (.alloc 605 (.reg 600)) a b (1+m) := .alloc (readCount a tables.count)
  have select : Exec w (.assign 606 (.const 0)) b initial 2 := exec_setc (by omega)
  refine ⟨t,_,allocL.seq (allocR.seq (select.seq loop)),?_,
    ⟨leftLen,rightLen,fun i => leftAll i i.isLt,fun i => rightAll i i.isLt⟩,arrs,regs⟩
  change k ≤ 3+m*48 at time
  omega

theorem firstPositive (obs : ∀ ring ∈ ds, G.Obstructing ring) (i : Fin ds.length) :
    0 < (ds.get i).length := by
  have cycle := (obs _ (ds.get_mem i)).1.length
  omega

theorem first_flank_off (tri : G.Triangulated) (obs : ∀ ring ∈ ds, G.Obstructing ring)
    (free : ∀ ring ∈ ds, G.Chordless ring) (apart : Laminar.Apart G ds) (i : Fin ds.length) (q : Bool) :
    Laminar.offRings G ds (Structure.flank G q (firstDart ds (firstPositive obs) i)) := by
  let ring : Laminar.Label ds := ⟨ds.get i, ds.get_mem i⟩
  obtain ⟨sides,_,occ⟩ := (obs _ ring.property).2.2
  obtain ⟨root,off,_,_⟩ := occ true
  let cut : Laminar.Cut G root ring.val := Laminar.make tri (obs _ ring.property) (free _ ring.property) off
  exact cut.flank_offRings (i := ring) apart (List.get_mem _ _) q

theorem ram_tree_edges (tri : G.Triangulated) (obs : ∀ ring ∈ ds, G.Obstructing ring)
    (free : ∀ ring ∈ ds, G.Chordless ring) (apart : Laminar.Apart G ds) (label : Fin (n+1) → Fin (n+1))
    (tables : CycleUnpack.Tables G ds s) (ends : Endpoints s G) (arrays : Arrays s G)
    (labels : ∀ x, Laminar.offRings G ds x → (s.arrs 603)[x.val]? = some (label x).val)
    (width : 20*(n+1)+2*e+100 < 2^w) :
    ∃ t time, Exec w treeEdges s t time ∧ time ≤ 160*(n+1) ∧ Incidences G ds (firstPositive obs) label t ∧
      (∀ j : Arr, j ≠ 604 → j ≠ 605 → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ 606 → r ≠ 607 → r ≠ 608 → r ≠ 609 → t.regs r = s.regs r := by
  have count := CycleUnpack.cycle_count_le obs apart
  obtain ⟨t,time,run,cost,inc,arrs,regs⟩ := ram_incident_labels (w := w) (firstPositive obs) label tables ends arrays labels
    (fun i => first_flank_off tri obs free apart i true) (fun i => first_flank_off tri obs free apart i false)
    (by omega)
  exact ⟨t,time,run,by omega,inc,arrs,regs⟩

end DFlat.Ram.TreeEdges
