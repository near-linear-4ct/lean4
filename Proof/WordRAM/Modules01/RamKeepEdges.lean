import RamCompact
import RamBridge
import DFlat.Plane.OrderedRestriction

/-! Keep precisely the old edges with two surviving endpoints. The new
edge numbering follows the old order, and endpoint words are translated
using the one-based vertex map. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

private def recordEdge : Cmd :=
  .seq (.write 226 (.reg 154) (.op .add (.reg 153) (.const 1)))
    (.seq (.write 230 (.reg 153) (.reg 154))
      (.seq (.write 233 (.reg 153) (.op .sub (.reg 155) (.const 1)))
        (.seq (.write 234 (.reg 153) (.op .sub (.reg 156) (.const 1)))
          (.assign 153 (.op .add (.reg 153) (.const 1))))))

private def selectEdge : Cmd := .ite (.reg 155) (.ite (.reg 156) recordEdge .skip) .skip

private def keepEdgeStep : Cmd :=
  .seq (.assign 155 (.read 228 (.read 36 (.reg 154))))
    (.seq (.assign 156 (.read 228 (.read 37 (.reg 154)))) selectEdge)

/-- Register 37 contains the old edge count. Register 153 receives the new count. -/
def keepEdges : Cmd :=
  .seq (.alloc 226 (.reg 37))
    (.seq (.alloc 230 (.reg 37))
      (.seq (.alloc 233 (.reg 37))
        (.seq (.alloc 234 (.reg 37))
          (.seq (.assign 153 (.const 0))
            (.seq (.assign 154 (.const 0)) (forUp 154 (.reg 37) keepEdgeStep))))))

variable {N E w : ℕ}

private structure EdgeScan (ends : Bool → Fin E → Fin N) (code : Fin N → ℕ)
    (flags : Fin E → Bool) (i : ℕ) (s : State) : Prop where
  order : s.regs 37 = E
  cursor : s.regs 154 = i
  count : s.regs 153 = (survivingPrefix flags i).length
  endpoints : ∀ b j, (s.arrs (if b then 37 else 36))[j.val]? = some (ends b j).val
  vertexMap : ∀ x, (s.arrs 228)[x.val]? = some (code x)
  capacity : (s.arrs 226).length = E
  inverse : PrefixAt s 230 E ((survivingPrefix flags i).map Fin.val)
  left : PrefixAt s 233 E ((survivingPrefix flags i).map (fun j => code (ends false j) - 1))
  right : PrefixAt s 234 E ((survivingPrefix flags i).map (fun j => code (ends true j) - 1))
  forward : ∀ j (a : Fin E), (survivingPrefix flags i)[j]? = some a →
    (s.arrs 226)[a.val]? = some (j+1)
  zero : ∀ a, flags a = false ∨ i ≤ a.val → (s.arrs 226)[a.val]? = some 0

private theorem readReg {s : State} {r x : ℕ} (eq : s.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w s = some x := by simp [eq, fit]

private theorem keep_edge_step {ends : Bool → Fin E → Fin N} {code : Fin N → ℕ}
    {flags : Fin E → Bool} (i : Fin E) {s : State}
    (fit : E+10 < 2^w) (vn : N < 2^w) (codeFit : ∀ x, code x < 2^w)
    (correct : ∀ j, flags j = true ↔ code (ends false j) ≠ 0 ∧ code (ends true j) ≠ 0)
    (h : EdgeScan ends code flags i.val s) :
    ∃ t c, Exec w keepEdgeStep s t c ∧ c ≤ 32 ∧
      EdgeScan ends code flags (i.val+1) (t.setReg 154 (i.val+1)) ∧ t.regs 154 = i.val := by
  let p := survivingPrefix flags i.val
  let left := code (ends false i)
  let right := code (ends true i)
  let u := s.setReg 155 left
  let v := u.setReg 156 right
  have plen : p.length ≤ i.val := survivingPrefix_length flags i.val
  have pos := readReg h.cursor (show i.val < 2^w by omega)
  have readL : (Expr.read 228 (.read 36 (.reg 154))).eval w s = some left :=
    eval_read (eval_read pos (h.endpoints false i) ((ends false i).isLt.trans vn))
      (h.vertexMap _) (codeFit _)
  have posU : (Expr.reg 154).eval w u = some i.val :=
    readReg (by simpa [u] using h.cursor) (by omega)
  have readR : (Expr.read 228 (.read 37 (.reg 154))).eval w u = some right :=
    eval_read (eval_read posU (h.endpoints true i) ((ends true i).isLt.trans vn))
      (h.vertexMap _) (codeFit _)
  have leftV : (Expr.reg 155).eval w v = some left := readReg (by simp [v, u]) (codeFit _)
  have rightV : (Expr.reg 156).eval w v = some right := readReg (by simp [v]) (codeFit _)
  have skip (drop : flags i = false) {c : ℕ} (run : Exec w selectEdge v v c) (cost : c ≤ 24) :
      ∃ t c, Exec w keepEdgeStep s t c ∧ c ≤ 32 ∧
        EdgeScan ends code flags (i.val+1) (t.setReg 154 (i.val+1)) ∧ t.regs 154 = i.val := by
    have same : survivingPrefix flags (i.val+1) = p := by
      simp [survivingPrefix_succ, drop, p]
    refine ⟨v, 4+(4+c), (Exec.assign readL).seq ((Exec.assign readR).seq run), by omega, ?_, ?_⟩
    refine ⟨?_, by simp, ?_, h.endpoints, h.vertexMap, h.capacity, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [v, u] using h.order
    · simpa [v, u, same] using h.count
    · rw [same]; exact h.inverse
    · rw [same]; exact h.left
    · rw [same]; exact h.right
    · intro j a ha
      rw [same] at ha
      exact h.forward j a ha
    · intro a ha
      exact h.zero a (ha.imp id Nat.le_of_succ_le)
    · simpa [v, u] using h.cursor
  by_cases hl : left = 0
  · rw [hl] at leftV
    have drop : flags i = false := Bool.eq_false_iff.mpr (fun yes => (correct i |>.mp yes).1 hl)
    exact skip drop (Exec.ite_false leftV (Exec.skip v)) (by decide)
  by_cases hr : right = 0
  · rw [hr] at rightV
    have drop : flags i = false := Bool.eq_false_iff.mpr (fun yes => (correct i |>.mp yes).2 hr)
    exact skip drop (Exec.ite_true leftV hl (Exec.ite_false rightV (Exec.skip v))) (by decide)
  have kept : flags i = true := (correct i).mpr ⟨hl, hr⟩
  have new : survivingPrefix flags (i.val+1) = p ++ [i] := by
    simp [survivingPrefix_succ, kept, p]
  have countFit : p.length < 2^w := by omega
  have incFit : p.length+1 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have room : p.length < E := plen.trans_lt i.isLt
  have posRoom : i.val < (s.arrs 226).length := h.capacity.symm ▸ i.isLt
  let a := v.writeArr 226 i.val (p.length+1)
  let b := a.writeArr 230 p.length i.val
  let c := b.writeArr 233 p.length (left-1)
  let d := c.writeArr 234 p.length (right-1)
  let t := d.setReg 153 (p.length+1)
  let z := t.setReg 154 (i.val+1)
  have countV := readReg (s := v) (r := 153) (by simpa [v, u, p] using h.count) countFit
  have posV := readReg (s := v) (r := 154) (by simpa [v, u] using h.cursor)
    (show i.val < 2^w by omega)
  have addV := (eval_op (bop := .add) countV (eval_const one)).trans (binop_add incFit)
  have wa := Exec.write (a := 226) posV addV (show i.val < (v.arrs 226).length from posRoom)
  have countA : (Expr.reg 153).eval w a = some p.length := countV
  have posA : (Expr.reg 154).eval w a = some i.val := posV
  have wb := Exec.write (a := 230) countA posA
    (show p.length < (a.arrs 230).length by simpa [a, v, u, h.inverse.1] using room)
  have subL := (eval_op (bop := .sub) leftV (eval_const one)).trans
    (checkWord_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (codeFit (ends false i))))
  have subR := (eval_op (bop := .sub) rightV (eval_const one)).trans
    (checkWord_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (codeFit (ends true i))))
  have countB : (Expr.reg 153).eval w b = some p.length := countV
  have subLB : (Expr.op .sub (.reg 155) (.const 1)).eval w b = some (left-1) := subL
  have wc := Exec.write (a := 233) countB subLB
    (show p.length < (b.arrs 233).length by simpa [b, a, v, u, h.left.1] using room)
  have countC : (Expr.reg 153).eval w c = some p.length := countV
  have subRC : (Expr.op .sub (.reg 156) (.const 1)).eval w c = some (right-1) := subR
  have wd := Exec.write (a := 234) countC subRC
    (show p.length < (c.arrs 234).length by simpa [c, b, a, v, u, h.right.1] using room)
  have incD : (Expr.op .add (.reg 153) (.const 1)).eval w d = some (p.length+1) := addV
  have run : Exec w recordEdge v t 22 :=
    wa.seq (wb.seq (wc.seq (wd.seq (Exec.assign incD))))
  have set : z.arrs 226 = (s.arrs 226).set i.val (p.length+1) := by
    simp [z, t, d, c, b, a, v, u]
  refine ⟨t, 32, (Exec.assign readL).seq ((Exec.assign readR).seq
    (Exec.ite_true leftV hl (Exec.ite_true rightV hr run))), le_rfl, ?_, ?_⟩
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t, d, c, b, a, v, u] using h.order
  · simp [t, d, c, b, a, v, u, new]
  · intro bit j
    cases bit
    · simpa [t, d, c, b, a, v, u] using h.endpoints false j
    · simpa [t, d, c, b, a, v, u] using h.endpoints true j
  · intro x
    simpa [t, d, c, b, a, v, u] using h.vertexMap x
  · change (z.arrs 226).length = E
    simpa [set] using h.capacity
  · have wrote := h.inverse.write_end (v := i.val) (by simpa using room)
    rw [new, List.map_append, List.map_cons, List.map_nil]
    exact wrote.of_arr_eq (by simp [t, d, c, b, a, v, u, p])
  · have wrote := h.left.write_end (v := left-1) (by simpa using room)
    rw [new, List.map_append, List.map_cons, List.map_nil]
    exact wrote.of_arr_eq (by simp [t, d, c, b, a, v, u, p])
  · have wrote := h.right.write_end (v := right-1) (by simpa using room)
    rw [new, List.map_append, List.map_cons, List.map_nil]
    exact wrote.of_arr_eq (by simp [t, d, c, b, a, v, u, p])
  · intro j edge hEdge
    change (z.arrs 226)[edge.val]? = some (j+1)
    rw [new] at hEdge
    rw [set]
    by_cases before : j < p.length
    · rw [List.getElem?_append_left before] at hEdge
      have lt := survivingPrefix_member (List.mem_of_getElem? hEdge)
      rw [List.getElem?_set_ne (Nat.ne_of_gt lt)]
      exact h.forward j edge hEdge
    · have jb := (List.getElem?_eq_some_iff.mp hEdge).choose
      simp only [List.length_append, List.length_cons, List.length_nil] at jb
      have eq : j = p.length := by omega
      subst j
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hEdge
      have same : i = edge := by simpa using hEdge
      subst edge
      exact List.getElem?_set_self posRoom
  · intro j hj
    change (z.arrs 226)[j.val]? = some 0
    have neq : i.val ≠ j.val := by
      intro eq
      have same : j = i := Fin.ext eq.symm
      subst j
      rcases hj with drop | after
      · rw [kept] at drop
        contradiction
      · omega
    rw [set, List.getElem?_set_ne neq]
    exact h.zero _ (hj.imp id Nat.le_of_succ_le)
  · simpa [t, d, c, b, a, v, u] using h.cursor

open Classical in
/-- The old indices of induced edges in the order assigned by the compact tables. -/
noncomputable def retainedEdges {n e f m : ℕ} (G : Rotation n e f)
    (v : Fin (m+1) → Fin (n+1)) : List (Fin e) :=
  survivors (fun i => decide (G.inducedEdges v i))

open Classical in
theorem ram_keep_edges {n e f m k l : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {s : State}
    (r : G.Restriction H v (G.inducedEdges v))
    (lengthEq : (retainedEdges G v).length = k)
    (ordered : ∀ j : Fin k, r.edge j = (retainedEdges G v).get (Fin.cast lengthEq.symm j))
    (ends : Endpoints s G)
    (present : ∀ i, (s.arrs 228)[(v i).val]? = some (i.val+1))
    (absent : ∀ x, (∀ i, v i ≠ x) → (s.arrs 228)[x.val]? = some 0)
    (fit : 2*e+2*(n+1)+2*(m+1)+20 < 2^w) :
    ∃ t c, Exec w keepEdges s t c ∧ c ≤ 43*e+11 ∧ t.regs 153 = k ∧ t.regs 37 = e ∧
      (∀ j : Fin k, (t.arrs 226)[(r.edge j).val]? = some (j.val+1)) ∧
      (∀ j : Fin k, (t.arrs 230)[j.val]? = some (r.edge j).val) ∧
      (∀ i, ¬ G.inducedEdges v i → (t.arrs 226)[i.val]? = some 0) ∧
      (∀ a : Plane.Dart k,
        (t.arrs (if a.2 then 234 else 233))[a.1.val]? = some (H.tail a).val) ∧
      (∀ j, j ≠ 226 → j ≠ 230 → j ≠ 233 → j ≠ 234 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 153 ∨ 156 < j → t.regs j = s.regs j := by
  let flags := fun i : Fin e => decide (G.inducedEdges v i)
  let source := fun b (j : Fin e) => G.tail (j,b)
  let code := fun x : Fin (n+1) => (s.arrs 228)[x.val]?.getD 0
  have on (j : Fin (m+1)) : code (v j) = j.val+1 := by simp [code, present]
  have off (x : Fin (n+1)) (miss : ∀ i, v i ≠ x) : code x = 0 := by simp [code, absent x miss]
  have lookup (x : Fin (n+1)) : (s.arrs 228)[x.val]? = some (code x) := by
    by_cases image : ∃ j, v j = x
    · obtain ⟨j, rfl⟩ := image
      rw [on]; exact present j
    · have miss : ∀ j, v j ≠ x := fun j eq => image ⟨j,eq⟩
      rw [off x miss]; exact absent x miss
  have codeFit (x : Fin (n+1)) : code x < 2^w := by
    by_cases image : ∃ j, v j = x
    · obtain ⟨j, rfl⟩ := image
      rw [on]; omega
    · rw [off x (fun j eq => image ⟨j, eq⟩)]; omega
  have keep (j : Fin e) :
      flags j = true ↔ code (source false j) ≠ 0 ∧ code (source true j) ≠ 0 := by
    simp only [flags, decide_eq_true_eq]
    constructor
    · intro h
      have both (b : Bool) : code (source b j) ≠ 0 := by
        obtain ⟨a, eq⟩ := h b
        change v a = source b j at eq
        rw [← eq, on]
        omega
      exact ⟨both false, both true⟩
    · intro h b
      by_contra miss
      have zero := off (source b j) (fun a eq => miss ⟨a,eq⟩)
      cases b
      · exact h.1 zero
      · exact h.2 zero
  let a := s.setArr 226 (List.replicate e 0)
  let b := a.setArr 230 (List.replicate e 0)
  let c := b.setArr 233 (List.replicate e 0)
  let d := c.setArr 234 (List.replicate e 0)
  let u := d.setReg 153 0
  let init := u.setReg 154 0
  have start : EdgeScan source code flags 0 init := by
    refine ⟨?_, by simp [init], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ends.1
    · simp [init, u, survivingPrefix]
    · intro bit j
      cases bit
      · simpa [init, u, d, c, b, a, source] using ends.2 (j,false)
      · simpa [init, u, d, c, b, a, source] using ends.2 (j,true)
    · intro x
      simpa [init, u, d, c, b, a] using lookup x
    · simp [init, u, d, c, b, a]
    · simp [PrefixAt, init, u, d, c, b, a, survivingPrefix]
    · simp [PrefixAt, init, u, d, c, b, a, survivingPrefix]
    · simp [PrefixAt, init, u, d, c, b, a, survivingPrefix]
    · simp [survivingPrefix]
    · intro j _
      simp [init, u, d, c, b, a, j.isLt]
  have body : ∀ i < e, ⦃EdgeScan source code flags i⦄[w] keepEdgeStep
      ⦃fun t => EdgeScan source code flags (i+1) (t.setReg 154 (i+1)) ∧ t.regs 154 = i⦄ ≤ fun _ => 32 :=
    fun i hi _ h => keep_edge_step ⟨i, hi⟩ (by omega) (by omega) codeFit keep h
  have ef : e < 2^w := by omega
  have test (i : ℕ) (_ : i ≤ e) (t : State) (h : EdgeScan source code flags i t) :
      t.regs 154 = i ∧ (Expr.reg 37).eval w t = some e :=
    ⟨h.cursor, readReg h.order ef⟩
  obtain ⟨t, time, loop, cost, final⟩ :=
    Triple.forUp_const (EdgeScan source code flags) e 32 (by omega) ef test body _ start
  have readS := readReg ends.1 ef
  have readA : (Expr.reg 37).eval w a = some e := readS
  have readB : (Expr.reg 37).eval w b = some e := readS
  have readC : (Expr.reg 37).eval w c = some e := readS
  have initCount := exec_setc (s := d) (dst := 153) (show 0 < 2^w by omega)
  have initCursor := exec_setc (s := u) (dst := 154) (show 0 < 2^w by omega)
  have run : Exec w keepEdges s t
      ((1+e) + ((1+e) + ((1+e) + ((1+e) + (2 + (2+time)))))) :=
    (Exec.alloc (a := 226) readS).seq ((Exec.alloc (a := 230) readA).seq
      ((Exec.alloc (a := 233) readB).seq ((Exec.alloc (a := 234) readC).seq
        (initCount.seq (initCursor.seq loop)))))
  change time ≤ 3 + e*39 at cost
  have full : survivingPrefix flags e = retainedEdges G v := by
    simp [survivingPrefix, retainedEdges, survivors, flags, List.take_of_length_le]
  have get (j : Fin k) : (survivingPrefix flags e)[j.val]? = some (r.edge j) := by
    rw [full, List.getElem?_eq_getElem (lengthEq.symm ▸ j.isLt)]
    exact congrArg some (ordered j).symm
  have within (j : Fin k) : j.val < (survivingPrefix flags e).length := by
    rw [full, lengthEq]; exact j.isLt
  refine ⟨t, _, run, by omega, ?_, final.order, fun j => final.forward j.val _ (get j),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [final.count, full, lengthEq]
  · intro j
    have row := final.inverse.getElem? (i := j.val) (by simp [within j])
    rwa [List.getElem?_map, get j] at row
  · intro i hi
    exact final.zero i (.inl (by simp [flags, hi]))
  · rintro ⟨j, bit⟩
    have eq : source bit (r.edge j) = v (H.tail (j, bit)) := r.tail (j, bit)
    cases bit
    · have row := final.left.getElem? (i := j.val) (by simp [within j])
      simpa [List.getElem?_map, get j, eq, on] using row
    · have row := final.right.getElem? (i := j.val) (by simp [within j])
      simpa [List.getElem?_map, get j, eq, on] using row
  · intro j h226 h230 h233 h234
    apply run.arrs_eq_of_not_mem_writtenArrs
    simp [keepEdges, keepEdgeStep, selectEdge, recordEdge, forUp, h226, h230, h233, h234]
  · intro j outside
    have h153 : j ≠ 153 := fun eq => by subst j; simp at outside
    have h154 : j ≠ 154 := fun eq => by subst j; simp at outside
    have h155 : j ≠ 155 := fun eq => by subst j; simp at outside
    have h156 : j ≠ 156 := fun eq => by subst j; simp at outside
    apply run.regs_eq_of_not_mem_writtenRegs
    simp [keepEdges, keepEdgeStep, selectEdge, recordEdge, forUp, h153, h154, h155, h156]

end DFlat.Ram.Physical
