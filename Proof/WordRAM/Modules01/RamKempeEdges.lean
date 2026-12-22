import RamKempeGraph
import RamCompact
import GraphMinor.Compute.Parse
import GraphMinor.Compute.PlanarityRamSolveList

/-! Filter the old undirected edge list by activity and the chosen color swap. -/
namespace DFlat.Ram.Physical.KempeGraph
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation

variable {n e f : Nat} {G : Rotation n e f}

private def edgePair (G : Rotation n e f) (i : Fin e) : Fin (n+1) × Fin (n+1) :=
  (G.tail (i,false), G.tail (i,true))

def selectedEdges (G : Rotation n e f) (flags : Fin e → Bool) :
    List (Fin (n+1) × Fin (n+1)) :=
  (survivors flags).map (edgePair G)

theorem selectedEdges_le (G : Rotation n e f) (flags : Fin e → Bool) :
    (selectedEdges G flags).length ≤ e := by
  simpa only [selectedEdges, List.length_map, survivors, List.length_finRange] using
    (List.length_filter_le flags (List.finRange e))

private def edgeFlag (G : Rotation n e f) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (part : Fin 3) (i : Fin e) : Bool :=
  let p := edgePair G i
  active p.1 && active p.2 && decide (Simultaneous.swap part (paint p.1) = paint p.2)

def kempeEdges (G : Rotation n e f) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (part : Fin 3) : List (Fin (n+1) × Fin (n+1)) :=
  selectedEdges G (edgeFlag G active paint part)

theorem kempeEdges_le (G : Rotation n e f) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (part : Fin 3) : (kempeEdges G active paint part).length ≤ e :=
  selectedEdges_le G _

private theorem flag_iff (tri : G.Triangulated) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (part : Fin 3) (i : Fin e) :
    edgeFlag G active paint part i = true ↔ (graph G tri active paint part).Adj
      (edgePair G i).1 (edgePair G i).2 := by
  have adj : G.H (edgePair G i).1 (edgePair G i).2 := ⟨(i,false),rfl,rfl⟩
  simp [edgeFlag, activeAdj, adj, and_assoc]

private theorem edgePair_inj (tri : G.Triangulated) {i j : Fin e}
    (eq : ((edgePair G i).1 = (edgePair G j).1 ∧ (edgePair G i).2 = (edgePair G j).2) ∨
      ((edgePair G i).1 = (edgePair G j).2 ∧ (edgePair G i).2 = (edgePair G j).1)) : i = j := by
  rcases eq with ⟨tail, head⟩ | ⟨tail, head⟩
  · exact congrArg Prod.fst (tri.unique (i,false) (j,false) tail head)
  · exact congrArg Prod.fst (tri.unique (i,false) (j,true) tail head)

theorem selectedEdges_valid (tri : G.Triangulated) (K : SimpleGraph (Fin (n+1)))
    (flags : Fin e → Bool) (ambient : ∀ x y, K.Adj x y → G.H x y)
    (chosen : ∀ i, flags i = true ↔ K.Adj (G.tail (i,false)) (G.tail (i,true))) :
    IsSimpleEdgeList K (selectedEdges G flags) := by
  let selected := survivors flags
  let edges := selectedEdges G flags
  have eq : edges = selected.map (edgePair G) := rfl
  change IsSimpleEdgeList K edges
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have mem : edges[j] ∈ selected.map (edgePair G) := List.getElem_mem hj
    obtain ⟨i,_,pair⟩ := List.mem_map.mp mem
    rw [← pair]
    exact tri.noLoop (i,false)
  · intro i j ij hj
    have hi := ij.trans hj
    let u := selected[i]'(by rw [eq, List.length_map] at hi; exact hi)
    let v := selected[j]'(by rw [eq, List.length_map] at hj; exact hj)
    have first : edges[i] = edgePair G u := by simp [u, eq]
    have second : edges[j] = edgePair G v := by simp [v, eq]
    rw [first, second]
    intro same
    have sameIndex : u = v := edgePair_inj tri same
    have nd : selected.Nodup := (List.nodup_finRange _).filter _
    exact (Nat.ne_of_lt ij) (nd.getElem_inj_iff.mp sameIndex)
  · intro x y
    constructor
    · intro adj
      obtain ⟨⟨i,b⟩,hx,hy⟩ := ambient x y adj
      have keep : flags i = true := by
        apply (chosen i).mpr
        cases b
        · change G.tail (i,true) = y at hy
          rw [hx,hy]
          exact adj
        · change G.tail (i,false) = y at hy
          rw [hy,hx]
          exact adj.symm
      have mem : edgePair G i ∈ edges := by
        rw [eq]
        exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, keep⟩, rfl⟩
      obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp mem
      refine ⟨j,hj,?_⟩
      rw [atJ]
      cases b
      · exact .inl ⟨hx,hy⟩
      · exact .inr ⟨hy,hx⟩
    · rintro ⟨j,hj,order⟩
      have mem : edges[j] ∈ selected.map (edgePair G) := List.getElem_mem hj
      obtain ⟨i,hi,pair⟩ := List.mem_map.mp mem
      have adj := (chosen i).mp (List.mem_filter.mp hi).2
      rw [← pair] at order
      rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact adj
      · exact adj.symm

theorem kempeEdges_valid (tri : G.Triangulated) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Outside.Color) (part : Fin 3) :
    IsSimpleEdgeList (graph G tri active paint part) (kempeEdges G active paint part) :=
  selectedEdges_valid tri _ _ (fun _ _ h => ((graph_adj.mp h).1).1)
    (flag_iff tri active paint part)

structure PaintAt (s : State) (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Outside.Color) : Prop where
  mask : ∀ x, (s.arrs 400)[x.val]? = some (active x).toNat
  colors : ∀ x, (s.arrs 401)[x.val]? = some (paint x).val

private def swapped (part : Fin 3) (x : Expr) : Expr :=
  let hi := .op .div x (.const 2)
  let lo := .op .mod x (.const 2)
  let flip := fun y => Expr.op .sub (.const 1) y
  .op .add (.op .mul (.const 2) (if part.val = 0 then hi else flip hi))
    (if part.val = 1 then lo else flip lo)

private theorem swap_bits : ∀ (t : Fin 3) (x : Outside.Color),
    2*(if t.val = 0 then x.val/2 else 1-x.val/2) + (if t.val = 1 then x.val%2 else 1-x.val%2) =
      (Simultaneous.swap t x).val := by decide

private def includeEdge (part : Fin 3) : Expr :=
  .op .mul (.op .mul (.read 400 (.reg 427)) (.read 400 (.reg 428)))
    (.op .eq (swapped part (.read 401 (.reg 427))) (.read 401 (.reg 428)))

private def dataSlot : Expr := .op .add (.const 2) (.op .mul (.const 2) (.reg 426))
private def nextSlot : Expr := .op .add dataSlot (.const 1)
private def recordEdge : Cmd :=
  .seq (.write 420 dataSlot (.reg 427)) (.seq (.write 420 nextSlot (.reg 428))
    (.assign 426 (.op .add (.reg 426) (.const 1))))
private def filterStep (guard : Expr) : Cmd :=
  .seq (.assign 427 (.read 36 (.reg 425))) (.seq (.assign 428 (.read 37 (.reg 425)))
    (.ite guard recordEdge .skip))
private def inputCapacity : Expr := .op .add (.const 2) (.op .mul (.const 2) (.reg 37))

def filterEdgesBy (guard : Expr) : Cmd :=
  .seq (.alloc 420 inputCapacity) (.seq (.assign 425 (.const 0)) (.seq (.assign 426 (.const 0))
    (.seq (forUp 425 (.reg 37) (filterStep guard))
      (.seq (.write 420 (.const 0) (.reg 30)) (.write 420 (.const 1) (.reg 426))))))

def filterEdges (part : Fin 3) : Cmd := filterEdgesBy (includeEdge part)

variable {w : Nat} {s : State} {X Y : Expr} {x y : Nat}

private theorem mul_eval (a : X.eval w s = some x) (b : Y.eval w s = some y) (fit : x*y < 2^w) :
    (Expr.op .mul X Y).eval w s = some (x*y) := (eval_op a b).trans (checkWord_of_lt fit)

private theorem flip_eval (one : 1 < 2^w) (a : X.eval w s = some x) :
    (Expr.op .sub (.const 1) X).eval w s = some (1-x) :=
  (eval_op (eval_const one) a).trans (checkWord_of_lt ((Nat.sub_le _ _).trans_lt one))

private theorem swapped_eval (part : Fin 3) (wide : 4 < 2^w) {c : Outside.Color}
    (input : X.eval w s = some c.val) : (swapped part X).eval w s = some (Simultaneous.swap part c).val := by
  have cFit := Expr.eval_lt input
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  let hi := Expr.op .div X (.const 2)
  let lo := Expr.op .mod X (.const 2)
  have high : hi.eval w s = some (c.val/2) := by
    change (Expr.op .div X (.const 2)).eval w s = _
    rw [eval_op input (eval_const two)]
    simp [BinOp.eval, BinOp.raw, checkWord_of_lt ((Nat.div_le_self _ _).trans_lt cFit)]
  have low : lo.eval w s = some (c.val%2) := by
    change (Expr.op .mod X (.const 2)).eval w s = _
    rw [eval_op input (eval_const two)]
    simp [BinOp.eval, BinOp.raw, checkWord_of_lt ((Nat.mod_lt _ (by decide)).trans two)]
  have high' : (if part.val = 0 then hi else Expr.op .sub (.const 1) hi).eval w s =
      some (if part.val = 0 then c.val/2 else 1-c.val/2) := by
    split
    · exact high
    · exact flip_eval one high
  have low' : (if part.val = 1 then lo else Expr.op .sub (.const 1) lo).eval w s =
      some (if part.val = 1 then c.val%2 else 1-c.val%2) := by
    split
    · exact low
    · exact flip_eval one low
  have total : 2*(if part.val = 0 then c.val/2 else 1-c.val/2) +
      (if part.val = 1 then c.val%2 else 1-c.val%2) < 2^w := by
    rw [swap_bits]
    exact (Simultaneous.swap part c).isLt.trans wide
  have highTwice := mul_eval (eval_const two) high' (show 2*(if part.val = 0 then c.val/2 else 1-c.val/2) < 2^w by omega)
  have result := (eval_op highTwice low').trans (binop_add total)
  rw [swap_bits] at result
  exact result

private theorem bool_mul (wide : 1 < 2^w) {a b : Bool}
    (left : X.eval w s = some a.toNat) (right : Y.eval w s = some b.toNat) :
    (Expr.op .mul X Y).eval w s = some (a && b).toNat := by
  have eq : a.toNat*b.toNat = (a && b).toNat := by cases a <;> cases b <;> rfl
  simpa only [eq] using mul_eval left right (by rw [eq]; exact (Bool.toNat_le _).trans_lt wide)

private theorem read_word {r : Reg} (reg : s.regs r = x) (fit : x < 2^w) :
    (Expr.reg r).eval w s = some x := by simp [reg, fit]

private theorem include_eval {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Outside.Color}
    (part : Fin 3) (i : Fin e) (fit : n+1+2*e+10 < 2^w) (stored : PaintAt s active paint)
    (left : s.regs 427 = (edgePair G i).1.val) (right : s.regs 428 = (edgePair G i).2.val) :
    (includeEdge part).eval w s = some (edgeFlag G active paint part i).toNat := by
  let p := edgePair G i
  have wide : 1 < 2^w := by omega
  have xread := read_word (w := w) left (p.1.isLt.trans (by omega))
  have yread := read_word (w := w) right (p.2.isLt.trans (by omega))
  have a := eval_read xread (stored.mask p.1) ((Bool.toNat_le _).trans_lt wide)
  have b := eval_read yread (stored.mask p.2) ((Bool.toNat_le _).trans_lt wide)
  have c := eval_read xread (stored.colors p.1) (by have := (paint p.1).isLt; omega)
  have d := eval_read yread (stored.colors p.2) (by have := (paint p.2).isLt; omega)
  have color := (eval_op (swapped_eval part (by omega) c) d).trans (binop_eq wide)
  have matchColor : (Expr.op .eq (swapped part (.read 401 (.reg 427))) (.read 401 (.reg 428))).eval w s =
      some (decide (Simultaneous.swap part (paint p.1) = paint p.2)).toNat := by
    by_cases h : Simultaneous.swap part (paint p.1) = paint p.2
    · simpa [h] using color
    · simpa [h, mt Fin.ext h] using color
  exact bool_mul wide (bool_mul wide a b) matchColor

private theorem record_spec {p : List (Fin (n+1) × Fin (n+1))} {u v : Fin (n+1)}
    (fit : n+1+2*e+10 < 2^w) (count : s.regs 426 = p.length) (left : s.regs 427 = u.val)
    (right : s.regs 428 = v.val) (room : p.length < e)
    (prefixAt : PrefixAt s 420 (2+2*e) ([0,0] ++ flatEdges p)) :
    ∃ t, Exec w recordEdge s t 20 ∧ t.regs 426 = p.length+1 ∧
      PrefixAt t 420 (2+2*e) ([0,0] ++ flatEdges (p ++ [(u,v)])) := by
  let addr := 2+2*p.length
  let a := s.writeArr 420 addr u.val
  let b := a.writeArr 420 (addr+1) v.val
  let t := b.setReg 426 (p.length+1)
  have two : 2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have ix : (Expr.reg 426).eval w s = some p.length := read_word count (by omega)
  have lo : dataSlot.eval w s = some addr := (eval_op (eval_const two)
    (mul_eval (eval_const two) ix (by omega))).trans (binop_add (by omega))
  have hi : nextSlot.eval w a = some (addr+1) :=
    (eval_op (show dataSlot.eval w a = some addr from lo) (eval_const one)).trans
      (binop_add (by dsimp [addr]; omega))
  have readL := read_word (w := w) left (u.isLt.trans (by omega))
  have readR : (Expr.reg 428).eval w a = some v.val := read_word right (v.isLt.trans (by omega))
  have loRoom : addr < (s.arrs 420).length := by rw [prefixAt.1]; dsimp [addr]; omega
  have hiRoom : addr+1 < (a.arrs 420).length := by
    simp only [a, State.writeArr_arrs_self, List.length_set, prefixAt.1, addr]
    omega
  have inc : (Expr.op .add (.reg 426) (.const 1)).eval w b = some (p.length+1) :=
    (eval_op (show (Expr.reg 426).eval w b = some p.length from ix) (eval_const one)).trans
      (binop_add (by omega))
  have first : Exec w (.write 420 dataSlot (.reg 427)) s a 7 := .write lo readL loRoom
  have second : Exec w (.write 420 nextSlot (.reg 428)) a b 9 := .write hi readR hiRoom
  have advance : Exec w (.assign 426 (.op .add (.reg 426) (.const 1))) b t 4 := .assign inc
  have len : ([0,0] ++ flatEdges p).length = addr := by simp [addr]; omega
  have h := prefixAt.write_end (by rw [len]; dsimp [addr]; omega) u.val
  rw [len] at h
  have len' : (([0,0] ++ flatEdges p) ++ [u.val]).length = addr+1 := by simp [addr]; omega
  have h' := h.write_end (by rw [len']; dsimp [addr]; omega) v.val
  rw [len'] at h'
  refine ⟨t,first.seq (second.seq advance),rfl,?_⟩
  have output : [0,0] ++ flatEdges (p ++ [(u,v)]) = (([0,0] ++ flatEdges p) ++ [u.val]) ++ [v.val] := by
    simp [flatEdges, List.flatMap_append, List.append_assoc]
  rw [output]
  exact h'.of_arr_eq rfl

private def scanned (G : Rotation n e f) (flags : Fin e → Bool) (i : Nat) :=
  (survivingPrefix flags i).map (edgePair G)

private theorem filter_step {flags : Fin e → Bool} (guard : Expr)
    (i : Fin e) (fit : n+1+2*e+10 < 2^w) (ends : Endpoints s G)
    (fuel : guard.cost ≤ 30)
    (evaluate : ∀ u : State, u.arrs = s.arrs →
      u.regs 427 = (G.tail (i,false)).val → u.regs 428 = (G.tail (i,true)).val →
      guard.eval w u = some (flags i).toNat)
    (cursor : s.regs 425 = i.val)
    (count : s.regs 426 = (scanned G flags i.val).length)
    (prefixAt : PrefixAt s 420 (2+2*e) ([0,0] ++ flatEdges (scanned G flags i.val))) :
    ∃ t time, Exec w (filterStep guard) s t time ∧ time ≤ 70 ∧
      t.regs 426 = (scanned G flags (i.val+1)).length ∧
      PrefixAt t 420 (2+2*e) ([0,0] ++ flatEdges (scanned G flags (i.val+1))) := by
  let p := edgePair G i
  let old := scanned G flags i.val
  let a := s.setReg 427 p.1.val
  let b := a.setReg 428 p.2.val
  have pos := read_word (w := w) cursor (i.isLt.trans (by omega))
  have posA : (Expr.reg 425).eval w a = some i.val := by simpa [a] using pos
  have left : Exec w (.assign 427 (.read 36 (.reg 425))) s a 3 :=
    .assign (eval_read pos (ends.2 (i,false)) (p.1.isLt.trans (by omega)))
  have right : Exec w (.assign 428 (.read 37 (.reg 425))) a b 3 :=
    .assign (eval_read posA (ends.2 (i,true)) (p.2.isLt.trans (by omega)))
  have test := evaluate b rfl (by simp [a,b,p,edgePair]) rfl
  have headroom : old.length < e := by
    have h := survivingPrefix_length flags i.val
    simpa [old, scanned] using h.trans_lt i.isLt
  have prefixB : PrefixAt b 420 (2+2*e) ([0,0] ++ flatEdges old) := prefixAt.of_arr_eq rfl
  cases chosen : flags i with
  | false =>
    have same : scanned G flags (i.val+1) = old := by
      simp [scanned, survivingPrefix_succ, chosen, old]
    rw [chosen] at test
    refine ⟨b,3+(3+(guard.cost+1)),left.seq (right.seq (.ite_false test (.skip b))),
      by omega,?_,?_⟩
    · simpa [b,a,same] using count
    · rw [same]; exact prefixB
  | true =>
    have next : scanned G flags (i.val+1) = old ++ [p] := by
      simp [scanned, survivingPrefix_succ, chosen, old, p]
    have countB : b.regs 426 = old.length := by simpa [b,a,old] using count
    obtain ⟨t,run,current,prefixT⟩ := record_spec (u := p.1) (v := p.2)
      fit countB (by simp [b,a]) rfl headroom prefixB
    rw [chosen] at test
    refine ⟨t,3+(3+(guard.cost+20)),left.seq (right.seq (.ite_true test (by decide) run)),
      by omega,?_,?_⟩
    · simpa [next] using current
    · rw [next]; exact prefixT

theorem filter_edges_by (guard : Expr) (flags : Fin e → Bool)
    (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1) (ends : Endpoints s G)
    (fuel : guard.cost ≤ 30)
    (evaluate : ∀ (i : Fin e) (u : State), (∀ j, j ≠ 420 → u.arrs j = s.arrs j) →
      u.regs 427 = (G.tail (i,false)).val → u.regs 428 = (G.tail (i,true)).val →
      guard.eval w u = some (flags i).toNat) :
    ∃ t time, Exec w (filterEdgesBy guard) s t time ∧ time ≤ 100*(e+1) ∧
      (∃ extra, t.arrs 420 = [n+1,(selectedEdges G flags).length] ++
        flatEdges (selectedEdges G flags) ++ extra) ∧
      (∀ j : Arr, j ≠ 420 → t.arrs j = s.arrs j) ∧ t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  let done := scanned G flags
  let cap := 2+2*e
  let a := s.setArr 420 (List.replicate cap 0)
  let first := a.setReg 425 0
  let initial := first.setReg 426 0
  let Inv (i : Nat) (t : State) : Prop :=
    t.regs 425 = i ∧ t.regs 426 = (done i).length ∧
      PrefixAt t 420 cap ([0,0] ++ flatEdges (done i)) ∧
      (∀ j : Arr, j ≠ 420 → t.arrs j = s.arrs j) ∧ t.regs 30 = n+1 ∧ t.regs 37 = e
  have init : Inv 0 initial := by
    have empty : done 0 = [] := by simp [done, scanned, survivingPrefix]
    refine ⟨rfl, by simp [initial,empty], ?_, ?_, size, ends.1⟩
    · rw [empty]
      change PrefixAt a 420 cap [0,0]
      have two : 2 ≤ cap := by dsimp [cap]; omega
      refine ⟨by simp [a], two, ?_⟩
      simp [a, List.take_replicate, show min 2 cap = 2 from Nat.min_eq_left two]
    · intro j h
      exact State.setArr_arrs_ne _ _ h
  have test (i : Nat) (_ : i ≤ e) (u : State) (h : Inv i u) :
      u.regs 425 = i ∧ (Expr.reg 37).eval w u = some e :=
    ⟨h.1,read_word h.2.2.2.2.2 (by omega)⟩
  have step : ∀ i < e, ⦃Inv i⦄[w] filterStep guard
      ⦃fun t => Inv (i+1) (t.setReg 425 (i+1)) ∧ t.regs 425 = i⦄ ≤ fun _ => 70 := by
    rintro i hi u ⟨cursor,count,pref,frame,order,edges⟩
    have graphEnds : Endpoints u G := by
      refine ⟨edges,fun d => ?_⟩
      rw [frame _ (by split <;> decide)]
      exact ends.2 d
    obtain ⟨t,time,run,bound,count',pref'⟩ :=
      filter_step guard ⟨i,hi⟩ fit graphEnds fuel
        (fun t same left right => evaluate ⟨i,hi⟩ t
          (fun j ne => (congrFun same j).trans (frame j ne)) left right) cursor count pref
    have rkept (j : Reg) (h426 : j ≠ 426) (h427 : j ≠ 427) (h428 : j ≠ 428) : t.regs j = u.regs j := by
      apply run.regs_eq_of_not_mem_writtenRegs
      simp [filterStep, recordEdge, Cmd.writtenRegs, h426, h427, h428]
    refine ⟨t,time,run,bound,⟨rfl,?_,pref'.of_arr_eq rfl,?_,?_,?_⟩,?_⟩
    · simpa using count'
    · intro j h
      have stable := run.arrs_eq_of_not_mem_writtenArrs (a := j) (by
        simp [filterStep, recordEdge, Cmd.writtenArrs, h])
      exact stable.trans (frame j h)
    · simpa using (rkept 30 (by decide) (by decide) (by decide)).trans order
    · simpa using (rkept 37 (by decide) (by decide) (by decide)).trans edges
    · exact (rkept 425 (by decide) (by decide) (by decide)).trans cursor
  obtain ⟨u,k,loop,time,_,count,pref,frame,order,edges⟩ :=
    Triple.forUp_const Inv e 70 (by omega) (by omega) test step _ init
  have full : done e = selectedEdges G flags := by
    simp [done, scanned, survivingPrefix, selectedEdges, survivors, List.take_of_length_le]
  rw [full] at count pref
  let selected := selectedEdges G flags
  let withOrder := u.writeArr 420 0 (n+1)
  let t := withOrder.writeArr 420 1 selected.length
  have len : selected.length ≤ e := selectedEdges_le G flags
  have one : 1 < 2^w := by omega
  have zero : 0 < 2^w := by omega
  have two : 2 < 2^w := by omega
  have capValue : inputCapacity.eval w s = some cap :=
    (eval_op (eval_const two) (mul_eval (eval_const two) (read_word ends.1 (by omega)) (by omega))).trans
      (binop_add (by omega))
  have alloc : Exec w (.alloc 420 inputCapacity) s a (5+cap) := .alloc capValue
  have startCursor : Exec w (.assign 425 (.const 0)) a first 2 := exec_setc zero
  have startCount : Exec w (.assign 426 (.const 0)) first initial 2 := exec_setc zero
  have writeOrder : Exec w (.write 420 (.const 0) (.reg 30)) u withOrder 3 :=
    .write (eval_const zero) (read_word order (by omega)) (by rw [pref.1]; dsimp [cap]; omega)
  have writeCount : Exec w (.write 420 (.const 1) (.reg 426)) withOrder t 3 :=
    .write (eval_const one) (read_word count (by omega)) (by
      simp only [withOrder, State.writeArr_arrs_self, List.length_set, pref.1, cap]
      omega)
  have run : Exec w (filterEdgesBy guard) s t (5+cap+(2+(2+(k+(3+3))))) :=
    alloc.seq (startCursor.seq (startCount.seq (loop.seq (writeOrder.seq writeCount))))
  have stored := (pref.write_existing 0 (n+1)).write_existing 1 selected.length
  change PrefixAt t 420 cap ([n+1,selected.length] ++ flatEdges selected) at stored
  refine ⟨t,_,run,?_,?_,?_,order.trans size.symm,edges.trans ends.1.symm⟩
  · change k ≤ 3 + e*77 at time
    dsimp [cap]
    omega
  · let extra := (t.arrs 420).drop ([n+1,selected.length] ++ flatEdges selected).length
    refine ⟨extra,?_⟩
    have eq := List.take_append_drop ([n+1,selected.length] ++ flatEdges selected).length (t.arrs 420)
    rw [stored.2.2] at eq
    exact eq.symm
  · intro j h
    exact (State.writeArr_arrs_ne _ _ _ h).trans ((State.writeArr_arrs_ne _ _ _ h).trans (frame j h))

theorem filter_edges {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Outside.Color}
    (part : Fin 3) (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1)
    (ends : Endpoints s G) (colors : PaintAt s active paint) :
    ∃ t time, Exec w (filterEdges part) s t time ∧ time ≤ 100*(e+1) ∧
      (∃ extra, t.arrs 420 = [n+1,(kempeEdges G active paint part).length] ++
        flatEdges (kempeEdges G active paint part) ++ extra) ∧
      (∀ j : Arr, j ≠ 420 → t.arrs j = s.arrs j) ∧ t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  refine filter_edges_by (includeEdge part) (edgeFlag G active paint part) fit size ends
    (by fin_cases part <;> decide) ?_
  intro i u keep left right
  exact include_eval part i fit
    ⟨fun x => by rw [keep 400 (by decide)]; exact colors.mask x,
     fun x => by rw [keep 401 (by decide)]; exact colors.colors x⟩ left right

end DFlat.Ram.Physical.KempeGraph
