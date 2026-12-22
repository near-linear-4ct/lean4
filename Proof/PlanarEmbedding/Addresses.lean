module

public import Place

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def vertexBase := Expr.read 307 getRep
def wordBase := Expr.read 308 getRep
def labelIdx := Expr.read 303 (.reg 90)
def rowStart := Expr.read 304 (.reg 90)
def globalIndex := Expr.op .add vertexBase labelIdx
def offsetIndex := Expr.op .add wordBase (.op .add labelIdx (.const 2))
def terminalIndex := Expr.op .add wordBase (.op .add cnt (.const 2))
def adjIndex := Expr.op .add wordBase
  (.op .add (.op .add cnt (.const 3)) (.op .add rowStart (.reg 94)))
def origStart := Expr.read inArr (.op .add (.reg 90) (.const 2))
def readEntry := Expr.read 303 (.read inArr
  (.op .add (.op .add header (.const 3)) (.op .add origStart (.reg 94))))

def writeEntry := Cmd.write 311 adjIndex readEntry
def writeHeader := Cmd.seq (.write 310 globalIndex (.reg 90))
  (.seq (.write 311 wordBase cnt)
    (.seq (.write 311 (.op .add wordBase (.const 1)) (.op .div vol (.const 2)))
      (.seq (.write 311 offsetIndex rowStart) (.write 311 terminalIndex vol))))

def writeVertex := Cmd.seq writeHeader
  (.seq (.assign 94 (.const 0)) (forUp 94 degree writeEntry))
def packProgram := Cmd.seq (.alloc 310 header) (.seq (.alloc 311 (.reg 93))
  (.seq (.assign 90 (.const 0)) (forUp 90 header writeVertex)))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {v : Fin n} {w : ℕ} {a : State}

structure Layout (G : SimpleGraph (Fin n)) (r : Rows n) (R : Fin n → Fin n) (a : State) : Prop where
  state : RowsState G r R n a
  catalog : Catalog R r n a
  vi : (a.arrs 310).length = (inverse R).length
  payload : (a.arrs 311).length = (packed R r).length

theorem Layout.change {t : State} (h : Layout G r R a) (mem : ∀ j : ℕ, j < 310 → t.arrs j = a.arrs j)
    (regs : ∀ j : ℕ, 91 ≤ j → j ≤ 93 → t.regs j = a.regs j)
    (left : (t.arrs 310).length = (a.arrs 310).length)
    (right : (t.arrs 311).length = (a.arrs 311).length) : Layout G r R t := by
  have p := h.catalog
  refine ⟨h.state.equal (fun i hi => mem i (by omega)),⟨(regs _ (by decide) (by decide)).trans p.num,
    (regs _ (by decide) (by decide)).trans p.pos,(regs _ (by decide) (by decide)).trans p.dest,
    ?_,?_⟩,left.trans h.vi,right.trans h.payload⟩
  · intro j lo hi;rw [mem j (by omega)];exact p.sizes j lo hi
  · rw [mem 305 (by decide),mem 306 (by decide),mem 307 (by decide),mem 308 (by decide),mem 309 (by decide)]
    exact p.atKey

theorem address_fits (room : Room w r) {i x : ℕ} (cell : (packed R r)[i]? = some x) : i < 2^w := by
  have pos := fit_index cell
  rw [packed_size] at pos
  have := start_bound R r (Nat.le_refl _)
  have := room.large
  omega

theorem getRep_eval (room : Room w r) (d : Layout G r R a) (atV : a.regs 90 = v.val) :
    getRep.eval w a = some (R v).val := by
  have := room.large
  exact eval_read (by simp [atV,show v.val < 2^w by omega]) (d.state.label.atLabel v) (by omega)

theorem vertexCells (room : Room w r) (d : Layout G r R a) (atV : a.regs 90 = v.val) :
    globalIndex.eval w a = some (position R v) ∧
    wordBase.eval w a = some (start R r (R v).val) ∧
    cnt.eval w a = some (size R (R v)) ∧
    vol.eval w a = some (degreeSum R r n (R v)) ∧
    offsetIndex.eval w a = some (shift R r (R v) (index R v+2)) ∧
    rowStart.eval w a = some (localOffset R r v) ∧
    terminalIndex.eval w a = some (shift R r (R v) (size R (R v)+2)) := by
  have := room.large
  have ix := fit_index (inverse_at R v)
  rw [inverse_size] at ix
  obtain ⟨h0,h1,h2,h3⟩ := header_cells R r v
  have a2 := address_fits room h2
  have a3 := address_fits room h3
  unfold shift at a2 a3
  have rep := getRep_eval room d atV
  obtain ⟨_,_,iv,iw,_⟩ := d.catalog.atKey (R v) (R v).isLt (block_active R v)
  have wb : wordBase.eval w a = some (start R r (R v).val) := eval_read rep iw (by omega)
  have vb : vertexBase.eval w a = some (base R (R v).val) := eval_read rep iv (by omega)
  have id : (Expr.reg 90).eval w a = some v.val := by simp [atV,show v.val < 2^w by omega]
  have j : labelIdx.eval w a = some (index R v) :=
    eval_read id (d.state.localId _ v.isLt) (by omega)
  have count : cnt.eval w a = some (size R (R v)) :=
    eval_read rep (d.state.countAt (R v)) (show size R (R v) < 2^w by omega)
  have bound := degree_bound R r n (R v)
  have lim := offset_le R r v
  have two := eval_const (s := a) (show 2 < 2^w by omega)
  exact ⟨(eval_op vb j).trans (binop_add (by omega)),wb,count,
    eval_read rep (d.state.volAt _) (by omega),
    (eval_op wb ((eval_op j two).trans (binop_add (by omega)))).trans (binop_add (by omega)),
    eval_read id (d.state.localStart _ v.isLt) (by omega),
    (eval_op wb ((eval_op count two).trans (binop_add (by omega)))).trans (binop_add (by omega))⟩

theorem degree_eval (room : Room w r) (d : Layout G r R a) (atV : a.regs 90 = v.val) :
    degree.eval w a = some (r v).length := by
  have lo := readOffset room d.state.input atV 0 (by decide) v.isLt.le
  have hi := readOffset room d.state.input atV 1 (by decide) v.isLt
  have lim := offset_mono r v.isLt
  rw [offset_last,show offset r v.val.succ = _ from offset_step r v] at lim
  have := room.large
  have op := eval_op (bop := .sub) hi lo
  rw [offset_step] at op
  exact op.trans (by simp [BinOp.eval,BinOp.raw,show (r v).length < 2^w by omega])

theorem entry_eval (room : Room w r) (d : Layout G r R a) (adj : IsAdjListFamily G r)
    (atV : a.regs 90 = v.val) {j : ℕ} (hj : j < (r v).length) (atJ : a.regs 94 = j) :
    adjIndex.eval w a = some (address R r v j) ∧
    readEntry.eval w a = some (rename R (r v)[j]) := by
  have := room.large
  obtain ⟨_,wb,c,_,_,lo,_⟩ := vertexCells room d atV
  have pos := address_fits room (entry_cell R r v hj)
  unfold address shift at pos
  have cur : (Expr.reg 94).eval w a = some j := by simp [atJ,show j < 2^w by omega]
  have cap := offset_mono r (show v.val+1 ≤ n from v.isLt)
  rw [offset_last,offset_step] at cap
  have e3 := eval_const (s := a) (show 3 < 2^w by omega)
  have index := (eval_op (bop := .add)
    ((eval_op c e3).trans (binop_add (by omega)))
    ((eval_op lo cur).trans (binop_add (by omega)))).trans (binop_add (by omega))
  refine ⟨(eval_op wb index).trans (binop_add (by omega)),?_⟩
  have raw : (encode r)[n+3+(offset r v.val+j)]? = some (r v)[j] := by
    have p := row_read r v
    unfold decodeRow at p
    rw [show (encode r)[0]? = some n from rfl,offset_read r v v.isLt.le,
        show v.val+3 = v.val+1+2 from rfl,offset_read r (v.val+1) v.isLt,offset_step] at p
    have x := congrArg (fun l => l[j]?) p
    simpa only [Option.getD_some,Nat.add_sub_cancel_left,List.getElem?_take,
      ite_eq_left hj,List.getElem?_drop,List.getElem?_eq_getElem hj] using x
  obtain ⟨u,hu,_,_,same⟩ := neighbor d.state.label adj (List.getElem_mem hj)
  have valid : (a.arrs inArr)[n+3+(offset r v.val+j)]? = some u.val := by
    rw [d.state.input,hu];exact raw
  have q := (eval_op (bop := .add)
    ((eval_op (readN room d.state.input) e3).trans (binop_add (by omega)))
    ((eval_op (readOffset room d.state.input atV 0 (by decide) v.isLt.le) cur).trans
      (binop_add (by simp;omega)))).trans (binop_add (by simp;omega))
  have bound := Nat.lt_of_lt_of_le (local_lt R u) (count_bound R n _)
  rw [same]
  exact eval_read (eval_read q valid (by omega)) (d.state.localId _ u.isLt) (by omega)

end DFlat.Ram.Parts
