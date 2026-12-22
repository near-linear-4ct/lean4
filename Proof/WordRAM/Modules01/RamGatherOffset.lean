import RamRingGather

/-! Load the selected ring record's header, then gather its view. -/
namespace DFlat.Ram.Pattern
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def recordBase : Expr := .op .mul (.const 40) (.reg 481)
private def lengthSlot : Expr := .op .add recordBase (.const 1)
private def verticesSlot : Expr := .op .add recordBase (.const 2)

def gatherOffset : Cmd :=
  .seq (.assign 480 (.read 403 recordBase))
    (.seq (.assign 479 (.read 403 lengthSlot)) (.seq (.assign 478 verticesSlot) ringGather))

theorem ram_gather_offset {N M K w : Nat} {s : State} (i : Fin M) (id : Fin K)
    (xs : List (Fin N)) (paint : Fin N → Outside.Color) (lab : Fin 3 → Fin N → Nat)
    (short : xs.length ≤ 18) (cursor : s.regs 481 = i.val)
    (idAt : (s.arrs 403)[40*i.val]? = some id.val)
    (lenAt : (s.arrs 403)[40*i.val+1]? = some xs.length)
    (boundary : ∀ j : Fin xs.length, (s.arrs 403)[40*i.val+2+j.val]? = some xs[j.val].val)
    (colors : ∀ x, (s.arrs 401)[x.val]? = some (paint x).val)
    (labels : ∀ t x, (s.arrs (413+t.val))[x.val]? = some (lab t x))
    (labFit : ∀ t x, lab t x < N) (fit : N+40*M+K+100 < 2^w) :
    ∃ t time, Exec w gatherOffset s t time ∧ time ≤ 5020 ∧
      t.regs 478 = 40*i.val+2 ∧ t.regs 479 = xs.length ∧ t.regs 480 = id.val ∧
      t.arrs 460 = (xs.map paint).map Fin.val ∧ (∀ j : Fin 3, t.arrs (461+j.val) = xs.map (lab j)) ∧
      (∀ a : Arr, (a < 460 ∨ 463 < a) → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 94 → r ≠ 478 → r ≠ 479 → r ≠ 480 → t.regs r = s.regs r := by
  let a := s.setReg 480 id.val
  let b := a.setReg 479 xs.length
  let initial := b.setReg 478 (40*i.val+2)
  have ix := i.isLt
  have base (u : State) (pos : u.regs 481 = i.val) : recordBase.eval w u = some (40*i.val) := by
    have index : (Expr.reg 481).eval w u = some i.val := by
      simp [pos,show i.val < 2^w by omega]
    exact (eval_op (eval_const (by omega)) index).trans (checkWord_of_lt (by omega))
  have idRun : Exec w (.assign 480 (.read 403 recordBase)) s a 5 :=
    .assign (eval_read (base s cursor) idAt (id.isLt.trans (by omega)))
  have baseA := base a (by simpa [a] using cursor)
  have lenSlot : lengthSlot.eval w a = some (40*i.val+1) :=
    (eval_op baseA (eval_const (by omega))).trans (binop_add (by omega))
  have lenRun : Exec w (.assign 479 (.read 403 lengthSlot)) a b 7 :=
    .assign (eval_read lenSlot lenAt (by omega))
  have baseB := base b (by simpa [a,b] using cursor)
  have offset : verticesSlot.eval w b = some (40*i.val+2) :=
    (eval_op baseB (eval_const (by omega))).trans (binop_add (by omega))
  have offsetRun : Exec w (.assign 478 verticesSlot) b initial 6 := .assign offset
  have gatherFit : N+40+initial.regs 478 < 2^w := by
    change N+40+(40*i.val+2) < 2^w
    omega
  obtain ⟨t,k,run,bound,output,tag,arrs,regs⟩ := ram_ring_gather (s := initial)
    xs paint lab short rfl boundary colors labels labFit gatherFit
  refine ⟨t,_,idRun.seq (lenRun.seq (offsetRun.seq run)),by omega,?_,?_,?_,output,tag,arrs,?_⟩
  · exact regs 478 (by decide)
  · exact regs 479 (by decide)
  · exact regs 480 (by decide)
  · intro r loop outLenAt outLen outId
    rw [regs r loop]
    simp [initial,b,a,outLenAt,outLen,outId]

end DFlat.Ram.Pattern
