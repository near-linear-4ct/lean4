import RamCellDownStep
import RamReverseOrder
import RamCellCursor

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Recurrence.Tree DFlat.Outside

def reverseSweep (out : Arr) (body : Cmd) : Cmd :=
  .seq (.alloc out (.reg 691)) (.seq (.assign 792 (.const 0))
    (forUp 792 (.op .add (.reg 692) (.const 1)) body))

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} {o : Ordered G ds s} {plans : Plans n ds} {out : Arr}

def colorsWritten (out : Arr) (u : State) (c : Part n ds) (paint : Palette n) : Prop :=
  ∀ x ∈ c.own, (u.arrs out)[x.val]? = some (paint x).val

def agreesWithParents (o : Ordered G ds s) (c : Part n ds) (paint : Palette n)
    (colors : Part n ds → Palette n) : Prop :=
  ∀ parent ∈ o.cells, ∀ i ∈ parent.kids, c.key = some i →
    ∀ x ∈ i.val.map G.tail, paint x = colors parent x

def DoneReverse (o : Ordered G ds s) (plans : Plans n ds) (out : Arr) (p : ℕ)
    (u : State) (colors : Part n ds → Palette n) : Prop :=
  ∀ (j : Fin o.cellPostorder.reverse.length), j.val < p →
    let c := o.cellPostorder.reverse.get j
    LocalPaint G o.domains c plans (colors c) ∧ agreesWithParents o c (colors c) colors ∧
      colorsWritten out u c (colors c)

def ColorStep (o : Ordered G ds s) (w : ℕ) (plans : Plans n ds) (out : Arr)
    (body : Cmd) (cost : ℕ → ℕ) (Inv : State → Prop) : Prop :=
  ∀ (j : Fin o.cellPostorder.reverse.length) (u : State) (colors : Part n ds → Palette n),
    let c := o.cellPostorder.reverse.get j
    Inv u → u.regs 792 = j.val → (u.arrs out).length = n+1 →
    (∀ parent ∈ o.cells, ∀ i ∈ parent.kids, c.key = some i →
      LocalPaint G o.domains parent plans (colors parent) ∧ colorsWritten out u parent (colors parent)) →
    ∃ t time paint, Exec w body u t time ∧ time ≤ cost j.val ∧
      Inv (t.setReg 792 (j.val+1)) ∧ t.regs 792 = j.val ∧ (t.arrs out).length = n+1 ∧
      LocalPaint G o.domains c plans paint ∧ agreesWithParents o c paint colors ∧
      colorsWritten out t c paint ∧ ∀ x : Fin (n+1), x ∉ c.own →
        (t.arrs out)[x.val]? = (u.arrs out)[x.val]?

private theorem reverse_step_invariant (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (j : Fin o.cellPostorder.reverse.length) (colors : Part n ds → Palette n) {u t : State}
    (done : DoneReverse o plans out j.val u colors) (paint : Palette n)
    (valid : LocalPaint G o.domains (o.cellPostorder.reverse.get j) plans paint)
    (agreement : agreesWithParents o (o.cellPostorder.reverse.get j) paint colors)
    (written : colorsWritten out t (o.cellPostorder.reverse.get j) paint)
    (other : ∀ x : Fin (n+1), x ∉ (o.cellPostorder.reverse.get j).own →
      (t.arrs out)[x.val]? = (u.arrs out)[x.val]?) :
    ∃ new, DoneReverse o plans out (j.val+1) (t.setReg 792 (j.val+1)) new := by
  classical
  let ord := o.cellPostorder.reverse
  let c := ord.get j
  let new (a : Part n ds) := if a = c then paint else colors a
  have perm := o.reverse_perm apart
  have nodup := o.reverse_nodup apart
  have parentBefore := o.reverse_parent_before tri obs free apart
  refine ⟨new,?_⟩
  intro k active
  by_cases earlier : k.val < j.val
  · have distinct : ord.get k ≠ c := fun eq => (Nat.ne_of_lt earlier) (congrArg Fin.val (nodup.get_inj_iff.mp eq))
    have newAt : new (ord.get k) = colors (ord.get k) := ite_eq_right distinct
    have old := done k earlier
    have cellMem := perm.mem_iff.mp (List.get_mem ord k)
    change LocalPaint G o.domains (ord.get k) plans (new (ord.get k)) ∧
      agreesWithParents o (ord.get k) (new (ord.get k)) new ∧ colorsWritten out (t.setReg 792 (j.val+1)) (ord.get k) (new (ord.get k))
    rw [newAt]
    refine ⟨old.1,?_,?_⟩
    · intro a ha i kid key x hx
      obtain ⟨r,prior,eq⟩ := parentBefore k a ha i kid key
      have different : a ≠ c := fun h => (Nat.ne_of_lt (prior.trans earlier))
        (congrArg Fin.val (nodup.get_inj_iff.mp (eq.trans h)))
      have same : new a = colors a := ite_eq_right different
      rw [same]
      exact old.2.1 a ha i kid key x hx
    · intro x hx
      have notOwned : x ∉ c.own := fun h => distinct (o.decomposition.unique_own cellMem
        (perm.mem_iff.mp (List.get_mem ord j)) hx h)
      exact (other x notOwned).trans (old.2.2 x hx)
  · have eq : k = j := Fin.ext (by omega)
    subst k
    change LocalPaint G o.domains c plans (new c) ∧
      agreesWithParents o c (new c) new ∧ colorsWritten out (t.setReg 792 (j.val+1)) c (new c)
    rw [show new c = paint from ite_eq_left rfl]
    refine ⟨valid,?_,written⟩
    intro a ha i kid key x hx
    obtain ⟨r,prior,eq⟩ := parentBefore j a ha i kid key
    have different : a ≠ c := fun h =>
      (Nat.ne_of_lt prior) (congrArg Fin.val (nodup.get_inj_iff.mp (eq.trans h)))
    rw [show new a = colors a from ite_eq_right different]
    exact agreement a ha i kid key x hx

theorem ram_reverse_sweep (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds)
    (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (plans : Plans n ds) (out : Arr) (body : Cmd) (cost : ℕ → ℕ) (Inv : State → Prop) {base : State}
    (orderAt : base.regs 691 = n+1) (ringAt : ∀ u, Inv u → u.regs 692 = ds.length)
    (init : Inv ((base.setArr out (List.replicate (n+1) 0)).setReg 792 0))
    (fit : n+1+ds.length+20 < 2^w) (process : ColorStep o w plans out body cost Inv) :
    ∃ (t : State) (time : ℕ) (paint : Palette n), Exec w (reverseSweep out body) base t time ∧ Coloring G.H paint ∧
      t.arrs out = List.ofFn (fun x => (paint x).val) ∧ Inv t ∧
      time ≤ n+15+∑ j ∈ Finset.range (ds.length+1), (9+cost j) := by
  let ord := o.cellPostorder.reverse
  let N := ds.length+1
  have len : ord.length = N := by simp [ord,N,o.cell_postorder_length]
  have perm := o.reverse_perm apart
  let I (z : ℕ) (u : State) :=
    u.regs 792 = z ∧ Inv u ∧ (u.arrs out).length = n+1 ∧
    ∃ colors : Part n ds → Palette n, DoneReverse o plans out z u colors
  let a := base.setArr out (List.replicate (n+1) 0)
  let b := a.setReg 792 0
  have start : I 0 b := ⟨by simp [b],init,by simp [a,b],fun _ _ => 0,fun _ h => by omega⟩
  have test (p : ℕ) (_ : p ≤ N) (u : State) (h : I p u) :
      u.regs 792 = p ∧ (Expr.op .add (.reg 692) (.const 1)).eval w u = some N :=
    ⟨h.1,LookupEval.add (LookupEval.reg (ringAt u h.2.1) (by omega)) (eval_const (by omega))
      (show ds.length+1 < 2^w by omega)⟩
  have step : ∀ p < N, ⦃I p⦄[w] body ⦃fun t => I (p+1) (t.setReg 792 (p+1)) ∧ t.regs 792 = p⦄ ≤ fun _ => cost p := by
    rintro p hp u ⟨atP,inv,cap,colors,done⟩
    let j : Fin ord.length := ⟨p,len.symm ▸ hp⟩
    let c := ord.get j
    have parentReady (a : Part n ds) (ha : a ∈ o.cells) (i : Label ds) (kid : i ∈ a.kids) (key : c.key = some i) :
        LocalPaint G o.domains a plans (colors a) ∧ colorsWritten out u a (colors a) := by
      obtain ⟨k,lt,eq⟩ := o.reverse_parent_before tri obs free apart j a ha i kid key
      have earlier := done k lt
      dsimp only at earlier
      rw [eq] at earlier
      exact ⟨earlier.1,earlier.2.2⟩
    obtain ⟨t,time,paint,run,tm,invT,pos,capT,valid,agreement,written,other⟩ := process j u colors inv atP cap parentReady
    exact ⟨t,time,run,tm,⟨by simp,invT,capT,reverse_step_invariant o tri obs free apart j colors
      done paint valid agreement written other⟩,pos⟩
  obtain ⟨t,time,loop,tm,_,inv,cap,colors,done⟩ := Triple.forUp_sum I N cost (by omega) (by dsimp [N]; omega)
    test step b start
  have finished (c : Part n ds) (hc : c ∈ o.cells) :
      LocalPaint G o.domains c plans (colors c) ∧ agreesWithParents o c (colors c) colors ∧
        colorsWritten out t c (colors c) := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr hc)
    have yes := done ⟨j,hj⟩ (len ▸ hj)
    dsimp only at yes
    rwa [show ord.get ⟨j,hj⟩ = c from eq] at yes
  let paint := o.decomposition.paste (fun c _ => colors c)
  have proper := o.decomposition.paste_coloring tri cuts apart (fun c _ => colors c)
    (fun c hc => (finished c hc).1.1) (fun c hc p hp i k kid => (finished c hc).2.1 p hp i kid k)
  have output : t.arrs out = List.ofFn (fun x => (paint x).val) := by
    apply List.ext_getElem
    · simpa using cap
    · intro j hj hl
      let x : Fin (n+1) := ⟨j,cap ▸ hj⟩
      let c := o.decomposition.owner x
      obtain ⟨hc,own⟩ := o.decomposition.owner_spec x
      have value := (finished c hc).2.2 x own
      change (t.arrs out)[j]? = some (paint x).val at value
      rw [List.getElem?_eq_getElem hj] at value
      rw [List.getElem_ofFn]
      exact Option.some.inj value
  have boot : Exec w (.alloc out (.reg 691)) base a (1+(n+1)) :=
    .alloc (LookupEval.reg orderAt (by omega))
  have seed : Exec w (.assign 792 (.const 0)) a b 2 := exec_setc (by omega)
  change time ≤ 5+∑ j ∈ Finset.range N, (9+cost j) at tm
  exact ⟨t,(1+(n+1))+(2+time),paint,boot.seq (seed.seq loop),proper,output,inv,by dsimp [N] at tm; omega⟩

end DFlat.Ram.Peel
