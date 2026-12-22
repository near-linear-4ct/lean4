module

public import ComponentRows

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def getRep := Expr.read 300 (.reg 90)
def degree := Expr.op .sub (.read inArr (.op .add (.reg 90) (.const 3)))
  (.read inArr (.op .add (.reg 90) (.const 2)))
def cnt := Expr.read 301 getRep
def vol := Expr.read 302 getRep

def advance : Cmd := .seq (.write 303 (.reg 90) cnt)
  (.seq (.write 304 (.reg 90) vol)
    (.seq (.write 301 getRep (.op .add cnt (.const 1)))
      (.write 302 getRep (.op .add vol degree))))

def countProgram := Cmd.seq (.alloc 301 header)
  (.seq (.alloc 302 header) (.seq (.alloc 303 header)
    (.seq (.alloc 304 header) (.seq (.assign 90 (.const 0)) (forUp 90 header advance)))))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Rows n} {R : Fin n → Fin n}
  {u a t : State} {w : ℕ} {k : ℕ}

structure Room (w : ℕ) (r : Rows n) : Prop where
  large : 5*n+(entries r).length+10 < 2^w

structure RowsState (G : SimpleGraph (Fin n)) (r : Rows n) (R : Fin n → Fin n)
    (k : ℕ) (a : State) : Prop where
  input : a.arrs inArr = encode r
  label : Labels G R a
  cSize : (a.arrs 301).length = n
  vSize : (a.arrs 302).length = n
  iSize : (a.arrs 303).length = n
  oSize : (a.arrs 304).length = n
  countAt : ∀ b : Fin n, (a.arrs 301)[b.val]? = some (count R k b)
  volAt : ∀ b : Fin n, (a.arrs 302)[b.val]? = some (degreeSum R r k b)
  localId : ∀ v : Fin n, v.val < k → (a.arrs 303)[v.val]? = some (index R v)
  localStart : ∀ v : Fin n, v.val < k → (a.arrs 304)[v.val]? = some (localOffset R r v)

theorem readN (room : Room w r) (h : a.arrs inArr = encode r) : header.eval w a = some n := by
  have := room.large
  simp [header,Expr.eval,checkWord,h,encode,show 0 < 2^w by omega,show n < 2^w by omega]

theorem readOffset (room : Room w r) (h : a.arrs inArr = encode r)
    {j : ℕ} (hj : a.regs 90 = j) (p : ℕ) (hp : p ≤ 1) (le : j+p ≤ n) :
    (Expr.read inArr (.op .add (.reg 90) (.const (p+2)))).eval w a = some (offset r (j+p)) := by
  have := room.large
  have atEnd := offset_mono r le
  rw [offset_last] at atEnd
  have q : (Expr.reg 90).eval w a = some j := by simp [hj,show j < 2^w by omega]
  have addr := (eval_op (bop := .add) q
    (eval_const (show p+2 < 2^w by omega))).trans (binop_add (by omega))
  exact eval_read addr (by rw [h,← Nat.add_assoc]; exact offset_read _ _ le)
    (by omega)

private theorem advance_spec (room : Room w r) (v : Fin n)
    (state : RowsState G r R v.val a) (atV : a.regs 90 = v.val) :
    ∃ t cost, Exec w advance a t cost ∧ cost ≤ 36 ∧ t.regs 90 = v.val ∧
      RowsState G r R (v.val+1) t := by
  have := room.large
  let b := R v
  let j := index R v
  let k := localOffset R r v
  have atJ : (a.arrs 301)[b.val]? = some j := state.countAt _
  have atK : (a.arrs 302)[b.val]? = some k := state.volAt _
  have jlim : j < n := Nat.lt_of_lt_of_le (local_lt R v) (count_bound _ n _)
  have klim : k+(r v).length ≤ (entries r).length := Nat.le_trans (offset_le R r v) (degree_bound _ _ _ _)
  have reg (s : State) (eq : s.regs 90 = v.val) : (Expr.reg 90).eval w s = some v.val := by
    simp [eq,show v.val < 2^w by omega]
  have atB (s : State) (eq : s.regs 90 = v.val) (m : s.arrs 300 = a.arrs 300) :
      getRep.eval w s = some b.val :=
    eval_read (reg s eq) (by rw [m];exact state.label.atLabel v) (by omega)
  let t₁ := a.writeArr 303 v.val j
  let t₂ := t₁.writeArr 304 v.val k
  let t₃ := t₂.writeArr 301 b.val (j+1)
  let t₄ := t₃.writeArr 302 b.val (k+(r v).length)
  have e₁ : Exec w (.write 303 (.reg 90) cnt) a t₁ 5 :=
    Exec.write (reg _ atV) (eval_read (atB a atV rfl) atJ (by omega)) (by rw [state.iSize];omega)
  have e₂ : Exec w (.write 304 (.reg 90) vol) t₁ t₂ 5 :=
    Exec.write (reg _ atV) (eval_read (atB t₁ atV rfl) atK (by omega))
      (by simp [t₁,state.oSize])
  have c : cnt.eval w t₂ = some j := eval_read (atB _ atV rfl) atJ (by omega)
  have e₃ : Exec w (.write 301 getRep (.op .add cnt (.const 1))) t₂ t₃ 8 :=
    Exec.write (atB t₂ atV rfl) ((eval_op c (eval_const (show 1 < 2^w by omega))).trans
      (binop_add (by omega))) (by simp [t₂,t₁,state.cSize])
  have d : degree.eval w t₃ = some (r v).length := by
    have lo := readOffset (a := t₃) room state.input atV 0 (by decide) v.isLt.le
    have hi := readOffset (a := t₃) room state.input atV 1 (by decide) v.isLt
    have diff := offset_step r v
    change (Expr.op .sub (.read inArr (.op .add (.reg 90) (.const (1+2))))
      (.read inArr (.op .add (.reg 90) (.const (0+2))))).eval w t₃ = _
    rw [eval_op hi lo,diff]
    simp [BinOp.eval,BinOp.raw,show (r v).length < 2^w by omega]
  have h : vol.eval w t₃ = some k := eval_read (atB _ atV rfl) atK (by omega)
  have e₄ : Exec w (.write 302 getRep (.op .add vol degree)) t₃ t₄ 16 :=
    Exec.write (atB t₃ atV rfl) ((eval_op h d).trans (binop_add (by omega)))
      (by simp [t₃,t₂,t₁,state.vSize])
  refine ⟨_,_,e₁.seq (e₂.seq (e₃.seq e₄)),by decide,atV,state.input,
    ⟨state.label.atLabel,state.label.fixed,state.label.component⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [t₄,t₃,t₂,t₁,state.cSize]
  · simp [t₄,t₃,t₂,t₁,state.vSize]
  · simp [t₄,t₃,t₂,t₁,state.iSize]
  · simp [t₄,t₃,t₂,t₁,state.oSize]
  · intro x
    change ((a.arrs 301).set b.val (j+1))[x.val]? = _
    rw [count_step]
    by_cases eq : R v = x
    · subst x
      rw [ite_eq_left rfl,List.getElem?_set_self (by rw [state.cSize];omega)]
      rfl
    · rw [ite_eq_right eq,List.getElem?_set_ne (fun e => eq (Fin.ext e)),Nat.add_zero]
      exact state.countAt _
  · intro x
    change ((a.arrs 302).set b.val (k+(r v).length))[x.val]? = _
    rw [degree_step]
    by_cases eq : R v = x
    · subst x
      rw [ite_eq_left rfl,List.getElem?_set_self (by rw [state.vSize];omega)]
      rfl
    · rw [ite_eq_right eq,List.getElem?_set_ne (fun e => eq (Fin.ext e)),Nat.add_zero]
      exact state.volAt _
  · intro x hx
    change ((a.arrs 303).set v.val j)[x.val]? = _
    by_cases eq : v.val = x.val
    · obtain rfl := Fin.ext eq
      rw [List.getElem?_set_self (by rw [state.iSize];omega)]
    · rw [List.getElem?_set_ne eq];exact state.localId _ (by omega)
  · intro x hx
    change ((a.arrs 304).set v.val k)[x.val]? = _
    by_cases eq : v.val = x.val
    · obtain rfl := Fin.ext eq
      rw [List.getElem?_set_self (by rw [state.oSize];omega)]
    · rw [List.getElem?_set_ne eq];exact state.localStart _ (by omega)

theorem count_spec (room : Room w r) (state : Labels G R a)
    (input : a.arrs inArr = encode r) :
    ∃ t k, Exec w countProgram a t k ∧ k ≤ 48*n+14 ∧ RowsState G r R n t := by
  have := room.large
  let I := fun i (u : State) => RowsState G r R i u ∧ u.regs 90 = i
  have step : ∀ i < n,
      ⦃I i⦄[w] advance ⦃fun s => I (i+1) (s.setReg 90 (i+1)) ∧ s.regs 90 = i⦄ ≤ fun _ => 36 := by
    rintro i hi s ⟨st,atV⟩
    obtain ⟨u,k,ex,tm,reg,p⟩ := advance_spec room ⟨i,hi⟩ st atV
    exact ⟨_,_,ex,tm,⟨⟨p.input,⟨p.label.atLabel,p.label.fixed,p.label.component⟩,p.cSize,p.vSize,
      p.iSize,p.oSize,p.countAt,p.volAt,p.localId,p.localStart⟩,rfl⟩,reg⟩
  have loop := Triple.forUp_const I n 36 (hi := header) (by omega : 1 < 2^w)
    (by omega) (fun _ _ _ p => ⟨p.2,readN room p.1.input⟩) step
  let zeros := List.replicate n 0
  let b := a.setArr 301 zeros
  let c := b.setArr 302 zeros
  let d := c.setArr 303 zeros
  let e := d.setArr 304 zeros
  have x1 := Exec.alloc (a := 301) (readN room input)
  have x2 := Exec.alloc (a := 302) (readN (a := b) room input)
  have x3 := Exec.alloc (a := 303) (readN (a := c) room input)
  have x4 := Exec.alloc (a := 304) (readN (a := d) room input)
  have x5 := exec_setc (s := e) (dst := 90) (show 0 < 2^w by omega)
  have init : I 0 (e.setReg 90 0) := by
    refine ⟨⟨input,⟨state.atLabel,state.fixed,state.component⟩,?_,?_,?_,?_,?_,?_,by simp,by simp⟩,rfl⟩
    all_goals simp [e,d,c,b,zeros,count,degreeSum,before]
  obtain ⟨u,k,ex,tm,p,_⟩ := loop _ init
  change k ≤ 2+2+n*(2+6+36) at tm
  exact ⟨_,_,x1.seq (x2.seq (x3.seq (x4.seq (x5.seq ex)))),
    by rw [show header.cost = 2 from rfl];omega,p⟩

end DFlat.Ram.Parts
