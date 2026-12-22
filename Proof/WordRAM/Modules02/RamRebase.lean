import TransferRam

/-! Interpret selected arrays as disjoint slices of an existing arena.
The source program uses its original array indices. The translated
program reads the slice's base and length from reserved registers. -/

namespace DFlat.Ram.Rebase
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

structure Layout where
  arena : Arr
  slot : Arr → Option (Reg × Reg)
  reserved : Finset Reg
  slot_regs : ∀ a p, slot a = some p → p.1 ∈ reserved ∧ p.2 ∈ reserved

def Layout.addr (L : Layout) (a : Arr) (i : Expr) : Arr × Expr :=
  match L.slot a with
  | none => (a,i)
  | some (base,_) => (L.arena,.op .add (.reg base) i)

def Layout.expr (L : Layout) : Expr → Expr
  | .const n => .const n
  | .reg r => .reg r
  | .read a i => .read (L.addr a (L.expr i)).1 (L.addr a (L.expr i)).2
  | .readMin a i c => .readMin (L.addr a (L.expr i)).1 (L.addr a (L.expr i)).2 (L.expr c)
  | .len a =>
    match L.slot a with
    | none => .len a
    | some (_,len) => .reg len
  | .op op x y => .op op (L.expr x) (L.expr y)

def Layout.cmd (L : Layout) : Cmd → Cmd
  | .skip => .skip
  | .assign r e => .assign r (L.expr e)
  | .write a i v => .write (L.addr a (L.expr i)).1 (L.addr a (L.expr i)).2 (L.expr v)
  | .alloc a len => .alloc a (L.expr len)
  | .seq l r => .seq (L.cmd l) (L.cmd r)
  | .ite test yes no => .ite (L.expr test) (L.cmd yes) (L.cmd no)
  | .while test go => .while (L.expr test) (L.cmd go)

def Layout.exprSafe (L : Layout) : Expr → Prop
  | .const _ | .reg _ => True
  | .read a i => a ≠ L.arena ∧ L.exprSafe i
  | .readMin a i c => a ≠ L.arena ∧ L.exprSafe i ∧ L.exprSafe c
  | .len a => a ≠ L.arena
  | .op _ x y => L.exprSafe x ∧ L.exprSafe y

def Layout.safe (L : Layout) : Cmd → Prop
  | .skip => True
  | .assign r e => r ∉ L.reserved ∧ L.exprSafe e
  | .write a i v => a ≠ L.arena ∧ L.exprSafe i ∧ L.exprSafe v
  | .alloc a len => a ≠ L.arena ∧ L.slot a = none ∧ L.exprSafe len
  | .seq l r => L.safe l ∧ L.safe r
  | .ite test yes no => L.exprSafe test ∧ L.safe yes ∧ L.safe no
  | .while test go => L.exprSafe test ∧ L.safe go

def Layout.exprDecidable (L : Layout) : (e : Expr) → Decidable (L.exprSafe e)
  | .const _ | .reg _ => isTrue trivial
  | .read a i => letI := L.exprDecidable i; inferInstanceAs (Decidable (a ≠ L.arena ∧ L.exprSafe i))
  | .readMin a i c =>
    letI := L.exprDecidable i
    letI := L.exprDecidable c
    inferInstanceAs (Decidable (a ≠ L.arena ∧ L.exprSafe i ∧ L.exprSafe c))
  | .len a => inferInstanceAs (Decidable (a ≠ L.arena))
  | .op _ x y =>
    letI := L.exprDecidable x
    letI := L.exprDecidable y
    inferInstanceAs (Decidable (L.exprSafe x ∧ L.exprSafe y))

instance (L : Layout) (e : Expr) : Decidable (L.exprSafe e) := L.exprDecidable e

def Layout.safeDecidable (L : Layout) : (c : Cmd) → Decidable (L.safe c)
  | .skip => isTrue trivial
  | .assign r e => inferInstanceAs (Decidable (r ∉ L.reserved ∧ L.exprSafe e))
  | .write a i v => inferInstanceAs (Decidable (a ≠ L.arena ∧ L.exprSafe i ∧ L.exprSafe v))
  | .alloc a len => inferInstanceAs (Decidable (a ≠ L.arena ∧ L.slot a = none ∧ L.exprSafe len))
  | .seq l r =>
    letI := L.safeDecidable l
    letI := L.safeDecidable r
    inferInstanceAs (Decidable (L.safe l ∧ L.safe r))
  | .ite test yes no =>
    letI := L.safeDecidable yes
    letI := L.safeDecidable no
    inferInstanceAs (Decidable (L.exprSafe test ∧ L.safe yes ∧ L.safe no))
  | .while test go =>
    letI := L.safeDecidable go
    inferInstanceAs (Decidable (L.exprSafe test ∧ L.safe go))

instance (L : Layout) (c : Cmd) : Decidable (L.safe c) := L.safeDecidable c

structure View (L : Layout) (w floor : Nat) (v s : State) : Prop where
  regs : v.regs = s.regs
  capacity : (s.arrs L.arena).length < 2^w
  ordinary : ∀ a, a ≠ L.arena → L.slot a = none → s.arrs a = v.arrs a
  slices : ∀ a p, L.slot a = some p →
    floor ≤ s.regs p.1 ∧ (v.arrs a).length = s.regs p.2 ∧
    s.regs p.1+s.regs p.2 ≤ (s.arrs L.arena).length ∧
    ∀ i < (v.arrs a).length, (s.arrs L.arena)[s.regs p.1+i]? = (v.arrs a)[i]?
  separated : ∀ a b p q, a ≠ b → L.slot a = some p → L.slot b = some q →
    s.regs p.1+s.regs p.2 ≤ s.regs q.1 ∨ s.regs q.1+s.regs q.2 ≤ s.regs p.1

variable {L : Layout} {w floor : Nat} {v s : State}

theorem Layout.addr_cost (L : Layout) (a : Arr) (i : Expr) :
    (L.addr a i).2.cost ≤ i.cost+2 := by
  cases slot : L.slot a
  · simp [addr,slot]
  · rename_i p
    rcases p with ⟨base,len⟩
    simp [addr,slot,Expr.cost]
    omega

theorem Layout.expr_cost (L : Layout) (e : Expr) : (L.expr e).cost ≤ 3*e.cost := by
  induction e with
  | const | reg => change (1 : Nat) ≤ 3; decide
  | len a => cases h : L.slot a <;> simp [expr,h,Expr.cost]
  | read a i ih =>
    have bound := L.addr_cost a (L.expr i)
    simp only [expr,Expr.cost]
    omega
  | readMin a i c ih hcap =>
    have bound := L.addr_cost a (L.expr i)
    simp only [expr,Expr.cost]
    omega
  | op op x y hx hy =>
    simp only [expr,Expr.cost]
    omega

private theorem View.address (h : View L w floor v s) {a : Arr} {e : Expr} {i : Nat}
    (safe : a ≠ L.arena) (read : e.eval w s = some i) (valid : i < (v.arrs a).length) :
    ∃ j, (L.addr a e).2.eval w s = some j ∧ j < (s.arrs (L.addr a e).1).length ∧
      (s.arrs (L.addr a e).1)[j]? = (v.arrs a)[i]? := by
  cases slot : L.slot a with
  | none => exact ⟨i,by simpa [Layout.addr,slot] using read,
      by simpa only [Layout.addr,slot,h.ordinary a safe slot] using valid,
      by simp [Layout.addr,slot,h.ordinary a safe slot]⟩
  | some p =>
    rcases p with ⟨base,len⟩
    obtain ⟨_,length,room,words⟩ := h.slices a (base,len) slot
    have cap := h.capacity
    dsimp only at *
    have start : (Expr.reg base).eval w s = some (s.regs base) := by
      simp [show s.regs base < 2^w by omega]
    refine ⟨s.regs base+i,?_,?_,?_⟩
    · simpa only [Layout.addr,slot] using
        (eval_op (bop := .add) start read).trans (binop_add (by omega))
    · simp only [Layout.addr,slot]
      omega
    · simpa only [Layout.addr,slot] using words i valid

theorem View.eval (h : View L w floor v s) {e : Expr} {x : Nat} (safe : L.exprSafe e)
    (read : e.eval w v = some x) : (L.expr e).eval w s = some x := by
  induction e generalizing x with
  | const => exact read
  | reg r => simpa only [Layout.expr,Expr.eval,h.regs] using read
  | len a =>
    cases slot : L.slot a with
    | none => simpa only [Layout.expr,slot,Expr.eval,h.ordinary a safe slot] using read
    | some p =>
      rcases p with ⟨base,len⟩
      simpa only [Layout.expr,slot,Expr.eval,← (h.slices a (base,len) slot).2.1] using read
  | op op l r il ir =>
    simp only [Layout.expr,Expr.eval] at read ⊢
    cases hl : l.eval w v <;> simp only [hl] at read
    case none => contradiction
    case some a =>
      cases hr : r.eval w v <;> simp only [hr] at read
      case none => contradiction
      case some b => rw [il safe.1 hl,ir safe.2 hr]; exact read
  | read a e ih =>
    simp only [Expr.eval] at read
    cases hi : e.eval w v <;> simp only [hi] at read
    case none => contradiction
    case some i =>
      split_ifs at read with valid
      obtain ⟨j,evalJ,bound,word⟩ := h.address safe.1 (ih safe.2 hi) valid
      rw [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem valid] at word
      rw [Layout.expr,Expr.eval,evalJ]
      change (if b : j < (s.arrs (L.addr a (L.expr e)).1).length then
        checkWord w (s.arrs (L.addr a (L.expr e)).1)[j] else none) = some x
      rw [dite_eq_left bound,Option.some.inj word]
      exact read
  | readMin a e c ih ic =>
    simp only [Expr.eval] at read
    cases hi : e.eval w v <;> simp only [hi] at read
    case none => contradiction
    case some i =>
      cases hc : c.eval w v <;> simp only [hc] at read
      case none => contradiction
      case some lim =>
        split_ifs at read with valid
        obtain ⟨j,evalJ,bound,word⟩ := h.address safe.1 (ih safe.2.1 hi) valid
        rw [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem valid] at word
        rw [Layout.expr,Expr.eval,evalJ,ic safe.2.2 hc]
        change (if b : j < (s.arrs (L.addr a (L.expr e)).1).length then
          checkWord w ((s.arrs (L.addr a (L.expr e)).1)[j].min lim) else none) = some x
        rw [dite_eq_left bound,Option.some.inj word]
        exact read

def Preserves (L : Layout) (floor : Nat) (s t : State) : Prop :=
  (t.arrs L.arena).length = (s.arrs L.arena).length ∧
    ∀ i < floor, (t.arrs L.arena)[i]? = (s.arrs L.arena)[i]?

theorem Preserves.of_eq {t : State} (eq : t.arrs L.arena = s.arrs L.arena) :
    Preserves L floor s t := ⟨congrArg List.length eq,fun i _ => congrArg (fun xs => xs[i]?) eq⟩

theorem Preserves.trans {u t : State}
    (x : Preserves L floor s u) (y : Preserves L floor u t) : Preserves L floor s t :=
  ⟨y.1.trans x.1,fun i lt => (y.2 i lt).trans (x.2 i lt)⟩

theorem View.set_reg (h : View L w floor v s) {r x : Nat} (safe : r ∉ L.reserved) :
    View L w floor (v.setReg r x) (s.setReg r x) := by
  have same (q : Reg) (reserved : q ∈ L.reserved) : (s.setReg r x).regs q = s.regs q :=
    State.setReg_regs_ne _ _ (fun eq => safe (eq ▸ reserved))
  refine ⟨?_,h.capacity,h.ordinary,?_,?_⟩
  · funext j
    by_cases eq : j = r <;> simp [State.setReg,eq,h.regs]
  · intro a p slot
    have keep := L.slot_regs a p slot
    simpa only [State.setReg_arrs,same p.1 keep.1,same p.2 keep.2] using h.slices a p slot
  · intro a b p q ne ha hb
    have keep := L.slot_regs a p ha
    have keep' := L.slot_regs b q hb
    simpa only [same p.1 keep.1,same p.2 keep.2,same q.1 keep'.1,same q.2 keep'.2] using
      h.separated a b p q ne ha hb

private theorem View.set_arr (h : View L w floor v s) {a : Arr} (xs : List Nat)
    (safe : a ≠ L.arena) (slot : L.slot a = none) :
    View L w floor (v.setArr a xs) (s.setArr a xs) := by
  refine ⟨h.regs,?_,?_,?_,h.separated⟩
  · simpa only [State.setArr_arrs_ne _ _ safe.symm] using h.capacity
  · intro b plain bSlot
    by_cases eq : b = a
    · simp [eq]
    · simpa only [State.setArr_arrs_ne _ _ eq] using h.ordinary b plain bSlot
  · intro b p hB
    have ne : b ≠ a := fun eq => by rw [eq,slot] at hB; contradiction
    simpa only [State.setArr_regs,State.setArr_arrs_ne _ _ safe.symm,State.setArr_arrs_ne _ _ ne] using
      h.slices b p hB

private theorem View.write_ordinary (h : View L w floor v s) {a : Arr} {i x : Nat}
    (safe : a ≠ L.arena) (slot : L.slot a = none) :
    View L w floor (v.writeArr a i x) (s.writeArr a i x) := by
  have same : s.writeArr a i x = s.setArr a ((v.arrs a).set i x) := by
    rw [← h.ordinary a safe slot]
    rfl
  rw [same]
  exact h.set_arr _ safe slot

private theorem View.write_slice (h : View L w floor v s) {a : Arr} {p : Reg × Reg}
    {i x : Nat} (slot : L.slot a = some p) (valid : i < (v.arrs a).length) :
    View L w floor (v.writeArr a i x) (s.writeArr L.arena (s.regs p.1+i) x) ∧
      Preserves L floor s (s.writeArr L.arena (s.regs p.1+i) x) := by
  let pos := s.regs p.1+i
  let t := s.writeArr L.arena pos x
  let u := v.writeArr a i x
  have length : (t.arrs L.arena).length = (s.arrs L.arena).length := by simp [t]
  obtain ⟨floorBound,size,bound,_⟩ := h.slices a p slot
  have within : pos < (s.arrs L.arena).length := by unfold pos; omega
  refine ⟨⟨h.regs,length ▸ h.capacity,?_,?_,h.separated⟩,length,?_⟩
  · intro b plain bSlot
    have ne : b ≠ a := fun eq => by rw [eq,slot] at bSlot; contradiction
    rw [State.writeArr_arrs_ne _ _ _ plain,State.writeArr_arrs_ne _ _ _ ne]
    exact h.ordinary b plain bSlot
  · intro b q bSlot
    obtain ⟨low,count,room,cells⟩ := h.slices b q bSlot
    have sizeU : (u.arrs b).length = (v.arrs b).length := by
      by_cases eq : b = a
      · simp [u,eq]
      · simp [u,eq]
    refine ⟨low,sizeU.trans count,by rwa [length],?_⟩
    intro j lt
    have jValid : j < (v.arrs b).length := sizeU ▸ lt
    change (t.arrs L.arena)[s.regs q.1+j]? = (u.arrs b)[j]?
    by_cases eq : b = a
    · subst b
      obtain rfl : p = q := Option.some.inj (slot.symm.trans bSlot)
      by_cases same : j = i
      · subst j
        rw [State.writeArr_arrs_self,State.writeArr_arrs_self]
        exact (List.getElem?_set_self within).trans (List.getElem?_set_self valid).symm
      · have ne : pos ≠ s.regs p.1+j := by unfold pos; omega
        rw [State.writeArr_arrs_self,State.writeArr_arrs_self,List.getElem?_set_ne ne,
          List.getElem?_set_ne (Ne.symm same)]
        exact cells j jValid
    · have apart := h.separated a b p q (Ne.symm eq) slot bSlot
      have ne : pos ≠ s.regs q.1+j := by unfold pos; omega
      rw [State.writeArr_arrs_self,State.writeArr_arrs_ne _ _ _ eq,List.getElem?_set_ne ne]
      exact cells j jValid
  · intro j lt
    have ne : pos ≠ j := by unfold pos; omega
    rw [State.writeArr_arrs_self,List.getElem?_set_ne ne]

/-- Execute a translated command using the same source execution. The
arena's older prefix is unchanged, even when a live slice is written. -/
theorem View.exec {c : Cmd} {u : State} {time : Nat} (h : View L w floor v s)
    (safe : L.safe c) (run : Exec w c v u time) :
    ∃ t ticks, Exec w (L.cmd c) s t ticks ∧ ticks ≤ 3*time ∧ View L w floor u t ∧
      Preserves L floor s t := by
  induction run generalizing s with
  | skip =>
    exact ⟨s,1,.skip _,by decide,h,Preserves.of_eq rfl⟩
  | @assign r e old x evalE =>
    have fee := L.expr_cost e
    exact ⟨_,_,.assign (h.eval safe.2 evalE),by omega,h.set_reg safe.1,Preserves.of_eq rfl⟩
  | @alloc a len old m evalLen =>
    have fee := L.expr_cost len
    exact ⟨_,_,.alloc (h.eval safe.2.2 evalLen),by omega,h.set_arr _ safe.1 safe.2.1,
      Preserves.of_eq (State.setArr_arrs_ne _ _ safe.1.symm)⟩
  | @write a i e old j x evalI evalE bound =>
    have feeI := L.expr_cost i
    have feeE := L.expr_cost e
    have readI := h.eval safe.2.1 evalI
    have readE := h.eval safe.2.2 evalE
    have feeAddr := L.addr_cost a (L.expr i)
    cases slot : L.slot a with
    | none =>
      have room : j < (s.arrs a).length := (h.ordinary a safe.1 slot).symm ▸ bound
      have put := Exec.write readI readE room
      refine ⟨_,(L.expr i).cost+(L.expr e).cost+1,?_,by omega,h.write_ordinary safe.1 slot,
        Preserves.of_eq (State.writeArr_arrs_ne _ _ _ safe.1.symm)⟩
      simpa only [Layout.cmd,Layout.addr,slot] using put
    | some p =>
      rcases p with ⟨base,len⟩
      obtain ⟨_,sz,room,_⟩ := h.slices a (base,len) slot
      have cap := h.capacity
      dsimp only at *
      have start : (Expr.reg base).eval w s = some (s.regs base) := by
        simp [show s.regs base < 2^w by omega]
      have atJ : (Expr.op .add (.reg base) (L.expr i)).eval w s = some (s.regs base+j) :=
        (eval_op start readI).trans (binop_add (by omega))
      have whereJ : s.regs base+j < (s.arrs L.arena).length := by omega
      have put := Exec.write atJ readE whereJ
      obtain ⟨new,keep⟩ := h.write_slice slot bound (x := x)
      refine ⟨_,(Expr.op .add (.reg base) (L.expr i)).cost+(L.expr e).cost+1,?_,
        by simp [Expr.cost]; omega,new,keep⟩
      simpa only [Layout.cmd,Layout.addr,slot] using put
  | seq _ _ first second =>
    obtain ⟨a,ka,go,feeA,viewA,keepA⟩ := first h safe.1
    obtain ⟨b,kb,thenGo,feeB,viewB,keepB⟩ := second viewA safe.2
    exact ⟨b,ka+kb,go.seq thenGo,by omega,viewB,keepA.trans keepB⟩
  | @ite_true test _ _ _ _ _ _ cond yes _ ih =>
    obtain ⟨a,k,go,fee,view,keep⟩ := ih h safe.2.1
    have bound := L.expr_cost test
    exact ⟨a,_,Exec.ite_true (h.eval safe.1 cond) yes go,by omega,view,keep⟩
  | @ite_false test _ _ _ _ _ cond _ ih =>
    obtain ⟨a,k,go,fee,view,keep⟩ := ih h safe.2.2
    have bound := L.expr_cost test
    exact ⟨a,_,Exec.ite_false (h.eval safe.1 cond) go,by omega,view,keep⟩
  | while_false cond =>
    exact ⟨s,_,Exec.while_false (h.eval safe.1 cond),L.expr_cost _,h,Preserves.of_eq rfl⟩
  | @while_true test _ _ _ _ _ _ _ cond yes _ _ first rest =>
    obtain ⟨a,ka,go,feeA,viewA,keepA⟩ := first h safe.2
    obtain ⟨b,kb,thenGo,feeB,viewB,keepB⟩ := rest viewA safe
    have bound := L.expr_cost test
    exact ⟨b,_,Exec.while_true (h.eval safe.1 cond) yes go thenGo,by omega,viewB,keepA.trans keepB⟩

end DFlat.Ram.Rebase
