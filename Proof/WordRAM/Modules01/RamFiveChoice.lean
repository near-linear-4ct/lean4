import RamFiveNormalize

/-! Determine the parent request from the saved boundary colors, then
write the original vertex names to the request registers. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical DFlat.Cycles
open DFlat.Cycles.Five Outside DFlat.Ram.Probe

def candidates : List (Fin 5 × Mode) :=
  (List.finRange 5).flatMap fun i => [(i,.single),(i,.equal),(i,.three)]

def choose (l : List Paint) : Option (Fin 5 × Mode) :=
  candidates.find? fun p => check (rotateTo p.1) l p.2

theorem candidate_order {V : Type} (name : Fin 5 → V) :
    candidates.map (fun p => (ringMap name (rotateTo p.1),p.2)) =
      choices (ringMap name indices) := rfl

theorem coverage_map {V : Type} (name : Fin 5 → V) (r : Five.Ring (Fin 5))
    (l : List (V → Color)) (m : Mode) :
    Covers r (l.map (· ∘ name)) m ↔ Covers (ringMap name r) l m := by
  have eq (d : V → Color) : (d ∘ name) ∘ r.atPos = d ∘ (ringMap name r).atPos := by
    funext x
    simp only [Function.comp_apply,ringMap_at]
  constructor
  · intro h p proper matched
    obtain ⟨d,hd,z⟩ := h p proper matched
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hd
    exact ⟨f,hf,by rw [← eq]; exact z⟩
  · intro h p proper matched
    obtain ⟨d,hd,z⟩ := h p proper matched
    exact ⟨d ∘ name,List.mem_map_of_mem hd,by rwa [eq]⟩

theorem candidate (i : Fin 5) (mode : Mode) : (i,mode) ∈ candidates := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  cases mode <;> simp

theorem choose_complete {V : Type} {name : Fin 5 → V} {l : List (V → Color)}
    (yes : Result (ringMap name indices) l) :
    ∃ i m, choose (l.map (· ∘ name)) = some (i,m) ∧ Covers (ringMap name (rotateTo i)) l m := by
  unfold choose
  cases lookup : candidates.find? (fun p => check (rotateTo p.1) (l.map (· ∘ name)) p.2) with
  | none =>
    obtain ⟨r,sh,m,cover⟩ := yes
    have existsOffset : ∃ i, r = ringMap name (rotateTo i) := by
      rcases sh with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
    obtain ⟨i,rfl⟩ := existsOffset
    exact False.elim ((List.find?_eq_none.mp lookup (i,m) (candidate i m))
      (check_spec.mpr ((coverage_map name _ _ _).mpr cover)))
  | some p =>
    obtain ⟨i,m⟩ := p
    have valid := List.find?_some lookup
    exact ⟨i,m,rfl,(coverage_map name _ _ _).mp (check_spec.mp valid)⟩

def requestKind : Mode → Nat
  | .single | .equal => 2
  | .three => 4

def requestDrop (i : Fin 5) : Mode → Option (Fin 5)
  | .equal => some (rotateTo i).c
  | _ => none

def emitShape (kind : Nat) (base : Fin 5) (target : Option (Fin 5)) : Cmd :=
  .seq (.assign 696 (.const kind))
    (.seq (.assign 697 (.read 728 (.const base.val)))
      (.assign 698 (match target with
        | none => .const 0
        | some j => .op .add (.read 728 (.const j.val)) (.const 1))))

def emitRequest (i : Fin 5) (m : Mode) : Cmd :=
  emitShape (requestKind m) (rotateTo i).a (requestDrop i m)

structure Names (i : Instance) (name : Fin 5 → Nat) : Prop where
  read : ∀ x : Fin 5, (i.s.arrs 728)[x.val]? = some (name x)
  fits : ∀ x, name x+1 < 2^i.c.w

theorem emit_shape_exec (i : Instance) (kind : Nat) (base : Fin 5) (target : Option (Fin 5))
    (name : Fin 5 → Nat) (h : Names i name) (kindFits : kind < 2^i.c.w) :
    ∃ t time, Exec i.c.w (emitShape kind base target) i.s t time ∧ time ≤ 10 ∧
      t.regs 696 = kind ∧ t.regs 697 = name base ∧
      t.regs 698 = target.elim 0 (fun x => name x+1) ∧
      t.arrs = i.s.arrs ∧ (∀ r ≠ 696, r ≠ 697 → r ≠ 698 → t.regs r = i.s.regs r) := by
  let drop := target.elim 0 (fun x => name x+1)
  let a := i.s.setReg 696 kind
  let b := a.setReg 697 (name base)
  let t := b.setReg 698 drop
  have fit := i.c.fit
  have first : Exec i.c.w (.assign 696 (.const kind)) i.s a 2 := exec_setc kindFits
  have words (x : Fin 5) (s : State) (same : s.arrs = i.s.arrs) :
      (Expr.read 728 (.const x.val)).eval i.c.w s = some (name x) :=
    eval_read (eval_const (x.isLt.trans (by omega))) (by rw [same]; exact h.read x)
      (Nat.lt_trans (Nat.lt_succ_self _) (h.fits x))
  have second : Exec i.c.w (.assign 697 (.read 728 (.const base.val))) a b 3 :=
    .assign (words _ a rfl)
  have third : Exec i.c.w (.assign 698 (match target with
      | none => .const 0
      | some j => .op .add (.read 728 (.const j.val)) (.const 1))) b t
      (if target.isSome then 5 else 2) := by
    cases target
    · exact exec_setc (by omega)
    · exact .assign ((eval_op (words _ b rfl) (eval_const (by omega : 1 < 2^i.c.w))).trans
        (binop_add (h.fits _)))
  refine ⟨t,_,first.seq (second.seq third),by split <;> decide,?_,?_,rfl,rfl,?_⟩
  · simp [t,b,a]
  · simp [t,b,a]
  · intro j u v w
    simp [t,b,a,u,v,w]

def saved (i : Instance) : List (Fin (i.c.n+1) → Color) :=
  (List.range (i.s.regs 695)).reverse.map i.values.bank

def canChoose (i : Instance) : Prop :=
  valid i ∧ i.s.regs 695 ≤ 7 ∧ Result (ringMap i.c.ring indices) (saved i) ∧
    ∃ name : Fin 5 → Nat, Names i name

structure Chosen (i : Instance) (t : State) : Prop where
  choice : ∃ offset mode, Covers (ringMap i.c.ring (rotateTo offset)) (saved i) mode ∧
    ∀ name, Names i name → t.regs 696 = requestKind mode ∧
      t.regs 697 = name (rotateTo offset).a ∧
      t.regs 698 = (requestDrop offset mode).elim 0 (fun x => name x+1)
  arrays : t.arrs = i.s.arrs
  registers : ∀ r ≠ 696, r ≠ 697 → r ≠ 698 → t.regs r = i.s.regs r

theorem ram_five_choice : Realizes probeModel canChoose Chosen := by
  have countRead : Word probeModel canChoose (fun i => i.s.regs 695) := by
    refine .leaf (.reg 695) fun i good => ?_
    change (Expr.reg 695).eval i.c.w i.s = _
    have fit := i.c.fit
    have few := good.2.1
    exact eval_reg (by omega)
  have count := countRead.finite (k:=7) (fun _ h => h.2.1)
    (fun i _ => by change 7 < 2^i.c.w; have := i.c.fit; omega)
  have colors : Fixed probeModel canChoose (fun i (slot : Fin 7) (x : Fin 5) => atColor slot.val x i) :=
    Fixed.vector (fun slot => Fixed.vector fun x => (color_fixed slot.val x slot.isLt).mono (fun _ h => h.1))
  have selection := colors.op count (fun words n =>
    choose ((List.range n).reverse.map fun j => words (Fin.ofNat 7 j)))
  have observe (i : Instance) (h : canChoose i) :
      ((List.range (i.s.regs 695)).reverse.map fun j x =>
        atColor (Fin.ofNat 7 j).val x i) = (saved i).map (· ∘ i.c.ring) := by
    rw [saved,List.map_map]
    apply List.map_congr_left
    intro j member
    have within : j < 7 := (List.mem_range.mp (List.mem_reverse.mp member)).trans_le h.2.1
    change (fun x => atColor (j%7) x i) = i.values.bank j ∘ i.c.ring
    rw [Nat.mod_eq_of_lt within]
    rfl
  have fixed : Fixed probeModel canChoose (fun i => choose ((saved i).map (· ∘ i.c.ring))) :=
    selection.congr fun i h => congrArg choose (observe i h)
  apply fixed.compile
  intro decision
  cases decision with
  | none =>
    refine ⟨.skip,1,?_⟩
    rintro i ⟨h,none⟩
    obtain ⟨a,b,decision,_⟩ := choose_complete h.2.2.1
    change choose ((saved i).map (· ∘ i.c.ring)) = Option.none at none
    rw [none] at decision
    cases decision
  | some p =>
    obtain ⟨offset,mode⟩ := p
    refine ⟨emitRequest offset mode,10,?_⟩
    rintro i ⟨h,choice⟩
    obtain ⟨name,obs⟩ := h.2.2.2
    have fits : requestKind mode < 2^i.c.w := by
      have := i.c.fit
      cases mode <;> simp [requestKind] <;> omega
    obtain ⟨t,j,go,tm,k,st,dr,arr,regs⟩ := emit_shape_exec i _ _ _ name obs fits
    have lookup : candidates.find? (fun p => check (rotateTo p.1) ((saved i).map (· ∘ i.c.ring)) p.2) =
        some (offset,mode) := choice
    have accepted := List.find?_some lookup
    have cover := (coverage_map i.c.ring _ _ _).mp (check_spec.mp accepted)
    refine ⟨t,j,go,tm,⟨⟨offset,mode,cover,?_⟩,arr,regs⟩⟩
    intro other otherNames
    have eq : name = other := by
      funext x
      exact Option.some.inj ((obs.read x).symm.trans (otherNames.read x))
    subst other
    exact ⟨k,st,dr⟩

end DFlat.Ram.Disk
