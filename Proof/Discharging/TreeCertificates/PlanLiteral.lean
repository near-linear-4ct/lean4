import Lean
import DFlat.Cartwheel.Minor

namespace DFlat.Cartwheel.Minor
open Rules Rules.Wheel Flow
open Lean Elab Term Meta

def eligible (x y : Nat) (p : Program) : Bool :=
  (p.lo ≤ x && x ≤ p.hi) && (p.targetLo ≤ y && y ≤ p.targetHi)

/-- A traversal specialized to one fixed rule. Its equality to the original
interpreter is checked for arbitrary charts and starting positions. -/
structure PreparedPlan where
  program : Program
  execute : (Nat → Nat → Bool → Option Nat) → Bool → List Nat → Triples → Nat → Nat → Option Charge
  correct : ∀ out d tri a b, execute (corner tri) out d tri a b =
    (inspect out d tri program.faces (init a b) program.ops).map (Charge.mk program.weight)

private def faceChecks (tri : Ident) (locations : Nat → Term) :
    Triples → TermElabM Term
  | [] => `(true)
  | (i,j,k)::tail => do
    let r ← faceChecks tri locations tail
    `(($tri:ident).contains ($(locations i), $(locations j), $(locations k)) && $r)

private def executeSteps (lookup out d tri : Ident) (faces : Triples)
    (locations : Nat → Term) : List Step → TermElabM Term
  | [] => do
    let clean ← faceChecks tri locations faces
    `(if $out && !$clean then none else some [])
  | op::rest => do
    let place := mkIdent (Name.mkSimple s!"r{op.k}")
    let next ← executeSteps lookup out d tri faces
      (fun k => if k = op.k then ⟨place.raw⟩ else locations k) rest
    let lo := quote op.lo
    let hi := quote op.hi
    let back := quote op.back
    `(match ($lookup:ident $(locations op.a) $(locations op.b) $back) with
      | none => if $out then none else some []
      | some $place => attach $d $place $lo $hi $next)

private unsafe def evalPlans : MetaM (List Program) :=
  evalExpr (List Program) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Program)) (mkConst ``plans)

private def planName (n : Nat) : Ident := mkIdent (Name.mkSimple s!"prepared{n}")

syntax (name := specializedPlan) "specialized_plan% " num : term

@[term_elab specializedPlan] unsafe def elabSpecializedPlan : TermElab := fun stx expected => do
  let `(specialized_plan% $index:num) := stx | throwUnsupportedSyntax
  let some plan := (← evalPlans)[index.getNat]? | throwError "Unknown rule index {index.getNat}"
  let lookup := mkIdent `lookup
  let out := mkIdent `out
  let d := mkIdent `d
  let tri := mkIdent `tri
  let a := mkIdent `a
  let b := mkIdent `b
  let steps ← executeSteps lookup out d tri plan.faces
    (fun i => if i = 1 then ⟨a.raw⟩ else ⟨b.raw⟩) plan.ops
  let weight := quote plan.weight
  elabTerm (← `(({ program := plans[$index]'(by decide +kernel)
                   execute := fun $lookup $out $d $tri $a $b =>
                     let result : Option (List Requirement) := $steps
                     result.map (Charge.mk $weight)
                   correct := by intros; rfl } : PreparedPlan))) expected

syntax (name := prepareMinorPlans) "prepare_minor_plans" : command

@[command_elab prepareMinorPlans] unsafe def elabPrepareMinorPlans : Command.CommandElab := fun _ => do
  let count ← Command.liftTermElabM (return (← evalPlans).length)
  for i in [:count] do
    let index := Syntax.mkNumLit (toString i)
    let decl ← `(private def $(planName i) : PreparedPlan := specialized_plan% $index)
    Command.elabCommand decl

syntax (name := selectedPlans) "selected_plans% " num num : term

@[term_elab selectedPlans] unsafe def elabSelectedPlans : TermElab := fun stx expected => do
  let `(selected_plans% $x:num $y:num) := stx | throwUnsupportedSyntax
  let terms := ((← evalPlans).zipIdx.filterMap fun (p,i) =>
    if eligible x.getNat y.getNat p then some (planName i) else none).toArray
  elabTerm (← `([$terms,*])) expected

end DFlat.Cartwheel.Minor
