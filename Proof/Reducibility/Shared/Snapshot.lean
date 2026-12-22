import Lean
open Lean Elab Term

/- A value generator alone. No declarations are added by this elaborator.
Every use must be paired with an equality proved by decide +kernel. -/
syntax (name := snapshotNat) "snapshot% " term : term
-- Ordinary code evaluates the candidate. Large noncomputable proof-data
-- literals are supplied as values so the candidate code contains no copies.
private def snapshotLiteral (values : Array Nat) (i : Nat) : Nat := values[i]!

private noncomputable def snapshotData (value : Nat) : Nat := value

private def snapshotResult (value : Nat) : Expr :=
  mkApp (Lean.mkConst ``snapshotData) (mkRawNatLit value)

universe u

@[noinline] private def snapshotTake {α : Type u} : Nat → List α → List α
  | n + 1, x :: xs => x :: snapshotTake n xs
  | _, _ => []

@[noinline] private def snapshotDrop {α : Type u} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, _ :: xs => snapshotDrop n xs
  | _, [] => []

@[term_elab snapshotNat] unsafe def elabSnapshot : TermElab := fun stx _ => withoutModifyingEnv do
  let nat := Lean.mkConst ``Nat
  let term ← elabTermEnsuringType stx[1] nat
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  if (← logUnassignedUsingErrorInfos (← Meta.getMVars term)) then throwAbortTerm
  let env ← getEnv
  unless term.getUsedConstants.any (fun name =>
    isNoncomputable env name || name == ``List.take || name == ``List.drop) do
    return snapshotResult (← Meta.evalExpr Nat nat term)
  let arrayNat := mkApp (Lean.mkConst ``Array [Level.zero]) nat
  Meta.withLocalDeclD `literals arrayNat fun literals => do
    let values ← IO.mkRef (#[] : Array Nat)
    let term ← Meta.transform term (pre := fun e => do
      let .const name levels := e | return .continue
      if name == ``List.take then
        return .done (Lean.mkConst ``snapshotTake levels)
      if name == ``List.drop then
        return .done (Lean.mkConst ``snapshotDrop levels)
      unless isNoncomputable env name do return .continue
      let some (.defnInfo info) := env.find? name | return .continue
      let body := info.value.instantiateLevelParams info.levelParams levels
      let body ← Meta.transform body (pre := fun sub => do
        if let .lit (.natVal value) := sub then
          if value > 18446744073709551615 then
            let index := (← values.get).size
            values.modify (·.push value)
            return .done (mkApp2 (Lean.mkConst ``snapshotLiteral) literals (mkNatLit index))
        return .continue)
      return .visit body)
    let args ← values.get
    if args.isEmpty then
      return snapshotResult (← Meta.evalExpr Nat nat term)
    let expression ← Meta.mkLambdaFVars #[literals] term
    let run ← Meta.evalExpr (Array Nat → Nat) (mkForall `literals .default arrayNat nat) expression
    pure (snapshotResult (run args))
