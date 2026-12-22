import Lean
import StaticCorners

namespace DFlat.Cartwheel.Minor
open Lean Elab Term Meta

private def indexExpr {α : Type} [ToExpr α] : Index α → Expr
  | .nil => mkApp (mkConst ``Index.nil) (toTypeExpr α)
  | .node z e o => mkApp4 (mkConst ``Index.node) (toTypeExpr α)
      (toExpr z) (indexExpr e) (indexExpr o)

private instance {α : Type} [ToExpr α] : ToExpr (Index α) where
  toExpr := indexExpr
  toTypeExpr := mkApp (mkConst ``Index) (toTypeExpr α)

syntax (name := cornerTableLit) "corner_table% " term:max term:max : term

/-- Materialize a small, closed chart table. PreparedCorners proves the
result agrees with the reference table in the kernel. -/
@[term_elab cornerTableLit] unsafe def elabCornerTableLit : TermElab := fun stx _ => do
  let `(corner_table% $d $b) := stx | throwUnsupportedSyntax
  let expression ← elabTerm (← `(compiledCornerTable $d $b)) none
  let table ← evalExpr CornerCandidates (mkConst ``CornerCandidates) (← instantiateMVars expression)
  return toExpr table

end DFlat.Cartwheel.Minor
