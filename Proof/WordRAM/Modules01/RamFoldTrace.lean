import RamFold
import RamOffer

/-! The abstract trace of the vertex fold agrees with grouped greedy
selection on the emitted words and the number of selected entries. -/

namespace DFlat.Ram.Local
open Physical

variable {N : Nat}

def applyChoice (z : FoldState N) (o : Option (Entry N)) : FoldState N :=
  ⟨advance z.used o, z.output ++ emitChoice o, z.count + o.toList.length⟩

def traceOf (groups : Fin N → List (Entry N)) (j : Nat) : FoldState N :=
  ((List.finRange N).take j).foldl (fun z i => applyChoice z (chooseOne (groups i) z.used))
    (FoldState.empty N)

theorem trace_zero (groups : Fin N → List (Entry N)) : traceOf groups 0 = FoldState.empty N := by
  simp [traceOf]

theorem trace_step (groups : Fin N → List (Entry N)) (i : Fin N) :
    traceOf groups (i.val+1) =
      applyChoice (traceOf groups i.val) (chooseOne (groups i) (traceOf groups i.val).used) := by
  have within : i.val < (List.finRange N).length := by simp
  have atIndex : (List.finRange N)[i.val] = i := by rw [List.getElem_finRange]; rfl
  rw [traceOf, List.take_succ_eq_append_getElem within, atIndex, List.foldl_append]
  rfl

private theorem trace_list (groups : List (List (Entry N))) (z : FoldState N) :
    let done := groups.foldl (fun x g => applyChoice x (chooseOne g x.used)) z
    let chosen := chooseMany groups z.used
    done.output = z.output ++ chosen.flatMap emitOne ∧ done.count = z.count + chosen.length := by
  induction groups generalizing z with
  | nil => simp [chooseMany]
  | cons g gs ih =>
    simpa [chooseMany, applyChoice, emitChoice, List.append_assoc, Nat.add_assoc] using
      ih (applyChoice z (chooseOne g z.used))

theorem trace_final (groups : Fin N → List (Entry N)) :
    (traceOf groups N).output =
        (chooseMany ((List.finRange N).map groups) (fun _ => false)).flatMap emitOne ∧
      (traceOf groups N).count = (chooseMany ((List.finRange N).map groups) (fun _ => false)).length := by
  simpa [traceOf, List.take_of_length_le, List.foldl_map, FoldState.empty] using
    trace_list ((List.finRange N).map groups) (FoldState.empty N)

theorem advance_iff (used : Fin N → Bool) (e : Entry N) (x : Fin N) :
    advance used (some e) x = true ↔ used x = true ∨ x ∈ e.marks :=
  Find.mem_add e.marks used x

end DFlat.Ram.Local
