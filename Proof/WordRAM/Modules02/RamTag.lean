import RamCycleOffer
import RamPatchOffer

/-! The four decimal digits identify a patch within the fixed catalogue.
An emitted entry has a marks packet followed by its record packet. -/

namespace DFlat.Ram.Local
open Plane

def tag (i : Fin 8202) : List ℕ :=
  [i.val / 10 / 10 / 10, i.val / 10 / 10 % 10, i.val / 10 % 10, i.val % 10]

@[simp] theorem tag_size (i : Fin 8202) : (tag i).length = 4 := rfl

theorem tag_small (i : Fin 8202) : ∀ k ∈ tag i, k ≤ 12 := by
  intro k hk
  have bound := i.isLt
  simp only [tag, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> omega

theorem tag_inj : Function.Injective tag := by
  intro i j eq
  apply Fin.ext
  simp only [tag, List.cons.injEq] at eq
  omega

variable {N K : ℕ}

theorem decode_emitOne (es : List (Entry N)) :
    decodePackets (es.flatMap emitOne) =
      es.flatMap (fun e => [e.marks.map Fin.val, e.data]) := by
  have packets : es.flatMap emitOne =
      (es.flatMap (fun e => [e.marks.map Fin.val, e.data])).flatMap packet := by
    simp only [List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [packets, decodePackets_flatMap]

private def dataPackets : List (List ℕ) → List (List ℕ)
  | _ :: data :: rest => data :: dataPackets rest
  | _ => []

/-- Decode the even-length sequence of marks and record packets, and
retain the record packet from each complete pair. -/
def decodeData (words : List ℕ) : List (List ℕ) :=
  dataPackets (decodePackets words)

theorem decode_emitOne_data (es : List (Entry N)) :
    decodeData (es.flatMap emitOne) = es.map Entry.data := by
  unfold decodeData
  rw [decode_emitOne]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_cons]
    exact congrArg (List.cons e.data) ih

theorem emitOne_data_eq {es : List (Entry N)} {fs : List (Entry K)}
    (same : es.flatMap emitOne = fs.flatMap emitOne) :
    es.map Entry.data = fs.map Entry.data := by
  simpa only [decode_emitOne_data] using congrArg decodeData same

variable {n m f : ℕ} {G : Rotation n m f}

theorem cycle_emit_inj (r : G.Rows) :
    Function.Injective (fun ds : List (List (Plane.Dart m)) =>
      (ds.map (cycleEntry r)).flatMap emitOne) := by
  intro ds es same
  have data : ds.map encodeCycle = es.map encodeCycle := by
    simpa only [List.map_map, Function.comp_def, cycleEntry, item] using emitOne_data_eq same
  apply encodeCycle_flatMap_injective m
  simpa only [List.flatMap_def] using congrArg List.flatten data

private theorem tagged_record_agrees {p : Fin 8202 → Trace.Patch}
    {a b : Fin 8202 × Find.MapV n}
    (same : tag a.1 ++ record (p a.1) a.2 = tag b.1 ++ record (p b.1) b.2) :
    a.1 = b.1 ∧ Find.agrees (p a.1) a.2 b.2 := by
  have first := congrArg (List.take 4) same
  rw [List.take_left' (tag_size _), List.take_left' (tag_size _)] at first
  have eq := tag_inj first
  refine ⟨eq, record_eq_agrees ?_⟩
  rw [← eq] at same
  exact List.append_cancel_left same

theorem patch_emit_agrees (r : G.Rows) (p : Fin 8202 → Trace.Patch)
    {xs ys : List (Fin 8202 × Find.MapV n)}
    (same :
      (xs.map (fun a => patchEntry r (p a.1) (tag a.1) a.2)).flatMap emitOne =
        (ys.map (fun b => patchEntry r (p b.1) (tag b.1) b.2)).flatMap emitOne) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ Find.agrees (p a.1) a.2 b.2) xs ys := by
  have data : xs.map (fun a => tag a.1 ++ record (p a.1) a.2) =
      ys.map (fun b => tag b.1 ++ record (p b.1) b.2) := by
    simpa only [List.map_map, Function.comp_def, patchEntry, item] using emitOne_data_eq same
  clear same
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b bs => simp at data
  | cons a as ih =>
    cases ys with
    | nil => simp at data
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at data
      exact .cons (tagged_record_agrees data.1) (ih data.2)

end DFlat.Ram.Local
