import RamBatchInput
import RamGatherOffset

/-! For a whole catalogue, one body collects the current colors and
component labels for a ring and writes its single improvement request. -/
namespace DFlat.Ram.Batch
open GraphMinor.Compute Physical Simultaneous Outside

variable {K N M : ℕ}

theorem one_request (k : Fin K → ℕ) (short : ∀ i, k i ≤ 18) (tests : Fin K → List Color → Bool) :
    ∃ (a L C : ℕ) (cmd : Cmd), 500 < a ∧
    ∀ {N M w : ℕ} {H : Fin N → Fin N → Prop} {c : Fin N → Color}
      (T : Tags H c) (ids : Fin M → Fin K) (border : Fin M → List (Fin N)) (q : Fin M → Request),
      (∀ i, (border i).length = k (ids i)) →
      Can H c ids border tests → Requests T ids border tests q →
      N+40*M+K+100 < 2^w → L < 2^w →
      ∀ i (s : State), Input T ids border s → s.regs 481 = (i : Fin M).val →
        ∃ t time, Exec w cmd s t time ∧ time ≤ C ∧
          Input T ids border t ∧ t.arrs a = Pattern.encode (q i) ∧
          (∀ j : ℕ, j ≠ a → j < 460 ∨ 463 < j → t.arrs j = s.arrs j) ∧
          (∀ j : ℕ, j ≠ 94 → j ≠ 478 → j ≠ 479 → j ≠ 480 → t.regs j = s.regs j) := by
  obtain ⟨A,L,C,out⟩ := Pattern.ram_dispatch k short tests
  let a : ℕ := A+501
  obtain ⟨cmd,go⟩ := out a (Nat.le_add_right _ _)
  have ample : 500 < a := Nat.lt_of_lt_of_le (by decide : 500 < 501) (Nat.le_add_left _ _)
  refine ⟨a,L,5020+C,.seq Pattern.gatherOffset cmd,ample,?_⟩
  intro N M w H c T ids border q size can requests fits wide i s inp atI
  obtain ⟨v,ticks,run,tm,_,_,tag,colors,labels,arrays,regs⟩ :=
    Pattern.ram_gather_offset i (ids i) (border i) c T.label (by rw [size];exact short _)
      atI (inp.rows.idAt i) (inp.rows.lenAt i) (inp.rows.vertex i)
      inp.color inp.label inp.bound fits
  have cols (j) (h : j < k (ids i)) :
      (v.arrs 460)[j]? = some (((border i).map c)[j]?.getD 0).val := by
    have lt : j < ((border i).map c).length := by rw [List.length_map,size];exact h
    rw [colors,List.getElem?_map,List.getElem?_eq_getElem lt];rfl
  have labs (t : Fin 3) (j) (h : j < k (ids i)) :
      (v.arrs (Pattern.labelArray t))[j]? =
        some ((FirstPattern.labelsOn T (border i) t)[j]?.getD 0) := by
    have lt : j < ((border i).map (T.label t)).length := by rw [List.length_map,size];exact h
    rw [Pattern.labelArray,labels,FirstPattern.labelsOn,List.getElem?_eq_getElem lt];rfl
  obtain ⟨u,j,p,ex,cost,data,_,_,eq,_,_,_,reg,keep⟩ :=
    go (ids i) T (border i) (size i) w v tag (by omega) (by omega) wide cols labs
      (by
        intro t x m
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
        exact Nat.lt_trans (inp.bound t v) (by omega)) (can i)
  have e : p = q i := Option.some.inj (eq.symm.trans (requests i).1)
  have mem (j : ℕ) (h : j ≠ a) (lo : j < 460 ∨ 463 < j) :
      u.arrs j = s.arrs j := (keep j h).trans (arrays j lo)
  have same (j : ℕ) (h0 : j ≠ 94) (h1 : j ≠ 478) (h2 : j ≠ 479) (h3 : j ≠ 480) :
      u.regs j = s.regs j := (congrFun reg j).trans (regs _ h0 h1 h2 h3)
  exact ⟨u,_,run.seq ex,by omega,
    inp.keep (fun j h => mem j (by omega) (by omega)) (same _ (by decide) (by decide)
      (by decide) (by decide)) (same _ (by decide) (by decide) (by decide) (by decide)),
    by rw [← e];exact data,mem,same⟩

#print axioms one_request
end DFlat.Ram.Batch
