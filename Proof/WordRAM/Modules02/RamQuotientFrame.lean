import RamBoardChild
import RamStackMeta

/-! A cell call saves the exact simple quotient endpoints and the
filled-vertex map. The recursive answer stays in the standard output
array while the caller restores the disk used for Kempe operations. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Dispatch

def endpointWords {n e f : Nat} (S : Rotation n e f) (b : Bool) : List Nat :=
  List.ofFn (fun i : Fin e => (S.tail (i,b)).val)

def mapWords {N M : Nat} (map : Fin N → Fin M) : List Nat := List.ofFn (fun x => (map x).val)

private def quotientEntries {n e f N : Nat} (S : Rotation n e f) (map : Fin N → Fin (n+1))
    (load : Bool) : List Stack.Entry :=
  [⟨if load then 36 else 233, if load then 37 else 153, endpointWords S false⟩,
   ⟨if load then 37 else 234, if load then 37 else 153, endpointWords S true⟩,
   ⟨708,708,mapWords map⟩]

def quotientFrame {n e f N : Nat} (S : Rotation n e f) (map : Fin N → Fin (n+1))
    (localSize : Nat) : List Nat :=
  Stack.serialized (quotientEntries S map false) ++ [n+1,localSize]

@[simp] theorem quotient_frame_length {n e f N : Nat} (S : Rotation n e f)
    (map : Fin N → Fin (n+1)) (localSize : Nat) :
    (quotientFrame S map localSize).length = 2*e+N+5 := by
  simp [quotientFrame,quotientEntries,Stack.serialized,endpointWords,mapWords]; omega

def saveQuotient : Cmd :=
  .seq (Stack.pushAll buf sp [(233,153),(234,153),(708,708)]) (pushMeta [151,650])

def restoreQuotient : Cmd :=
  .seq (popMeta [151,650])
    (.seq (Stack.popAll buf sp [(36,37),(37,37),(708,708)]) (.assign 30 (.reg 151)))

private theorem read_prefix {N : Nat} {xs : List Nat} (words : Fin N → Nat)
    (read : ∀ i : Fin N, xs[i.val]? = some (words i)) :
    xs.take N = List.ofFn words := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < N
  · simpa [List.getElem?_take,List.getElem?_ofFn,h] using read ⟨j,h⟩
  · simp [h]

private theorem quotient_fits {n e f N w : Nat} (S : Rotation n e f) (map : Fin N → Fin (n+1))
    (load : Bool) (wide : n+1 < 2^w) (p : Stack.Entry) (hp : p ∈ quotientEntries S map load)
    (x : Nat) (hx : x ∈ p.words) : x < 2^w := by
  simp only [quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (S.tail (i,false)).isLt.trans wide
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (S.tail (i,true)).isLt.trans wide
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (map i).isLt.trans wide

theorem ram_save_quotient {n e f N w cap localSize : Nat} {S : Rotation n e f}
    {old : List Nat} {s : State} (map : Fin N → Fin (n+1))
    (packed : Child.Packed s S) (boardSize : s.regs 708 = N) (pieceSize : s.regs 650 = localSize)
    (read : ∀ x, (s.arrs 708)[x.val]? = some (map x).val)
    (stack : held cap old s) (room : old.length+(quotientFrame S map localSize).length ≤ cap)
    (fit : cap+100 < 2^w) (width : n+1+localSize+20 < 2^w) :
    ∃ t time, Exec w saveQuotient s t time ∧ time ≤ 180*(e+N+1) ∧
      held cap (old ++ quotientFrame S map localSize) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  let entries := quotientEntries S map false
  have source (p : Stack.Entry) (hp : p ∈ entries) :
      s.regs p.lengthReg = p.words.length ∧ (s.arrs p.arr).take p.words.length = p.words := by
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · simpa [endpointWords] using ⟨packed.edges,read_prefix (fun i => (S.tail (i,false)).val)
        (fun i => packed.tail (i,false))⟩
    · simpa [endpointWords] using ⟨packed.edges,read_prefix (fun i => (S.tail (i,true)).val)
        (fun i => packed.tail (i,true))⟩
    · simpa [mapWords] using ⟨boardSize,read_prefix (fun i => (map i).val) read⟩
  have space : old.length+(Stack.serialized entries).length+2 ≤ cap := by
    simpa only [quotientFrame,List.length_append,List.length_cons,List.length_nil,← Nat.add_assoc] using room
  have safeEntry (p : Stack.Entry) (hp : p ∈ entries) :
      buf ≠ p.arr ∧ p.lengthReg ≠ 94 ∧ sp ≠ p.lengthReg := by
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · change buf ≠ 233 ∧ (153 : Reg) ≠ 94 ∧ sp ≠ 153; decide
    · change buf ≠ 234 ∧ (153 : Reg) ≠ 94 ∧ sp ≠ 153; decide
    · change buf ≠ 708 ∧ (708 : Reg) ≠ 94 ∧ sp ≠ 708; decide
  obtain ⟨u,ku,runU,feeU,stored,memU,regsU⟩ := Stack.push_all_spec (entries := entries)
    (by decide : sp ≠ 94) (by omega : cap+10 < 2^w) stack safeEntry source
    (by omega) (quotient_fits S map false (by omega))
  have safe (r : Reg) (hr : r ∈ ([151,650] : List Reg)) : r ≠ sp ∧ u.regs r < 2^w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨by decide,((regsU 151 (by decide) (by decide)).trans packed.order) ▸ (by omega)⟩
    · exact ⟨by decide,((regsU 650 (by decide) (by decide)).trans pieceSize) ▸ (by omega)⟩
  obtain ⟨t,kt,runT,feeT,full,memT,regsT⟩ := ram_push_meta [151,650] stored
    (by simpa only [List.length_append,List.length_cons,List.length_nil] using space) (by omega) safe
  have registerData : ([151,650] : List Reg).map u.regs = [n+1,localSize] := by
    simp [(regsU 151 (by decide) (by decide)).trans packed.order,
      (regsU 650 (by decide) (by decide)).trans pieceSize]
  have cost : (Stack.serialized entries).length ≤ 2*e+N+3 := by
    simp [Stack.serialized,entries,quotientEntries,endpointWords,mapWords]; omega
  exact ⟨t,ku+kt,runU.seq runT,by simp at feeT; omega,
    by simpa only [registerData,quotientFrame,List.append_assoc] using full,
    fun a h => (memT a h).trans (memU a h),
    fun r h₀ h₁ => (regsT r h₀).trans (regsU r h₀ h₁)⟩

theorem ram_restore_quotient {n e f N w cap localSize : Nat} {S : Rotation n e f}
    {old : List Nat} {s : State} (map : Fin N → Fin (n+1))
    (stack : held cap (old ++ quotientFrame S map localSize) s)
    (fit : cap+100 < 2^w) (width : n+1+localSize+20 < 2^w) :
    ∃ t time, Exec w restoreQuotient s t time ∧ time ≤ 180*(e+N+1) ∧
      held cap old t ∧ t.regs 30 = n+1 ∧ Endpoints t S ∧ t.regs 650 = localSize ∧ t.regs 708 = N ∧
      (∀ i, (t.arrs 708)[i.val]? = some (map i).val) ∧
      ∀ a, a ≠ 36 → a ≠ 37 → a ≠ 708 → t.arrs a = s.arrs a := by
  let entries := quotientEntries S map true
  let registerData : List (Reg × Nat) := [(151,n+1),(650,localSize)]
  have mask : held cap ((old ++ Stack.serialized entries) ++ registerData.map Prod.snd) s := by
    change held cap ((old ++ Stack.serialized entries) ++ [n+1,localSize]) s
    rw [List.append_assoc]
    exact stack
  have metaOK (p : Reg × Nat) (hp : p ∈ registerData) : p.1 ≠ sp ∧ p.2 < 2^w := by
    simp only [registerData,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨by change (151 : Reg) ≠ sp; decide,by dsimp; omega⟩
    · exact ⟨by change (650 : Reg) ≠ sp; decide,by dsimp; omega⟩
  obtain ⟨u,ku,runU,feeU,body,regsU,memU,_⟩ :=
    ram_pop_meta registerData mask (by omega : cap+10 < 2^w)
      (by change ([151,650] : List Reg).Nodup; decide) metaOK
  have agree (p : Stack.Entry) (hp : p ∈ entries) (q : Stack.Entry) (hq : q ∈ entries)
      (eq : p.lengthReg = q.lengthReg) : p.words.length = q.words.length := by
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp hq
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
      simp_all [endpointWords]
  have safeEntry (p : Stack.Entry) (hp : p ∈ entries) :
      buf ≠ p.arr ∧ p.lengthReg ≠ 94 ∧ sp ≠ p.lengthReg := by
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · change buf ≠ 36 ∧ (37 : Reg) ≠ 94 ∧ sp ≠ 37; decide
    · change buf ≠ 37 ∧ (37 : Reg) ≠ 94 ∧ sp ≠ 37; decide
    · change buf ≠ 708 ∧ (708 : Reg) ≠ 94 ∧ sp ≠ 708; decide
  obtain ⟨v,kv,runV,feeV,gone,loads,memV,regsV⟩ := Stack.pop_all_spec (entries := entries)
    (by decide : sp ≠ 94) (by omega : cap+10 < 2^w) body
    safeEntry (by change ([36,37,708] : List Arr).Nodup; decide) agree (quotient_fits S map true (by omega))
  have cert (r : Reg) (ne₀ : r ≠ 37) (ne₁ : r ≠ 708) (ne₂ : r ≠ 94) (ne₃ : r ≠ sp) :
      v.regs r = u.regs r := by
    apply regsV r ne₃ ne₂
    intro p hp
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ne₀
    · exact ne₀
    · exact ne₁
  have newN : v.regs 151 = n+1 :=
    (cert 151 (by decide) (by decide) (by decide) (by decide)).trans (regsU (151,n+1) List.mem_cons_self)
  let t := v.setReg 30 (n+1)
  have final : Exec w (.assign 30 (.reg 151)) v t 2 :=
    .assign (by simp [newN,show n+1 < 2^w by omega])
  have run : Exec w restoreQuotient s t (ku+(kv+2)) := runU.seq (runV.seq final)
  have left := loads (entries.get ⟨0,by change 0 < 3; decide⟩) (List.get_mem _ _)
  have right := loads (entries.get ⟨1,by change 1 < 3; decide⟩) (List.get_mem _ _)
  have mapV := loads (entries.get ⟨2,by change 2 < 3; decide⟩) (List.get_mem _ _)
  have leftWords : t.arrs 36 = endpointWords S false := left.1
  have rightWords : t.arrs 37 = endpointWords S true := right.1
  have mapT : t.arrs 708 = mapWords map := mapV.1
  have edge : t.regs 37 = e := by simpa [t,entries,quotientEntries,endpointWords] using left.2
  have count : t.regs 708 = N := by simpa [t,entries,quotientEntries,mapWords] using mapV.2
  have cost : (Stack.serialized entries).length ≤ 2*e+N+3 := by
    simp [Stack.serialized,entries,quotientEntries,endpointWords,mapWords]; omega
  refine ⟨t,_,run,by simp [registerData] at feeU; omega,?_,rfl,⟨edge,?_⟩,?_,count,?_,?_⟩
  · simpa [held,Stack.Holds,t,show sp ≠ 30 by decide] using gone
  · rintro ⟨i,bit⟩
    cases bit
    · change (t.arrs 36)[i.val]? = some (S.tail (i,false)).val
      simp [leftWords,endpointWords,i.isLt]
    · change (t.arrs 37)[i.val]? = some (S.tail (i,true)).val
      simp [rightWords,endpointWords,i.isLt]
  · exact (cert 650 (by decide) (by decide) (by decide) (by decide)).trans
      (regsU (650,localSize) (by simp [registerData]))
  · intro i
    simp [mapT,mapWords,i.isLt]
  · intro j a b c
    refine (memV j ?_).trans (congrFun memU j)
    intro p hp
    simp only [entries,quotientEntries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c

end DFlat.Ram.Board
