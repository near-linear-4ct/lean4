import RamStackMeta

/-! Save the short outer boundary on the local cell's call frame. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute Dispatch

private def rimEntries (locals names : List Nat) : List Stack.Entry :=
  [⟨709,711,locals⟩,⟨710,711,names⟩]

def rimFrame (locals names : List Nat) (kind : Nat) : List Nat :=
  Stack.serialized (rimEntries locals names) ++ [kind]

@[simp] theorem rim_frame_length (locals names : List Nat) (kind : Nat) :
    (rimFrame locals names kind).length = locals.length+names.length+3 := by
  simp [rimFrame,rimEntries,Stack.serialized]; omega

def saveRim : Cmd := .seq (Stack.pushAll buf sp [(709,711),(710,711)]) (pushMeta [712])

def restoreRim : Cmd := .seq (popMeta [712]) (Stack.popAll buf sp [(709,711),(710,711)])

theorem ram_save_rim {w cap kind : Nat} {old locals names : List Nat} {s : State}
    (stack : held cap old s) (shape : locals.length = names.length) (short : locals.length ≤ 5)
    (count : s.regs 711 = locals.length) (atKind : s.regs 712 = kind)
    (localAt : (s.arrs 709).take locals.length = locals) (namesAt : (s.arrs 710).take names.length = names)
    (room : old.length+(rimFrame locals names kind).length ≤ cap)
    (fit : cap+10 < 2^w) (words : ∀ x ∈ locals ++ names ++ [kind], x < 2^w) :
    ∃ t time, Exec w saveRim s t time ∧ time ≤ 500 ∧ held cap (old ++ rimFrame locals names kind) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  let data := rimEntries locals names
  have ready (p : Stack.Entry) (h : p ∈ data) :
      buf ≠ p.arr ∧ p.lengthReg ≠ 94 ∧ sp ≠ p.lengthReg := by
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · change buf ≠ 709 ∧ (711 : Reg) ≠ 94 ∧ sp ≠ 711; decide
    · change buf ≠ 710 ∧ (711 : Reg) ≠ 94 ∧ sp ≠ 711; decide
  have src (p : Stack.Entry) (h : p ∈ data) :
      s.regs p.lengthReg = p.words.length ∧ (s.arrs p.arr).take p.words.length = p.words := by
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨count,localAt⟩
    · exact ⟨count.trans shape,namesAt⟩
  have fitData (p : Stack.Entry) (h : p ∈ data) (x : Nat) (mem : x ∈ p.words) : x < 2^w := by
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact words x (by simp [mem])
    · exact words x (by simp [mem])
  have size : (Stack.serialized data).length = locals.length+names.length+2 := by
    simp [data,rimEntries,Stack.serialized]; omega
  have room' : old.length+(Stack.serialized data).length+1 ≤ cap := by
    rw [rim_frame_length] at room
    omega
  obtain ⟨u,k,save,cost,payload,memU,regsU⟩ :=
    Stack.push_all_spec (by decide) fit stack ready src (by omega) fitData
  have value := (regsU 712 (by decide) (by decide)).trans atKind
  obtain ⟨t,l,tag,fee,heldT,memT,regsT⟩ := ram_push_meta [712] payload (by simpa using room') fit (by
    intro r h
    have h' : r = 712 := List.mem_singleton.mp h
    subst r
    exact ⟨by decide,by rw [value]; exact words kind (by simp)⟩)
  refine ⟨t,k+l,save.seq tag,by simp at fee; omega,?_,
    fun a ne => (memT a ne).trans (memU a ne),fun r h₁ h₂ => (regsT r h₁).trans (regsU r h₁ h₂)⟩
  simpa only [List.map_cons,List.map_nil,value,List.append_assoc,rimFrame] using heldT

theorem ram_restore_rim {w cap kind : Nat} {old locals names : List Nat} {s : State}
    (stack : held cap (old ++ rimFrame locals names kind) s)
    (shape : locals.length = names.length) (short : locals.length ≤ 5)
    (fit : cap+10 < 2^w) (words : ∀ x ∈ locals ++ names ++ [kind], x < 2^w) :
    ∃ t time, Exec w restoreRim s t time ∧ time ≤ 500 ∧ held cap old t ∧
      t.arrs 709 = locals ∧ t.arrs 710 = names ∧ t.regs 711 = locals.length ∧ t.regs 712 = kind ∧
      (∀ a, a ≠ 709 → a ≠ 710 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ sp → r ≠ 94 → r ≠ 711 → r ≠ 712 → t.regs r = s.regs r := by
  let data := rimEntries locals names
  let saved := ([(712,kind)] : List (Reg × Nat))
  have filled : held cap ((old ++ Stack.serialized data) ++ saved.map Prod.snd) s := by
    change held cap ((old ++ Stack.serialized data) ++ [kind]) s
    rw [List.append_assoc]
    exact stack
  obtain ⟨u,ku,tag,feeU,payload,regsU,arrU,frameU⟩ :=
    ram_pop_meta saved filled fit (by change ([712] : List Reg).Nodup; simp) (by
      intro p h
      have eq : p = (712,kind) := List.mem_singleton.mp h
      subst p
      exact ⟨by change (712 : Reg) ≠ sp; decide,words kind (by simp)⟩)
  have existsKind : u.regs 712 = kind := regsU (712,kind) List.mem_cons_self
  have ready (p : Stack.Entry) (h : p ∈ data) :
      buf ≠ p.arr ∧ p.lengthReg ≠ 94 ∧ sp ≠ p.lengthReg := by
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · change buf ≠ 709 ∧ (711 : Reg) ≠ 94 ∧ sp ≠ 711; decide
    · change buf ≠ 710 ∧ (711 : Reg) ≠ 94 ∧ sp ≠ 711; decide
  obtain ⟨t,kt,pop,feeT,heldT,loaded,mem,regs⟩ := Stack.pop_all_spec (entries := data)
    (by decide : sp ≠ 94) fit payload ready (by change ([709,710] : List Arr).Nodup; decide)
    (by
      intro x hx y hy _
      simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [shape])
    (by
      intro p h x mem
      simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact words x (by simp [mem])
      · exact words x (by simp [mem]))
  have unchanged (r : Reg) (hsp : r ≠ sp) (h94 : r ≠ 94) (hl : r ≠ 711) :
      t.regs r = u.regs r := regs r hsp h94 (by
    intro p h
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact hl)
  have left := loaded ⟨709,711,locals⟩ List.mem_cons_self
  have right := loaded ⟨710,711,names⟩ (by simp [data,rimEntries])
  have size : (Stack.serialized data).length = locals.length+names.length+2 := by
    simp [data,rimEntries,Stack.serialized]; omega
  refine ⟨t,ku+kt,tag.seq pop,by change ku ≤ 10 at feeU; omega,heldT,left.1,right.1,left.2,
    (unchanged 712 (by decide) (by decide) (by decide)).trans existsKind,?_,?_⟩
  · intro a l r
    refine (mem a ?_).trans (congrFun arrU a)
    intro p h
    simp only [data,rimEntries,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact l
    · exact r
  · intro r hs hh hc hk
    exact (unchanged r hs hh hc).trans (frameU r hs (by simpa [saved] using hk))

end DFlat.Ram.Board
