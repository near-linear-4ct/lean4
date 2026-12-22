import RamStack

/-! Save a fixed selection of array prefixes and restore it in reverse
order. Entries that share a length register must agree on its value. -/

namespace DFlat.Ram.Stack
open GraphMinor.Compute

structure Entry where
  arr : Arr
  lengthReg : Reg
  words : List Nat

def Entry.selection (entry : Entry) : Arr × Reg := (entry.arr, entry.lengthReg)

def serialized (entries : List Entry) : List Nat :=
  entries.flatMap (fun entry => entry.words ++ [entry.words.length])

def pushAll (buf : Arr) (sp : Reg) : List (Arr × Reg) → Cmd
  | [] => .skip
  | (arr,r) :: rest => .seq (push buf sp r arr) (pushAll buf sp rest)

def popAll (buf : Arr) (sp : Reg) : List (Arr × Reg) → Cmd
  | [] => .skip
  | (arr,r) :: rest => .seq (popAll buf sp rest) (pop buf sp r arr)

private theorem serialized_cons (entry : Entry) (rest : List Entry) :
    serialized (entry :: rest) = (entry.words ++ [entry.words.length]) ++ serialized rest := rfl

private theorem frame_assoc (frames : List Nat) (entry : Entry) (rest : List Entry) :
    (frames ++ entry.words ++ [entry.words.length]) ++ serialized rest = frames ++ serialized (entry :: rest) := by
  simp only [serialized_cons, List.append_assoc]

variable {w capacity : Nat} {buf : Arr} {sp : Reg} {entries : List Entry} {frames : List Nat} {s : State}

theorem push_all_spec (spFresh : sp ≠ 94) (width : capacity+10 < 2^w)
    (held : Holds buf sp capacity frames s)
    (safe : ∀ e ∈ entries, buf ≠ e.arr ∧ e.lengthReg ≠ 94 ∧ sp ≠ e.lengthReg)
    (source : ∀ e ∈ entries, s.regs e.lengthReg = e.words.length ∧ (s.arrs e.arr).take e.words.length = e.words)
    (room : frames.length+(serialized entries).length ≤ capacity)
    (fits : ∀ e ∈ entries, ∀ x ∈ e.words, x < 2^w) :
    ∃ t time, Exec w (pushAll buf sp (entries.map Entry.selection)) s t time ∧
      time ≤ 40*(serialized entries).length+1 ∧ Holds buf sp capacity (frames ++ serialized entries) t ∧
      (∀ j : Arr, j ≠ buf → t.arrs j = s.arrs j) ∧ ∀ r : Reg, r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  induction entries generalizing frames s with
  | nil =>
    exact ⟨s,1,.skip _,by simp [serialized],by simpa [serialized] using held,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | cons e rest ih =>
    have eSafe := safe e List.mem_cons_self
    have eSource := source e List.mem_cons_self
    have eRoom : frames.length+e.words.length+1 ≤ capacity := by
      simp only [serialized_cons, List.length_append, List.length_singleton] at room
      omega
    obtain ⟨u,k,run,time,stored,arrays,regs⟩ := push_spec eSafe.1 spFresh eSafe.2.1 eSafe.2.2 width
      held eSource.1 eSource.2 eRoom (fits e List.mem_cons_self)
    have roomTail : (frames ++ e.words ++ [e.words.length]).length+(serialized rest).length ≤ capacity := by
      simpa only [serialized_cons, List.length_append, List.length_singleton, Nat.add_assoc] using room
    have sourceTail (x : Entry) (mem : x ∈ rest) :
        u.regs x.lengthReg = x.words.length ∧ (u.arrs x.arr).take x.words.length = x.words := by
      have inAll := List.mem_cons_of_mem e mem
      have localSafe := safe x inAll
      rw [regs x.lengthReg localSafe.2.2.symm localSafe.2.1, arrays x.arr localSafe.1.symm]
      exact source x inAll
    obtain ⟨t,m,loop,cost,full,arrFrame,regFrame⟩ := ih stored
      (fun x mem => safe x (List.mem_cons_of_mem _ mem)) sourceTail roomTail
      (fun x mem => fits x (List.mem_cons_of_mem _ mem))
    refine ⟨t,k+m,run.seq loop,?_,?_,fun j ne => (arrFrame j ne).trans (arrays j ne),
      fun r hsp h94 => (regFrame r hsp h94).trans (regs r hsp h94)⟩
    · rw [serialized_cons, List.length_append, List.length_append, List.length_singleton]
      omega
    · rwa [frame_assoc] at full

theorem pop_all_spec (spFresh : sp ≠ 94) (width : capacity+10 < 2^w)
    (held : Holds buf sp capacity (frames ++ serialized entries) s)
    (safe : ∀ e ∈ entries, buf ≠ e.arr ∧ e.lengthReg ≠ 94 ∧ sp ≠ e.lengthReg)
    (distinct : (entries.map Entry.arr).Nodup)
    (agree : ∀ e ∈ entries, ∀ f ∈ entries, e.lengthReg = f.lengthReg → e.words.length = f.words.length)
    (fits : ∀ e ∈ entries, ∀ x ∈ e.words, x < 2^w) :
    ∃ t time, Exec w (popAll buf sp (entries.map Entry.selection)) s t time ∧
      time ≤ 40*(serialized entries).length+1 ∧ Holds buf sp capacity frames t ∧
      (∀ e ∈ entries, t.arrs e.arr = e.words ∧ t.regs e.lengthReg = e.words.length) ∧
      (∀ j : Arr, (∀ e ∈ entries, j ≠ e.arr) → t.arrs j = s.arrs j) ∧
      ∀ r : Reg, r ≠ sp → r ≠ 94 → (∀ e ∈ entries, r ≠ e.lengthReg) → t.regs r = s.regs r := by
  induction entries generalizing frames s with
  | nil =>
    refine ⟨s,1,.skip _,by simp [serialized],by simpa [serialized] using held,?_,
      fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    simp
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    have startTail : Holds buf sp capacity ((frames ++ e.words ++ [e.words.length]) ++ serialized rest) s := by
      rw [frame_assoc]
      exact held
    obtain ⟨u,k,tailRun,time,stored,tailValues,tailArr,tailReg⟩ := ih startTail
      (fun x mem => safe x (List.mem_cons_of_mem _ mem)) distinct.2
      (fun x hx y hy => agree x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun x mem => fits x (List.mem_cons_of_mem _ mem))
    have eSafe := safe e List.mem_cons_self
    obtain ⟨t,m,headRun,cost,older,savedArray,savedLen,arrFrame,regFrame⟩ :=
      pop_spec eSafe.1 spFresh eSafe.2.1 eSafe.2.2 width stored (fits e List.mem_cons_self)
    refine ⟨t,k+m,tailRun.seq headRun,?_,older,?_,?_,?_⟩
    · rw [serialized_cons, List.length_append, List.length_append, List.length_singleton]
      omega
    · intro x mem
      rcases List.mem_cons.mp mem with eq | tailMem
      · rw [eq]
        exact ⟨savedArray,savedLen⟩
      · have earlier := tailValues x tailMem
        have arrNe : x.arr ≠ e.arr := fun eq => distinct.1 (List.mem_map.mpr ⟨x,tailMem,eq⟩)
        refine ⟨(arrFrame x.arr arrNe).trans earlier.1,?_⟩
        by_cases same : x.lengthReg = e.lengthReg
        · rw [same,savedLen]
          exact agree e List.mem_cons_self x (List.mem_cons_of_mem _ tailMem) same.symm
        · have xSafe := safe x (List.mem_cons_of_mem _ tailMem)
          exact (regFrame x.lengthReg xSafe.2.2.symm same xSafe.2.1).trans earlier.2
    · intro j outside
      exact (arrFrame j (outside e List.mem_cons_self)).trans
        (tailArr j (fun x mem => outside x (List.mem_cons_of_mem _ mem)))
    · intro j hsp h94 outside
      exact (regFrame j hsp (outside e List.mem_cons_self) h94).trans
        (tailReg j hsp h94 (fun x mem => outside x (List.mem_cons_of_mem _ mem)))

end DFlat.Ram.Stack
