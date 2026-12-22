import RamDiskState

/-! Prepare the local palette slots from the recursive output coloring. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Outside
open DFlat.Cycles.Five

def initialCopies : List Arr := [714,720,721,722,723,724,725,726]

def seedPalettes : List Arr → Cmd
  | [] => .skip
  | a::as => .seq (writeArray 30 a (.read 1 (.reg 94))) (seedPalettes as)

private theorem seed_copies {c : Context} {s : State}
    (colors : Fin (c.n+1) → Color) (paint : ∀ x, (s.arrs 1)[x.val]? = some (colors x).val)
    (order : s.regs 30 = c.n+1) (l : List Arr) (different : 1 ∉ l) :
    ∃ t time, Exec c.w (seedPalettes l) s t time ∧ time ≤ 30*(c.n+2)*l.length+1 ∧
      (∀ a ∈ l, ∀ x, (t.arrs a)[x.val]? = some (colors x).val) ∧
      (∀ a ∉ l, t.arrs a = s.arrs a) ∧ ∀ r ≠ 94, t.regs r = s.regs r := by
  induction l generalizing s with
  | nil =>
    exact ⟨s,1,.skip _,by simp,fun _ h => (List.not_mem_nil h).elim,
      fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih =>
    have ne : 1 ≠ a := fun eq => different (List.mem_cons.mpr (.inl eq))
    obtain ⟨u,i,copy,fee,words,kept,regs⟩ := copy_palette (c:=c) 1 a ne order colors paint
    have input x : (u.arrs 1)[x.val]? = some (colors x).val := by rw [kept 1 ne]; exact paint x
    obtain ⟨t,j,next,cost,filled,frame,r⟩ :=
      ih input ((regs _ (by decide)).trans order) (fun h => different (.tail _ h))
    refine ⟨t,i+j,copy.seq next,?_,?_,?_,fun z h => (r z h).trans (regs z h)⟩
    · calc i+j ≤ 30*(c.n+2)+(30*(c.n+2)*l.length+1) := Nat.add_le_add fee cost
           _ = _ := by simp only [List.length_cons,Nat.mul_succ]; ac_rfl
    · intro b hb x
      by_cases inside : b ∈ l
      · exact filled b inside x
      · obtain rfl := (List.mem_cons.mp hb).resolve_right inside
        rw [frame b inside]
        exact words x
    · intro b hout
      exact (frame b (fun h => hout (.tail _ h))).trans (kept b (fun eq => hout (List.mem_cons.mpr (.inl eq))))

def prepare : Cmd := .seq (seedPalettes initialCopies) (writeArray 30 414 (.const 0))

def initialValues {c : Context} (colors : Fin (c.n+1) → Color) : Values c :=
  ⟨fun _ => colors,fun _ => false,colors⟩

theorem ram_prepare {c : Context} {s : State} (m : Memory c s)
    (colors : Fin (c.n+1) → Color) (good : Coloring c.graph colors)
    (paint : ∀ x, (s.arrs 1)[x.val]? = some (colors x).val) :
    ∃ t time, Exec c.w prepare s t time ∧ time ≤ 550*(c.n+1) ∧
      Stored c t (initialValues colors) ∧
      LayoutRegs s t ∧
      ∀ a, a ∉ initialCopies → a ≠ 414 → t.arrs a = s.arrs a := by
  obtain ⟨u,i,init,cost,banks,keep,regs⟩ := seed_copies colors paint m.order initialCopies (by decide)
  have order := (regs 30 (by decide)).trans m.order
  have fit := c.fit
  obtain ⟨t,j,go,tm,_,mask,frame,r⟩ := ram_write_array (w:=c.w) (dst:=414)
    (count:=30) (value:=.const 0) (fun _ : Fin (c.n+1) => 0) (by decide) order
    (by omega) (by omega) (by decide) (fun _ _ _ _ _ => eval_const (by omega))
  have saved (a : Arr) (other : a ∉ initialCopies) (ne : a ≠ 414) : t.arrs a = s.arrs a :=
    (frame a ne).trans (keep a other)
  have mem := m.of_frame
    (saved 36 (by decide) (by decide)) (saved 37 (by decide) (by decide))
    (saved 400 (by decide) (by decide)) (saved 727 (by decide) (by decide))
    ((r _ (by decide)).trans (regs _ (by decide))) ((r _ (by decide)).trans (regs _ (by decide)))
  refine ⟨t,i+j,init.seq go,?_,⟨mem,?_,mask,?_,fun _ _ => good,good⟩,?_,saved⟩
  · change i ≤ 30*(c.n+2)*8+1 at cost
    omega
  · intro a ha x
    rw [frame (paletteAt a) (show 720+a ≠ 414 by omega)]
    exact banks (paletteAt a) (by interval_cases a <;> decide) x
  · intro x
    rw [frame 714 (by decide)]
    exact banks 714 (by decide) x
  · intro j h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact (r _ (by decide)).trans (regs _ (by decide))

end DFlat.Ram.Disk
