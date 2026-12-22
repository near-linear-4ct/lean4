import RamDiskState

/-! Physical search, branch-mask and palette-save operations for the
finite five-ring schedule. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Physical.KempeGraph
open DFlat.Cycles.Five Outside DFlat.Ram.Probe

def replayScratch : Finset Arr := queryScratch ∪ {401,714,719,720,721,722,723,724,725,726}

noncomputable def probeResult (i : Instance) (cur : Nat) (a b : QueryColor (Fin 5)) (x : Fin 5) : Values i.c :=
  let A := colorArg a i
  let B := colorArg b i
  let mask := exactOracle i.c.graph (i.values.bank cur) A B (i.c.ring x)
  ⟨i.values.bank,mask,recolor (i.values.bank cur) A B mask⟩

private theorem palette_outside (slot : Nat) (inside : slot < 7) :
    paletteAt slot ∉ queryScratch := by
  interval_cases slot <;> decide

def probeNode (cur : Nat) (x : Fin 5) (A B : Color) : Cmd :=
  .seq (.assign 712 (ringWord x))
    (.seq (writeArray 30 401 (.read (paletteAt cur) (.reg 94)))
      (.seq (query A B) (saveFlip A B 714)))

theorem ram_probe_node (cur : Nat) (room : cur < 7) (a b : QueryColor (Fin 5)) (x : Fin 5)
    (oka : Replay.validColor a) (okb : Replay.validColor b) :
    RealizesLinear probeModel valid (fun i => i.c.n) (fun i t =>
      Stored i.c t (probeResult i cur a b x) ∧ LayoutRegs i.s t ∧
      ∀ j, j ∉ replayScratch → t.arrs j = i.s.arrs j) := by
  apply ((arg_fixed a oka).op (arg_fixed b okb) (fun A B => (A,B))).compileLinear
  rintro ⟨A,B⟩
  refine ⟨probeNode cur x A B,6400,?_⟩
  rintro i ⟨h,eq⟩
  have eA : colorArg a i = A := congrArg Prod.fst eq
  have eB : colorArg b i = B := congrArg Prod.snd eq
  let c := i.c
  let s := i.s
  let seed := c.ring x
  let paint : Fin (c.n+1) → Color := i.values.bank cur
  let seedState := s.setReg 712 seed.val
  have word := ring_eval h x
  have p : Exec c.w (.assign 712 (ringWord x)) s seedState ((ringWord x).cost+1) := .assign word
  obtain ⟨u,k,copy,copyTime,colors,kept,unchanged⟩ := copy_palette (c:=c) (s:=seedState)
    (paletteAt cur) 401 (by change 720+cur ≠ 401; omega) h.mem.order paint (h.palettes cur room)
  have tm : Memory c u := h.mem.of_frame (kept _ (by decide)) (kept _ (by decide))
    (kept _ (by decide)) (kept _ (by decide)) (unchanged _ (by decide)) (unchanged _ (by decide))
  have seedAt : u.regs 712 = seed.val := unchanged _ (by decide)
  have fit := c.fit
  obtain ⟨v,j,scan,scanTime,mask,keepV,orderV,edgeV,layout⟩ :=
    ram_query A B c.simple c.sparse c.width (by omega) tm.order tm.ends
      ⟨tm.active,colors⟩ (h.proper cur room) seed seedAt
  let maskValue := exactOracle c.graph paint A B seed
  have maskV : ∀ z : Fin (c.n+1), (v.arrs 414)[z.val]? = some (maskValue z).toNat := mask
  have paintV : ∀ z : Fin (c.n+1), (v.arrs 401)[z.val]? = some (paint z).val := by
    intro z
    rw [keepV _ (by decide)]
    exact colors z
  obtain ⟨t,l,save,saveTime,_,alt,keepT,regs⟩ := ram_save_flip (n:=c.n) (w:=c.w) (s:=v) A B paint maskValue 714
    (by decide) (orderV.trans tm.order) (by omega) paintV maskV
  refine ⟨t,_,p.seq (copy.seq (scan.seq save)),?_,?_,?_,?_⟩
  · have ce : (ringWord x).cost = 2 := rfl
    change ((ringWord x).cost+1)+(k+(j+l)) ≤ 6400*(c.n+1)
    have sm : l ≤ 120*(c.n+1) := saveTime
    omega
  · have keep (j : Arr) (a : j ≠ 714) (b : j ≠ 719) (no : j ∉ queryScratch) (d : j ≠ 401) :
        t.arrs j = s.arrs j :=
      (keepT _ a b).trans ((keepV _ no).trans (kept _ d))
    have tm' : Memory c t := h.mem.of_frame
      (keep _ (by decide) (by decide) (by decide) (by decide))
      (keep _ (by decide) (by decide) (by decide) (by decide))
      (keep _ (by decide) (by decide) (by decide) (by decide))
      (keep _ (by decide) (by decide) (by decide) (by decide))
      ((regs _ (by decide)).trans (orderV.trans (unchanged _ (by decide))))
      ((regs _ (by decide)).trans (edgeV.trans (unchanged _ (by decide))))
    unfold probeResult
    rw [eA,eB]
    refine ⟨tm',?_,?_,alt,h.proper,query_proper (h.proper cur room) A B seed⟩
    · intro j hj z
      rw [keep _ (by change 720+j ≠ 714; omega) (by change 720+j ≠ 719; omega) (palette_outside j hj)
        (by change 720+j ≠ 401; omega)]
      exact h.palettes j hj z
    · intro z
      rw [keepT _ (by decide) (by decide)]
      exact maskV z
  · have before : LayoutRegs s u := by
      intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> rw [unchanged _ (by decide)] <;> rfl
    have after : LayoutRegs v t := by
      intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl|rfl <;> exact regs _ (by decide)
    exact before.trans (layout.trans after)
  · intro j out
    have neq (a : Arr) (mem : a ∈ replayScratch) : j ≠ a := fun eq => out (eq ▸ mem)
    exact (keepT _ (neq 714 (by decide)) (neq 719 (by decide))).trans
      ((keepV _ (fun hm => out (Finset.mem_union_left _ hm))).trans (kept _ (neq 401 (by decide))))

def saveResult (i : Instance) (slot : Nat) : Values i.c :=
  ⟨Replay.put i.values.bank slot i.values.alt,i.values.mask,i.values.alt⟩

theorem ram_save_node (slot : Nat) (inside : slot < 7) :
    RealizesLinear probeModel valid (fun i => i.c.n) (fun i t =>
      Stored i.c t (saveResult i slot) ∧ LayoutRegs i.s t ∧
      ∀ a, a ∉ replayScratch → t.arrs a = i.s.arrs a) := by
  refine ⟨writeArray 30 (paletteAt slot) (.read 714 (.reg 94)),60,?_⟩
  intro i h
  obtain ⟨t,k,run,tm,words,frame,regs⟩ := copy_palette (c:=i.c) 714 (paletteAt slot)
    (by change 714 ≠ 720+slot; omega) h.mem.order i.values.alt h.alt
  have kept (j : Nat) (small : j < 720) : t.arrs j = i.s.arrs j :=
    frame _ (show j ≠ 720+slot by omega)
  have mem := h.mem.of_frame (kept 36 (by decide)) (kept 37 (by decide))
    (kept 400 (by decide)) (frame 727 (show 727 ≠ 720+slot by omega)) (regs _ (by decide)) (regs _ (by decide))
  refine ⟨t,k,run,by change k ≤ 60*(i.c.n+1); omega,⟨mem,?_,?_,?_,?_,h.altProper⟩,?_,?_⟩
  · intro j hj z
    by_cases eq : j = slot
    · subst j
      simpa only [saveResult,Replay.put_self] using words z
    · have no : paletteAt j ≠ paletteAt slot := fun h => eq (Nat.add_left_cancel h)
      rw [frame _ no]
      simpa only [saveResult,Replay.put_other _ eq] using h.palettes j hj z
  · intro z; rw [kept 414 (by decide)]; exact h.mask z
  · intro z; rw [kept 714 (by decide)]; exact h.alt z
  · intro j hj
    by_cases eq : j = slot
    · subst j; simpa only [saveResult,Replay.put_self] using h.altProper
    · simpa only [saveResult,Replay.put_other _ eq] using h.proper j hj
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> exact regs _ (by decide)
  · intro j out
    refine frame _ fun r => out (r ▸ ?_)
    interval_cases slot <;> decide

end DFlat.Ram.Disk
