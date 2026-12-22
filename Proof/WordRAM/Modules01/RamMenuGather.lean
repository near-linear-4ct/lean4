import RamFiveReply
import RamFourReply
import RamTrivialReply
import RamBoardPull

/-! Finish a reply by gathering its compact palette rows into the local
vertex order for storage by the reverse sweep. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Physical Outside DFlat.Cycles DFlat.Cycles.Five
variable {N M : Nat}

structure Gathered (t : State) (key : Fin N → Fin M) (bank : Nat → Fin M → Color) : Prop where
  size : t.regs 695 ≤ 7
  length : (t.arrs 695).length = t.regs 695*N
  cells : ∀ (j : Fin (t.regs 695)) (i : Fin N),
    (t.arrs 695)[j.val*N+i.val]? = some (bank j.val (key i)).val

private theorem finish_gather {c : Context} {s u : State} {N : Nat}
    (key : Fin N → Fin (c.n+1)) (vals : Values c) (words : Stored c u vals)
    (live : u.regs 695 ≤ 7) (localSize : s.regs 650 = N)
    (data : ∀ x, (s.arrs 708)[x.val]? = some (key x).val)
    (layout : LayoutRegs s u) (untouched : ∀ a, a ∉ replayScratch → u.arrs a = s.arrs a)
    (width : 8*N+(c.n+1)+20 < 2^c.w) :
    ∃ t time, Exec c.w Board.boardPull u t time ∧ time ≤ 220*(N+1) ∧
      Gathered t key vals.bank ∧ t.regs 695 = u.regs 695 ∧
      (∀ r ≠ 94, t.regs r = u.regs r) ∧
      ∀ a, a ≠ 695 → a ∉ replayScratch → t.arrs a = s.arrs a := by
  obtain ⟨t,time,run,cost,length,colors,frame,regs⟩ := Board.ram_board_pull key
    (fun j => vals.bank j.val) ((layout 650 (by decide)).trans localSize) rfl live
    (fun x => by rw [untouched 708 (by decide)]; exact data x)
    (fun j x => words.palettes j.val (j.isLt.trans_le live) x) width
  have count := regs 695 (by decide)
  refine ⟨t,time,run,cost,⟨count.symm ▸ live,by rwa [count],?_⟩,count,regs,?_⟩
  · intro j x
    exact colors (Fin.cast count j) x
  · intro a no out
    exact (frame a no).trans (untouched a out)

theorem ram_five_gather_full :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1)),
      Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name →
      (ringMap c.ring indices).Disk c.graph → Three (paint ∘ (ringMap c.ring indices).atPos) →
      s.regs 650 = N → (∀ x, (s.arrs 708)[x.val]? = some (key x).val) → 8*N+(c.n+1)+20 < 2^c.w →
      ∃ t time, ∃ vals : Values c, Exec c.w cmd s t time ∧ time ≤ C*(N+c.n+1) ∧ Gathered t key vals.bank ∧
        Saved c.graph paint ((List.range (t.regs 695)).reverse.map vals.bank) ∧
        (∃ offset mode, Covers (ringMap c.ring (rotateTo offset))
            ((List.range (t.regs 695)).reverse.map vals.bank) mode ∧
          t.regs 696 = requestKind mode ∧ t.regs 697 = name (rotateTo offset).a ∧
          t.regs 698 = (requestDrop offset mode).elim 0 (fun x => name x+1)) ∧
        (∀ a, a ≠ 695 → a ∉ replayScratch → t.arrs a = s.arrs a) ∧ t.regs 650 = N := by
  obtain ⟨reply,K,run⟩ := ram_five_reply
  refine ⟨.seq reply Board.boardPull,K+440,?_⟩
  intro c s paint name N key memory proper bank names disk three order data fit
  obtain ⟨u,i,vals,reply,fee,words,short,saved,chosen,layout,frame⟩ :=
    run c s paint name memory proper bank names disk three
  obtain ⟨t,j,go,tm,gather,count,regs,keep⟩ :=
    finish_gather key vals words short order data layout frame fit
  refine ⟨t,i+j,vals,reply.seq go,?_,gather,?_,?_,keep,?_⟩
  · have le := Nat.mul_le_mul_left K (by omega : c.n+1 ≤ N+c.n+1)
    rw [Nat.add_mul]
    exact Nat.add_le_add (fee.trans le) (by omega)
  · rwa [count]
  · obtain ⟨offset,mode,cover,k,s,d⟩ := chosen
    exact ⟨offset,mode,by rwa [count],(regs _ (by decide)).trans k,
      (regs _ (by decide)).trans s,(regs _ (by decide)).trans d⟩
  · exact (regs 650 (by decide)).trans ((layout 650 (by decide)).trans order)

theorem ram_four_gather_full :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1)),
      Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name → Edges c.graph (squareArcs c) → DiskOrder c.graph (squareArcs c) →
      s.regs 650 = N → (∀ x, (s.arrs 708)[x.val]? = some (key x).val) → 8*N+(c.n+1)+20 < 2^c.w →
      ∃ t time, ∃ vals : Values c, Exec c.w cmd s t time ∧ time ≤ C*(N+c.n+1) ∧ Gathered t key vals.bank ∧
        t.regs 695 = 2 ∧ vals.bank 0 = paint ∧
        (∃ j m, Four.covers (c.ring 0) (c.ring 1) (c.ring 2) (c.ring 3) (vals.bank 0) (vals.bank 1) j m ∧
          t.regs 696 = 1 ∧ t.regs 697 = name (squareStart j) ∧
          t.regs 698 = (squareDrop j m).elim 0 (fun x => name x+1)) ∧
        Coloring c.graph (vals.bank 1) ∧
        (∀ a, a ≠ 695 → a ∉ replayScratch → t.arrs a = s.arrs a) ∧ t.regs 650 = N := by
  obtain ⟨reply,K,run⟩ := ram_four_reply
  refine ⟨.seq reply Board.boardPull,K+440,?_⟩
  intro c s paint name N key memory proper bank names edges disk order data fit
  obtain ⟨u,i,vals,reply,fee,words,num,initial,chosen,layout,frame⟩ :=
    run c s paint name memory proper bank names edges disk
  obtain ⟨t,j,go,tm,gather,count,regs,keep⟩ :=
    finish_gather key _ words (show u.regs 695 ≤ 7 by omega) order data layout frame fit
  refine ⟨t,i+j,vals,reply.seq go,?_,gather,count.trans num,initial,?_,words.proper 1 (by decide),keep,?_⟩
  · have le := Nat.mul_le_mul_left K (by omega : c.n+1 ≤ N+c.n+1)
    rw [Nat.add_mul]
    exact Nat.add_le_add (fee.trans le) (by omega)
  · obtain ⟨j,m,cover,k,s,d⟩ := chosen
    exact ⟨j,m,cover,(regs _ (by decide)).trans k,(regs _ (by decide)).trans s,
      (regs _ (by decide)).trans d⟩
  · exact (regs 650 (by decide)).trans ((layout 650 (by decide)).trans order)

theorem ram_five_gather :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1)),
      Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name →
      (ringMap c.ring indices).Disk c.graph → Three (paint ∘ (ringMap c.ring indices).atPos) →
      s.regs 650 = N → (∀ x, (s.arrs 708)[x.val]? = some (key x).val) → 8*N+(c.n+1)+20 < 2^c.w →
      ∃ t time, ∃ vals : Values c, Exec c.w cmd s t time ∧ time ≤ C*(N+c.n+1) ∧ Gathered t key vals.bank ∧
        Saved c.graph paint ((List.range (t.regs 695)).reverse.map vals.bank) ∧
        (∃ offset mode, Covers (ringMap c.ring (rotateTo offset))
            ((List.range (t.regs 695)).reverse.map vals.bank) mode ∧
          t.regs 696 = requestKind mode ∧ t.regs 697 = name (rotateTo offset).a ∧
          t.regs 698 = (requestDrop offset mode).elim 0 (fun x => name x+1)) ∧
        ∀ a, a ≠ 695 → a ∉ replayScratch → t.arrs a = s.arrs a := by
  obtain ⟨cmd,C,run⟩ := ram_five_gather_full
  refine ⟨cmd,C,?_⟩
  intro c s paint name N key memory proper bank names disk three order data fit
  obtain ⟨t,time,vals,run',fee,gather,saved,picked,frame,_⟩ :=
    run c s paint name key memory proper bank names disk three order data fit
  exact ⟨t,time,vals,run',fee,gather,saved,picked,frame⟩

theorem ram_four_gather :
    ∃ cmd : Cmd, ∃ C : Nat, ∀ (c : Context) (s : State) (paint : Fin (c.n+1) → Color)
      (name : Fin 5 → Nat) {N : Nat} (key : Fin N → Fin (c.n+1)),
      Memory c s → Coloring c.graph paint →
      (∀ x : Fin (c.n+1), (s.arrs 1)[x.val]? = some (paint x).val) →
      Names ⟨c,s,initialValues paint⟩ name → Edges c.graph (squareArcs c) → DiskOrder c.graph (squareArcs c) →
      s.regs 650 = N → (∀ x, (s.arrs 708)[x.val]? = some (key x).val) → 8*N+(c.n+1)+20 < 2^c.w →
      ∃ t time, ∃ vals : Values c, Exec c.w cmd s t time ∧ time ≤ C*(N+c.n+1) ∧ Gathered t key vals.bank ∧
        t.regs 695 = 2 ∧ vals.bank 0 = paint ∧
        (∃ j m, Four.covers (c.ring 0) (c.ring 1) (c.ring 2) (c.ring 3) (vals.bank 0) (vals.bank 1) j m ∧
          t.regs 696 = 1 ∧ t.regs 697 = name (squareStart j) ∧
          t.regs 698 = (squareDrop j m).elim 0 (fun x => name x+1)) ∧
        Coloring c.graph (vals.bank 1) ∧ ∀ a, a ≠ 695 → a ∉ replayScratch → t.arrs a = s.arrs a := by
  obtain ⟨cmd,C,run⟩ := ram_four_gather_full
  refine ⟨cmd,C,?_⟩
  intro c s paint name N key memory proper bank names edges disk order data fit
  obtain ⟨t,time,vals,run',fee,gather,count,initial,picked,proper',frame,_⟩ :=
    run c s paint name key memory proper bank names edges disk order data fit
  exact ⟨t,time,vals,run',fee,gather,count,initial,picked,proper',frame⟩

def trivialGather (triangle : Bool) : Cmd := .seq (trivial triangle) Board.boardPull

theorem ram_trivial_gather {w : Nat} {s : State} (triangle : Bool) (name : Nat)
    (start : triangle = true → (s.arrs 728)[0]? = some name) (nameFit : name < 2^w)
    (order : s.regs 30 = M) (size : s.regs 650 = N)
    (colors : Fin M → Color) (paint : ∀ x, (s.arrs 1)[x.val]? = some (colors x).val)
    (key : Fin N → Fin M) (map : ∀ x, (s.arrs 708)[x.val]? = some (key x).val)
    (fit : 8*N+M+20 < 2^w) :
    ∃ t time, Exec w (trivialGather triangle) s t time ∧ time ≤ 300*(N+M+1) ∧
      t.regs 695 = 1 ∧ t.regs 696 = 0 ∧ t.regs 697 = (if triangle then name else 0) ∧ t.regs 698 = 0 ∧
      (t.arrs 695).length = N ∧
      (∀ x : Fin N, (t.arrs 695)[x.val]? = some (colors (key x)).val) ∧
      ∀ a, a ≠ 720 → a ≠ 695 → t.arrs a = s.arrs a := by
  obtain ⟨u,i,run,fee,length,kind,base,drop,words,keep,regs⟩ :=
    ram_trivial triangle name start order (by omega) nameFit colors paint
  obtain ⟨t,j,go,tm,len,cells,frame,keepR⟩ :=
    Board.ram_board_pull key (fun _ : Fin 1 => colors)
      ((regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans size) length (by decide)
      (fun x => by rw [keep 708 (by decide)]; exact map x)
      (by
        intro j x
        have eq : j.val = 0 := by have := j.isLt; omega
        rw [eq]
        exact words x) fit
  exact ⟨t,i+j,run.seq go,by omega,(keepR _ (by decide)).trans length,
    (keepR _ (by decide)).trans kind,(keepR _ (by decide)).trans base,(keepR _ (by decide)).trans drop,
    by simpa only [Nat.one_mul] using len,fun x => by
      simpa only [show (0 : Fin 1).val = 0 from rfl,Nat.zero_mul,Nat.zero_add] using cells 0 x,
    fun a h h' => (frame a h').trans (keep a h)⟩

end DFlat.Ram.Disk
