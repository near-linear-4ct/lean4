import RamProgress
import RamAccepted
import RamFilterRows

/-! A linear-time pass over all rings that retain an improvement
request. The filter preserves complete records, including interiors. -/
namespace DFlat.Ram.Batch
open GraphMinor.Compute Physical Physical.KempeGraph Simultaneous Outside Plane
variable {α : Type} {N K M w : ℕ} {q : Fin M → Request}

theorem display_stable : FilterStable (Display w N q) := by
  intro s t h field bits part
  refine ⟨h.valid,h.fit,?_,?_,part.trans h.partition⟩
  · intro i;unfold Vote.Fields;rw [field];exact h.fields _
  · rw [bits];exact h.bits

theorem filter :
    ∃ cmd : Cmd, ∃ C : ℕ, ∀ {α : Type} {N K w} (F : Format α N K)
      (xs : List α) (s : State) (q : Fin xs.length → Request),
      Stored F xs s → Display w N q s →
      (∀ x ∈ xs, ∀ j, F.row x j < 2^w) → 40*xs.length+100 < 2^w →
      ∃ t k, Exec w cmd s t k ∧ k ≤ C*(xs.length+1) ∧
        Stored F ((Vote.accepted q N).map xs.get) t ∧
        (∀ j : ℕ, j ≠ 403 → j ≠ 464 → t.arrs j = s.arrs j) ∧
        (∀ j : ℕ, j ≠ 455 → (j < 481 ∨ 489 < j) → t.regs j = s.regs j) := by
  obtain ⟨test,C,ok⟩ := Vote.ram_accepted
  refine ⟨filterProgram test,C+700,?_⟩
  intro α N K w F xs s requests rows state fit high
  let keep := fun i => decide (i ∈ Vote.accepted requests N)
  obtain ⟨u,k,run,time,_,n,words,len,ar,re⟩ :=
    ram_filter_rows (cmd:=test) (C:=C) keep (fun i => F.row (xs.get i))
      rows.count rows.cap rows.data (fun i => fit _ (xs.get_mem i)) high state display_stable
      (fun i u h cur => ok requests u i h.fit h.valid cur (h.fields i) h.partition h.bits)
  have eq : keptRows keep = Vote.accepted requests N := same_indices requests N
  refine ⟨u,k,run,time,?_,ar,re⟩
  rw [←eq]
  exact subrows _ len n words

def Preserved (a : ℕ) (s t : State) :=
  ∀ j : ℕ, j ≠ a → (220 ≤ j ∧ j ≤ 300) ∨ (303 ≤ j ∧ j ≤ 409 ∧ j ≠ 401 ∧ j ≠ 403) ∨
    500 ≤ j → t.arrs j = s.arrs j

theorem improve (k : Fin K → ℕ) (short : ∀ i, k i ≤ 18) (tests : Fin K → List Color → Bool) :
    ∃ (cmd : Cmd) (a L C : ℕ), 500 < a ∧
    ∀ {α : Type} {n e f w : ℕ} {G : Rotation n e f} (_tri : G.Triangulated)
      (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Color)
      (F : Format α (n+1) K) (xs : List α) (s : State),
      (∀ x ∈ xs, Conforms F k w x) →
      (∀ x ∈ xs, ∃ d, Kempe (activeAdj G active) paint d ∧ tests (F.kind x) ((F.ring x).map d) = true) →
      Coloring (activeAdj G active) paint → s.regs 30 = n+1 →
      Endpoints s G → PaintAt s active paint → Stored F xs s →
      wordSize 4 (n+1) ≤ w → Vote.Fits w (n+1) xs.length →
      (n+1)+40*xs.length+K+100 < 2^w → L < 2^w →
      ∃ t l, Exec w cmd s t l ∧ l ≤ C*(n+1+xs.length+1) ∧
        t.regs 30 = n+1 ∧ Endpoints t G ∧ Preserved a s t ∧ t.regs 499 = s.regs 499 ∧
        ∃ d, Kempe (activeAdj G active) paint d ∧ Coloring (activeAdj G active) d ∧
          PaintAt t active d ∧
          ∃ ys : List α, Stored F ys t ∧ ys.Sublist xs ∧ xs.length ≤ factor*ys.length ∧
            ∀ x ∈ ys, tests (F.kind x) ((F.ring x).map d) = true := by
  obtain ⟨body,a,L,C,large,run⟩ := simultaneous_ram k short tests
  obtain ⟨select,B,choose⟩ := filter
  refine ⟨.seq body select,a,L,C+B,large,?_⟩
  intro α n e f w G tri active paint F xs s valid change proper order ends store data wide enough high lim
  obtain ⟨u,j,ex,tm,nu,count,en,kept,bk,q,display,size,d,legal,ok,atD,improved⟩ :=
    run tri active paint (F.kind ∘ xs.get) (F.ring ∘ xs.get) s (fun i => (valid _ (xs.get_mem i)).size)
      (fun i => change _ (xs.get_mem i)) proper order data.count ends store (data.rows short valid)
      wide enough high lim
  have input := data.keep count (kept 403 (by omega) (by decide))
  obtain ⟨v,l,go,time,stored,ar,reg⟩ :=
    choose F xs u q input display (fun x m => (valid x m).fits) (by omega)
  refine ⟨v,_,ex.seq go,?_,(reg _ (by decide) (by decide)).trans nu,
    ⟨(reg _ (by decide) (by decide)).trans en.1,?_⟩,?_,
    (reg 499 (by decide) (by decide)).trans bk,d,legal,ok,⟨?_,?_⟩,_,stored,projected (selected_sublist _ _),?_,?_⟩
  · rw [Nat.add_mul];exact Nat.add_le_add tm (time.trans (Nat.mul_le_mul_left B (by omega)))
  · intro i
    rw [ar _ (by split <;> decide) (by split <;> decide)]
    exact en.2 i
  · intro i ne lo
    exact (ar i (by omega : i ≠ 403) (by omega : i ≠ 464)).trans (kept i ne (by omega))
  · intro x;rw [ar 400 (by decide) (by decide)];exact atD.mask _
  · intro x;rw [ar 401 (by decide) (by decide)];exact atD.colors _
  · rw [List.length_map];exact size
  · intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    exact improved _ m

#print axioms improve
end DFlat.Ram.Batch
