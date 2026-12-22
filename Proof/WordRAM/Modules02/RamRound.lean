import RamAsk
import RamRecordLoop

/-! Physical request generation from a list of boundary records, then
a simultaneous deterministic Kempe change. No tag, selected partition or
improving exchange is supplied as machine input. -/
namespace DFlat.Ram.Batch
open Plane Physical Physical.KempeGraph GraphMinor.Compute Simultaneous Outside
variable {M N K w : ℕ} {H : Fin N → Fin N → Prop} {c : Fin N → Color}
  {T : Tags H c} {ids : Fin M → Fin K} {border : Fin M → List (Fin N)}

theorem input_stable : RecordStable (Input T ids border) := by
  intro s t info arr regs
  exact info.keep (fun i lo => arr i (Nat.ne_of_lt lo))
    (regs _ (by decide) (by decide) (by decide)) (regs _ (by decide) (by decide) (by decide))

theorem make_requests (k : Fin K → ℕ) (short : ∀ i, k i ≤ 18)
    (tests : Fin K → List Color → Bool) :
    ∃ (cmd : Cmd) (a L C : ℕ), 500 < a ∧
    ∀ {M N w : ℕ} {H : Fin N → Fin N → Prop} {c : Fin N → Color}
        (T : Tags H c) (ids : Fin M → Fin K) (border : Fin M → List (Fin N)) (s : State),
      (∀ i, (border i).length = k (ids i)) → Can H c ids border tests →
      Input T ids border s → N+40*M+K+100 < 2^w → L < 2^w →
      ∃ t l, Exec w cmd s t l ∧ l ≤ C*(M+1) ∧ Input T ids border t ∧
        (∀ j : ℕ, j ≠ 450 → j ≠ a → j < 460 ∨ 463 < j → t.arrs j = s.arrs j) ∧
        t.regs 37 = s.regs 37 ∧ t.regs 499 = s.regs 499 ∧
        ∃ q : Fin M → Request, Requests T ids border tests q ∧ Vote.Valid N q ∧
          ∀ i, Vote.Fields t (38*i.val) (q i) := by
  obtain ⟨a,L,C,one,above,run⟩ := one_request k short tests
  refine ⟨recordProgram a one,a,L,C+2000,above,?_⟩
  intro M N w H c T ids border s size can h fit limit
  obtain ⟨q,valid,cap⟩ := prepare T can (fun i => by rw [size];exact short _) h.bound
  have ready (i) := run T ids border q size can valid fit limit i
  obtain ⟨v,l,ex,tm,hv,_,data,frame,regs⟩ :=
    ram_record_loop (C:=C) (cmd:=one) q above (w:=w) (by omega) h.count h input_stable cap.short
      (fun i => record_words (cap.short _) (by omega)
        (fun j m => Nat.lt_trans (cap.labels i j m) (by omega))) (by
      intro i u atU cur
      obtain ⟨_,_,go,cost,post,words,arr,reg⟩ := ready i u atU cur
      exact ⟨_,_,go,cost,post,words,arr,reg⟩)
  exact ⟨_,_,ex,tm,hv,frame,regs _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide),regs 499 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),q,valid,cap,data⟩

theorem count_kept {s t : State} {k : ℕ} (ex : Exec w classifyProgram s t k) :
    t.regs 455 = s.regs 455 := by
  apply ex.regs_eq_of_not_mem_writtenRegs
  decide +kernel

theorem backup_kept {s t : State} {k : ℕ} (ex : Exec w classifyProgram s t k) :
    t.regs 499 = s.regs 499 := by
  apply ex.regs_eq_of_not_mem_writtenRegs
  decide +kernel

def Kept (a : ℕ) (s t : State) :=
  ∀ j : ℕ, j ≠ a → (220 ≤ j ∧ j ≤ 300) ∨
    (303 ≤ j ∧ j ≤ 409 ∧ j ≠ 401) ∨ 500 ≤ j → t.arrs j = s.arrs j

structure Display (w N : ℕ) (q : Fin M → Request) (t : State) : Prop where
  valid : Vote.Valid N q
  fit : Vote.Fits w N M
  fields : ∀ i, Vote.Fields t (38*i.val) (q i)
  bits : ∀ x < N, (t.arrs 451)[x]? = some (Vote.picked q N x).toNat
  partition : t.regs 469 = (Vote.elected q).val

theorem simultaneous_ram (k : Fin K → ℕ) (short : ∀ i, k i ≤ 18)
    (tests : Fin K → List Color → Bool) :
    ∃ (cmd : Cmd) (a L C : ℕ), 500 < a ∧
    ∀ {n e f M w : ℕ} {G : Rotation n e f} (_tri : G.Triangulated)
      (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Color)
      (ids : Fin M → Fin K) (border : Fin M → List (Fin (n+1))) (s : State),
      (∀ i, (border i).length = k (ids i)) → Can (activeAdj G active) paint ids border tests →
      Coloring (activeAdj G active) paint → s.regs 30 = n+1 → s.regs 455 = M →
      Endpoints s G → PaintAt s active paint → Rows s ids border →
      wordSize 4 (n+1) ≤ w → Vote.Fits w (n+1) M → (n+1)+40*M+K+100 < 2^w → L < 2^w →
      ∃ t l, Exec w cmd s t l ∧ l ≤ C*(n+1+M+1) ∧
        t.regs 30 = n+1 ∧ t.regs 455 = M ∧ Endpoints t G ∧ Kept a s t ∧ t.regs 499 = s.regs 499 ∧
        ∃ q : Fin M → Request, Display w (n+1) q t ∧ M ≤ factor*(Vote.accepted q (n+1)).length ∧
        ∃ d, Kempe (activeAdj G active) paint d ∧ Coloring (activeAdj G active) d ∧
          PaintAt t active d ∧ ∀ i ∈ Vote.accepted q (n+1), tests (ids i) ((border i).map d) = true := by
  obtain ⟨ask,a,L,C,high,build⟩ := make_requests k short tests
  obtain ⟨update,B,change⟩ := Vote.run_round
  refine ⟨.seq classifyProgram (.seq ask update),a,L,13800+C+B,high,?_⟩
  intro n e f M w G tri active paint ids border s lengths can proper N count en store rows width fit big lim
  obtain ⟨u,j,prep,time,order,ends,atU,arr,T,label⟩ :=
    classify tri active paint N en store width
  have data : Rows u ids border :=
    ⟨fun i => by rw [arr 403 (by decide) (by decide)];exact rows.idAt i,
      fun i => by rw [arr 403 (by decide) (by decide)];exact rows.lenAt i,
      fun i x => by rw [arr 403 (by decide) (by decide)];exact rows.vertex i x⟩
  have inp : Input T ids border u :=
    ⟨data,(count_kept prep).trans count,order,atU.colors,
      fun t i => (label t i).1,fun t i => (label t i).2⟩
  obtain ⟨v,l,ex,tm,atV,mem,reg,backup,q,requests,valid,fields⟩ :=
    build T ids border u lengths can inp big lim
  obtain ⟨z,h,go,fee,more,regs,bits,chosen,bound,d,move,good,colors,improve⟩ :=
    change q v T border (fun i => tests (ids i)) fit atV.order atV.count valid fields atV.color
      (fun t i => ⟨atV.label t i,atV.bound t i⟩) proper (fun i => (requests i).2)
  have saved (i : ℕ) (lo : i < 410) (except : i ≠ 401) : z.arrs i = u.arrs i :=
    (more i except (by omega)).trans (mem i (by omega) (by omega) (by omega))
  refine ⟨_,_,prep.seq (ex.seq go),?_,(regs _ (by decide)).trans atV.order,
    (regs _ (by decide)).trans atV.count,⟨(regs _ (by decide)).trans (reg.trans ends.1),?_⟩,?_,
    (regs _ (by decide : 499 < 450 ∨ 499 = 455 ∨ 477 < 499)).trans (backup.trans (backup_kept prep)),
    q,⟨valid,fit,?_,bits,chosen⟩,bound,d,move,good,⟨?_,colors⟩,improve⟩
  · rw [Nat.add_mul,Nat.add_mul]
    have := Nat.mul_le_mul_left C (show M+1 ≤ n+1+M+1 by omega)
    omega
  · intro x;rw [saved _ (by split <;> decide) (by split <;> decide)];exact ends.2 x
  · intro i ne valid
    have zu : z.arrs i = u.arrs i :=
      (more i (by omega) (by omega)).trans (mem i (by omega) ne (by omega))
    rw [zu]
    exact arr i (by omega) (by omega)
  · intro i;unfold Vote.Fields;rw [more 450 (by decide) (by decide)];exact fields i
  · intro x;rw [saved 400 (by decide) (by decide)];exact atU.mask x

#print axioms simultaneous_ram
end DFlat.Ram.Batch
