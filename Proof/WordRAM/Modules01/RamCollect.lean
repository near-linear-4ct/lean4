import RamSweep
import RamLocalCommand

/-! Combine the per-seed command with an outer loop and a
preallocated output array. The scan is over vertex identifiers. -/
namespace DFlat.Ram.Local
open DFlat.Ram.Probe Physical GraphMinor.Compute Plane

variable {n m f : ℕ} {G : Rotation n m f} {r : G.Rows} {s : State} {w : ℕ}
    {F : Stream} {L C a b : ℕ} {cmd : Cmd}

theorem Frame.stable (big : 224 < b) : SweepStable (Frame w G r) b where
  cursor _ _ p := p.keep rfl (fun _ _ => rfl)
  used _ _ p := p.keep rfl (fun _ _ => rfl)
  alloc _ _ p := p.keep rfl (fun _ le => State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt le big)))

theorem frame_body (tri : G.Triangulated) (part : perSeed F L C a cmd)
    (scratch : 224 < a) (out : 224 < b) (ne : a ≠ b)
    (limit : L*(n+1)+L+(n+1)+10 < 2^w) (big : 13 < 2^w) :
    SweepBody w L (C+40*(L+1)) b (.seq cmd (appendProgram a b))
      (Frame w G r) (F r) := by
  intro x s frame order atX offset len
  obtain ⟨u,k,ex,tm,mem,short,valid,regs,arrays⟩ := part tri frame big (by omega) x atX
  have keep := arrays b ne.symm
  have room : u.regs 136 + (u.arrs a).length ≤ (u.arrs b).length := by
    rw [regs,mem,keep,len]
    have grow := Nat.mul_le_mul_left L x.isLt
    rw [Nat.mul_succ L x.val] at grow
    omega
  obtain ⟨t,j,go,bound,endAt,size,segment,ar,re⟩ := ram_append ne room
    (w:=w) (by rw [keep,len];omega) (by rw [mem];exact valid)
  rw [mem] at bound
  rw [regs,mem] at endAt
  rw [keep] at size
  rw [regs,keep,mem] at segment
  have same (i : ℕ) (h : i ≤ 135) : t.regs i = s.regs i := by
    rw [re _ (by omega) (by omega),regs]
  exact ⟨_,_,ex.seq go,by omega,frame.keep (same _ (by decide))
    (fun i hi => (ar i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hi out))).trans (arrays i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hi scratch)))),
    (same 30 (by decide)).trans order,(same 135 le_rfl).trans atX,endAt,size.trans len,segment⟩

/-- The generator, output address and constants are independent of
the vertex count, the order of the physical rows, and all input words. -/
def LinearStream (F : Stream) :=
  ∃ (prog : Cmd) (dest : Arr) (C c : ℕ), 224 < dest ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {r : G.Rows} {w : ℕ} {s : State},
    G.Triangulated → wordSize c (n+1) ≤ w → s.regs 30 = n+1 → Frame w G r s →
    ∃ t k, Exec w prog s t k ∧ k ≤ C*(n+1+1) ∧ Frame w G r t ∧ t.regs 30 = n+1 ∧
      t.regs 136 = ((List.finRange (n+1)).flatMap (F r)).length ∧
      (t.arrs dest).take (t.regs 136) = (List.finRange (n+1)).flatMap (F r)

theorem room (N L w : ℕ) (hw : wordSize (L+15) N ≤ w) :
    L*N+L+N+10 < 2^w ∧ 13 < 2^w := by
  have top := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by omega : 1 ≤ L+15) N)
    (Nat.pow_le_pow_right (by decide) hw)
  have coeff : L+14+1 ≤ 2^(L+14) := Nat.lt_two_pow_self
  have k : L+15 ≤ (N+2)^(L+14) := coeff.trans (Nat.pow_le_pow_left (by omega) _)
  have low := Nat.mul_le_mul_right (N+2) k
  rw [Nat.pow_succ] at top
  rw [Nat.add_mul,Nat.mul_add L] at low
  omega

theorem collect (h : Observable F) : LinearStream F := by
  obtain ⟨A,L,C,produce⟩ := local_command h
  let a : ℕ := A+225
  let b : ℕ := a+1
  obtain ⟨cmd,localRun⟩ := produce a (Nat.le_add_right _ _)
  have scratch : 224 < a := Nat.lt_of_lt_of_le (by decide : 224 < 225) (Nat.le_add_left _ _)
  have dest : 224 < b := Nat.lt_succ_of_lt scratch
  refine ⟨sweep L b (.seq cmd (appendProgram a b)),b,L+(C+40*(L+1))+30,L+15,dest,by omega,?_⟩
  intro n m f G r w s tri hw order frame
  obtain ⟨fit,big⟩ := room _ _ _ hw
  have stable : SweepStable (Frame w G r) b := Frame.stable dest
  have short (x : Fin (n+1)) : (F r x).length ≤ L := by
    obtain ⟨_,_,_,_,_,len,_⟩ := localRun tri (stable.cursor _ x.val frame) big (by omega) x rfl
    exact len
  exact ram_sweep fit frame order stable short
    (frame_body tri localRun scratch dest (Nat.ne_of_lt (Nat.lt_succ_self _)) fit big)

#print axioms collect
end DFlat.Ram.Local
