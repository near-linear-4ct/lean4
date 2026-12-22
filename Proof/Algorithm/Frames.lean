import FrontRam
import RamStackParent

namespace DFlat.Ram.Recovery
open Local Physical GraphMinor.Compute Plane Structure
noncomputable section
variable {n e f w cap : ℕ} {G : Rotation n e f} {s u : State}
    {xs : List (PlacementData n)} {buf : Arr} {sp : Reg} {old : List ℕ} {cmd : Cmd}

def Disjoint (cmd : Cmd) (buf : Arr) (sp : Reg) :=
  buf ∉ cmd.writtenArrs ∧ sp ∉ cmd.writtenRegs

theorem holds_keep {k : ℕ} (saved : Stack.Holds buf sp cap old s) (ex : Exec w cmd s u k)
    (safe : Disjoint cmd buf sp) : Stack.Holds buf sp cap old u := by
  unfold Stack.Holds
  rw [ex.arrs_eq_of_not_mem_writtenArrs safe.1,ex.regs_eq_of_not_mem_writtenRegs safe.2]
  exact saved

def context (G : Rotation n e f) (xs : List (PlacementData n)) :=
  Stack.serializeParent G (Unpack.format book) xs (available xs)

theorem cost_context (t : G.Triangulated) (good : Good t xs) :
    (context G xs).length ≤ 50*(n+1) :=
  Stack.serializeParent_bound t (selection_size good.ok good.apart)

theorem space_context (t : G.Triangulated) (good : Good t xs)
    (space : old.length + 50*factor*(n+1) ≤ cap) :
    old.length + 50*(n+1) ≤ cap ∧
    (old ++ context G xs).length + 50*factor*(Restore.remaining xs).length ≤ cap := by
  have short := Restore.smaller good.ok good.apart
  have cost := cost_context t good
  have total := Nat.mul_le_mul_left factor short
  rw [Nat.mul_add] at total
  have low := good.many
  have left : factor * (Restore.remaining xs).length + (n+1) ≤ factor * (n+1) :=
    (Nat.add_le_add_left low _).trans total
  have bound := Nat.mul_le_mul_left 50 left
  rw [Nat.mul_add,← Nat.mul_assoc 50 factor,← Nat.mul_assoc 50 factor] at bound
  clear short total low left
  rw [List.length_append]
  omega

def descendProgram (buf : Arr) (sp : Reg) := Cmd.seq (Stack.pushParent buf sp) descendMasked

theorem push_frame (t : G.Triangulated) (good : Good t xs)
    (parent : SavedParent G xs s) (table : Arrays s G)
    (fresh : 800 < buf) (reg : 800 < sp) (safe : Disjoint descendMasked buf sp)
    (width : wordSize 22 (n+1) ≤ w) (fit : cap+100 < 2^w)
    (held : Stack.Holds buf sp cap old s)
    (space : old.length+50*factor*(n+1) ≤ cap) :
    ∃ u k, Exec w (descendProgram buf sp) s u k ∧ k ≤ 22840*(n+1) ∧
      ChildState G xs u ∧ Stack.Holds buf sp cap (old ++ context G xs) u ∧
      (old ++ context G xs).length+50*factor*(Restore.remaining xs).length ≤ cap := by
  have hp : Stack.Parent G (Unpack.format book) xs (available xs) s :=
    ⟨parent.order,parent.ends,parent.rows,parent.mask⟩
  have short := selection_size good.ok good.apart
  obtain ⟨room,next⟩ := space_context t good space
  obtain ⟨v,k,ex,time,stack,arr,keep⟩ :=
    Stack.push_parent_spec t short fresh reg fit room hp held
      (fun p _ => row_words (bounds short width).1 p)
  have low (j : ℕ) (h : j ≤ 227) : v.arrs j = s.arrs j :=
    arr j (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_of_le h) (Nat.lt_trans (by decide : 228 < 800) fresh)))
  have num (j : ℕ) (h : j ≤ 37) : v.regs j = s.regs j :=
    keep j (by omega : j ≠ 511) (Nat.ne_of_lt (Nat.lt_trans (by omega : j < 800) reg)) (by omega : j ≠ 94)
  have ends : Endpoints v G := by
    refine ⟨(num 37 le_rfl).trans parent.ends.1,?_⟩
    intro a;rw [low _ (by split <;> decide)];exact parent.ends.2 _
  have arrays : Arrays v G := by
    intro a;rw [low 220 (by decide),low 221 (by decide)];exact table a
  obtain ⟨u,l,go,cost,_,state⟩ :=
    descend_masked t (Nat.le_trans (wordSize_mono_left (by decide : 4 ≤ 22) _) width)
      good.ok good.apart ((num _ (by decide)).trans parent.order) ends arrays
      (by rw [low 227 le_rfl,mask];exact parent.mask)
  exact ⟨_,_,ex.seq go,(Nat.add_le_add time cost).trans (by rw [←Nat.add_mul]),state,holds_keep stack go safe,next⟩

theorem pop_frame (t : G.Triangulated) (good : Good t xs) (fresh : 800 < buf) (reg : 800 < sp)
    (width : wordSize 22 (n+1) ≤ w) (fit : cap+100 < 2^w)
    (held : Stack.Holds buf sp cap (old ++ context G xs) s)
    (child : Solution (Restore.residual G xs) s) :
    ∃ u k, Exec w (Stack.popParent buf sp) s u k ∧ k ≤ 2200*(n+1) ∧
      Stack.Holds buf sp cap old u ∧ SavedParent G xs u ∧ Solution (Restore.residual G xs) u := by
  have short := selection_size good.ok good.apart
  obtain ⟨u,l,go,tm,parent,stack,arr,_⟩ :=
    Stack.pop_parent_spec (F:=Unpack.format book) (flags:=available xs)
      t short fresh reg fit held (fun p _ => row_words (bounds short width).1 p)
  exact ⟨_,_,go,tm,stack,⟨parent.order,parent.ends,parent.rows,parent.mask⟩,by
    unfold Solution;rw [arr outArr (by decide) (by decide) (by decide) (by decide)];exact child⟩

#print axioms push_frame
#print axioms pop_frame
end
end DFlat.Ram.Recovery
