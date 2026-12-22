import RamCollect
import RamStreamSpec

namespace DFlat.Ram.Local
open Plane DFlat.Ram.Probe Physical GraphMinor.Compute Structure Trace
noncomputable section

theorem cycles_observable : Observable (fun r => cycleWords r) :=
  fun {_ _} seed => seed.cycles

theorem patch_observable {g : Patch} {a l} (b : Belt g a l) :
    Observable (fun r => patchWords r g a l) :=
  fun {_ _} seed => seed.patches b

def FromArrays (F : Stream) : Prop :=
  ∃ (prog : Cmd) (dest : Arr) (C c : ℕ), 224 < dest ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {w : ℕ} {s : State},
    G.Triangulated → wordSize c (n+1) ≤ w → s.regs 30 = n+1 →
    Endpoints s G → Arrays s G → Degrees s G →
    ∃ t k, Exec w prog s t k ∧ k ≤ C*(n+1+1) ∧ t.regs 30 = n+1 ∧
    ∃ r : G.Rows, Frame w G r t ∧
      t.regs 136 = ((List.finRange (n+1)).flatMap (F r)).length ∧
      (t.arrs dest).take (t.regs 136) = (List.finRange (n+1)).flatMap (F r)

theorem from_arrays {F : Stream} (h : Observable F) : FromArrays F := by
  obtain ⟨cmd,dest,C,c,hi,_,go⟩ := collect h
  refine ⟨.seq First.init cmd,dest,70+C,2+c,hi,by omega,?_⟩
  intro n m f G w s tri width size ends table deg
  have wide := Nat.le_trans (wordSize_mono_left (show 2 ≤ 2+c by omega) _) width
  have rest := Nat.le_trans (wordSize_mono_left (show c ≤ 2+c by omega) _) width
  obtain ⟨u,k,run,fee,_,rep,N,en,ar,de,_⟩ := ram_first size ends table deg tri wide
  have space := Reserve.fit wide
  have e := tri.euler
  rw [tri.handshaking] at e
  have frame : Frame w G (ramRows (s:=u) (R:=G) rep) u :=
    ⟨⟨by omega,by omega,en,ar,de⟩,rep,rfl⟩
  obtain ⟨t,j,ex,time,post,order,len,data⟩ := go tri rest N frame
  exact ⟨_,_,run.seq ex,by rw [Nat.add_mul];omega,order,_,post,len,data⟩

theorem cycles_linear : FromArrays (fun r => cycleWords r) := from_arrays cycles_observable

theorem patches_linear {g : Patch} {a l} (b : Belt g a l) :
    FromArrays (fun r => patchWords r g a l) := from_arrays (patch_observable b)

#print axioms cycles_linear
#print axioms patches_linear
end
end DFlat.Ram.Local
