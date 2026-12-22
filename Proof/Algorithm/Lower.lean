import Recovery
import RamBackup
import RamRepeat

namespace DFlat.Ram.Recovery
open Local Structure Physical Physical.KempeGraph Outside Plane GraphMinor.Compute Simultaneous
noncomputable section

variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {t : G.Triangulated}
  {xs ys : List (PlacementData n)} {c : Fin (n+1) → Color}

abbrev Rows (xs : List (PlacementData n)) (s : State) := Batch.Stored (Unpack.format book) xs s
abbrev Saved (xs : List (PlacementData n)) (s : State) := Batch.Backup (Unpack.format book) xs s

structure StateOK (G : Rotation n e f) (xs : List (PlacementData n))
    (c : Fin (n+1) → Color) (s : State) : Prop where
  N : s.regs 30 = n+1
  ends : Endpoints s G
  colors : PaintAt s (available xs) c
  proper : Coloring (Restore.suspended G xs) c

theorem StateOK.keep {u : State} (h : StateOK G xs c s)
    (regs : u.regs 30 = s.regs 30 ∧ u.regs 37 = s.regs 37)
    (ar : ∀ i : ℕ, i = 36 ∨ i = 37 ∨ i = 400 ∨ i = 401 → u.arrs i = s.arrs i) :
    StateOK G xs c u := by
  refine ⟨regs.1.trans h.N,⟨regs.2.trans h.ends.1,?_⟩,⟨?_,?_⟩,h.proper⟩
  · intro d;rw [ar _ (by split <;> simp)];exact h.ends.2 d
  · intro i;rw [ar 400 (by simp)];exact h.colors.mask i
  · intro i;rw [ar 401 (by simp)];exact h.colors.colors i

theorem kept_backup {u : State} (h : Saved xs s)
    (regs : u.regs 499 = s.regs 499) (ar : u.arrs 404 = s.arrs 404) : Saved xs u :=
  ⟨regs.trans h.count,by rw [ar];exact h.cap,by rw [ar];exact h.data⟩

theorem row_words (fit : n+8203 < 2^w) (x : PlacementData n) :
    ∀ j, (Unpack.format book).row x j < 2^w := (layout fit x).format.fits

theorem lower :
    ∃ (prog : Cmd) (L C : ℕ), ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated)
      {xs : List (PlacementData n)} {c : Fin (n+1) → Color} {s : State},
      wordSize 22 (n+1) ≤ w → L < 2^w →
      (∀ x ∈ xs, patchOK t x) → Restore.Separated G xs → StateOK G xs c s → Rows xs s →
      ∃ u k, Exec w prog s u k ∧ k ≤ C*(n+1) ∧ Saved xs u ∧
        ∃ d, StateOK G xs d u ∧ Reaches (Restore.suspended G xs) 25 c d ∧
          ∃ ys, Rows ys u ∧ ys.Sublist xs ∧ xs.length ≤ scale*ys.length ∧
            ∀ p ∈ ys, Extendible (book p.1).g 0 (((Unpack.format book).ring p).map d) := by
  obtain ⟨cmd,A,L,C,step⟩ := Batch.promote catalogue (fun i => (smallBook i).2) 25
  refine ⟨.seq Batch.backup cmd,L,2400+3*C,?_⟩
  intro n e f w G tri xs c s width cap ok apart atS data
  have short := selection_size ok apart
  obtain ⟨large,fit,terms⟩ := bounds short width
  obtain ⟨u,k,copy,time,saved,arr,reg⟩ := Batch.ram_backup data
    (fun x _ => row_words large x) (by omega : 40*xs.length+100 < 2^w)
  have us := atS.keep (u:=u) ⟨reg _ (by decide) (by decide),reg _ (by decide) (by decide)⟩
    (fun i h => arr i (by omega : i ≠ 404))
  have ud := data.keep (u:=u)
    ((reg _ (by decide) (by decide)).trans data.count) (arr _ (by decide))
  have ext (p) (m : p ∈ xs) : (Restore.ring p).exterior (activeAdj G (available xs)) := by
    rw [graph];exact (Restore.exteriors ok apart).disk xs (List.Sublist.refl _) _ m
  have hc : Coloring (activeAdj G (available xs)) c := by rw [graph];exact atS.proper
  have lev (p) (m : p ∈ xs) : (Restore.ring p).level 25 c :=
    (ok p m).2.1.start (Restore.ring p).len (ext _ m).1 hc
  have low := Nat.le_trans (wordSize_mono_left (by decide : 4 ≤ 22) _) width
  obtain ⟨v,l,ex,tm,N,en,mem,backup,d,path,proper,colors,ys,rows,sub,hits,final⟩ := step
    tri (available xs) c (Unpack.format book) Restore.ring xs u (fun x _ => layout large x) ext lev
    hc us.N us.ends us.colors ud low fit terms cap
  rw [graph] at proper path
  refine ⟨_,_,copy.seq ex,?_,kept_backup saved backup (mem 404 (.inr (.inl (by decide)))),d,
    ⟨N,en,colors,proper⟩,path,ys,rows,sub,hits,?_⟩
  · have h := Nat.mul_le_mul_left C (show n+1+xs.length+1 ≤ 3*(n+1) by omega)
    rw [Nat.add_mul,Nat.mul_comm 3 C,Nat.mul_assoc C]
    omega
  · intro p m
    rw [←border]
    exact final p m

#print axioms lower
end
end DFlat.Ram.Recovery
