import Resume

/-! Execute discovery and prepare the parent state before branching.
The live prefix of the selection array is decoded exactly once. -/
namespace DFlat.Ram.Recovery
open Local Physical GraphMinor.Compute Plane Structure
noncomputable section
variable {n e f w b d : ℕ} {G : Rotation n e f} {t : G.Triangulated}
    {s u : State} {r : G.Rows} {xs : List (PlacementData n)}

structure Good (t : G.Triangulated) (xs : List (PlacementData n)) : Prop where
  ok : ∀ a ∈ xs, patchOK t a
  apart : Restore.Separated G xs
  many : n+1 ≤ factor * xs.length
  branch : Recurrence.Branch factor (n+1) [(Restore.remaining xs).length]

def ChosenRings (t : G.Triangulated) (s : State) (b w : ℕ) :=
  ∃ r : G.Rows, Frame w G r s ∧ s.regs 147 < 2^w ∧
    ∃ ds : List (List (Plane.Dart e)), Written s b (ds.map (cycleEntry r)) ∧
      s.regs 145 = ds.length ∧ n+1 ≤ factor * ds.length ∧ Rotation.Laminar.Apart G ds ∧
      ∀ l ∈ ds, G.Obstructing l ∧ G.Chordless l ∧ ∀ x ∈ l.map G.tail, t.graph.degree x ≤ 12

def Front (t : G.Triangulated) (s : State) (b w : ℕ) :=
  s.regs 30 = n+1 ∧
  ((s.regs 146 = 0 ∧ ChosenRings t s b w) ∨
   (s.regs 146 = 1 ∧ ∃ xs, Good t xs ∧ SavedParent G xs s ∧ Arrays s G))

theorem decide_frame :
    ∃ (prog : Cmd) (b C c : ℕ), 800 < b ∧ 0 < c ∧
      ∀ {n e f w} {G : Rotation n e f} (t : G.Triangulated) {s : State},
        wordSize c (n+1) ≤ w → s.regs 30 = n+1 → Endpoints s G → Arrays s G → Degrees s G →
        ∃ u k, Exec w prog s u k ∧ k ≤ C*(n+1+1) ∧ Front t u b w := by
  obtain ⟨cmd,b,d,C,c,hb,hd,_,select⟩ := reserved_pass
    (F:=fun r => cycleGroup r) (J:=fun r => offers book r) inspect_cycles (inspect_patches book)
  have above := Nat.lt_trans hb hd
  obtain ⟨decode,Y,y,unpack⟩ := Unpack.ram_unpack book smallBook d
    (Nat.ne_of_gt (Nat.lt_trans (by decide : 403 < 800) above))
  refine ⟨.seq cmd (.ite (.reg 146) (.seq decode (Mask.eraseProgram d)) .skip),b,
    C+Y+1862,c+y+4,hb,by omega,?_⟩
  intro n e f w G t s width size ends arr deg
  have wc := Nat.le_trans (wordSize_mono_left (show c ≤ c+y+4 by omega) _) width
  have wy := Nat.le_trans (wordSize_mono_left (show y ≤ c+y+4 by omega) _) width
  have ww := Nat.le_trans (wordSize_mono_left (show 4 ≤ c+y+4 by omega) _) width
  obtain ⟨u,k,ex,cost,order,r,frame,fit,out⟩ := select t wc size ends arr deg
  rcases result r t out with ⟨ds,flag,wire,len,amount,plan,low⟩|⟨xs,flag,wire,len,amount,plan,valid⟩
  · have read : (Expr.reg 146).eval w u = some 0 := by simp [flag]
    obtain ⟨L,eq,_,good,apart,_⟩ := plan
    have same : ds = L := List.map_injective_iff.mpr (fun _ _ e => Sum.inl.inj e) eq
    subst L
    exact ⟨_,_,ex.seq (Exec.ite_false read (Exec.skip _)),by rw [Nat.add_mul,Nat.add_mul,Expr.cost_reg];omega,
      order,.inl ⟨flag,r,frame,fit,ds,wire,len,amount,apart,
        fun l h => ⟨(good _ h).1,(good _ h).2,low _ h⟩⟩⟩
  have read : (Expr.reg 146).eval w u = some 1 := by
    have := frame.tables.word
    simp [flag,show 1 < 2^w by omega]
  obtain ⟨ys,eq,ok,sep,_,branch,_⟩ := plan
  have same : xs = ys := List.map_injective_iff.mpr (fun _ _ e => Sum.inr.inj e) eq
  subst ys
  obtain ⟨v,j,parse,tm,stored,keep,regs⟩ := unpack r xs order wy (selection_size ok sep)
    (marks_bound t (fun x m => (valid x m).2) r) wire fit
  have preserved (i : ℕ) (le : i ≤ 224) : v.arrs i = u.arrs i := keep i (by omega : i ≠ 403)
  have reg (i : ℕ) (h : i < 455) : v.regs i = u.regs i :=
    regs i (Nat.ne_of_lt h) (.inl (Nat.lt_trans h (by decide : 455 < 490)))
  have fv := frame.keep (reg _ (by decide)) preserved
  have written : Written v d (xs.map (offer book r)) := by
    unfold Written
    rw [reg 145 (by decide),reg 147 (by decide),keep d (Nat.ne_of_gt
      (Nat.lt_trans (by decide : 403 < 800) above))]
    exact wire
  obtain ⟨z,l,go,time,N,en,ar,mask',stable⟩ :=
    erase t fv ((reg _ (by decide)).trans order) written
      (Nat.lt_trans (by decide : 300 < 800) above) ww (by rw [reg 147 (by decide)];exact fit) ok sep
  rw [mask] at mask'
  have noWrites (i : ℕ) (hi : i ≠ 157) : z.regs i = v.regs i := by
    apply go.regs_eq_of_not_mem_writtenRegs
    rw [show (Mask.eraseProgram d).writtenRegs = (Mask.eraseProgram 0).writtenRegs from rfl]
    have sub : (Mask.eraseProgram 0).writtenRegs ⊆ {157} := by decide +kernel
    exact fun h => hi (Finset.mem_singleton.mp (sub h))
  have data := stored.keep (u:=z) ((noWrites 455 (by decide)).trans stored.count)
    (stable 403 (by decide))
  have one := (noWrites 146 (by decide)).trans ((reg 146 (by decide)).trans flag)
  have totalY : j ≤ Y*(n+1+1) := tm.trans (Nat.mul_le_mul_left Y (by omega))
  exact ⟨_,_,ex.seq (Exec.ite_true read (by decide) (parse.seq go)),by
    rw [Nat.add_mul,Nat.add_mul,Expr.cost_reg];omega,
    N,.inr ⟨one,xs,⟨ok,sep,amount,branch⟩,⟨N,en,data,mask'⟩,ar⟩⟩

#print axioms decide_frame
end
end DFlat.Ram.Recovery
