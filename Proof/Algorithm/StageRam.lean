import ConfigStep

/-! One uniform structural decision and the downward configuration
step. The first alternative leaves the selected rings in the output
array. The second alternative leaves a strictly smaller packed child or
an immediate coloring if that child has at most three vertices. -/
namespace DFlat.Ram.Local
open Plane Structure Structure.Restore Physical GraphMinor.Compute
noncomputable section
variable {n e f w b d : ℕ} {G : Rotation n e f} {s : State}

def After (w : ℕ) (t : G.Triangulated) (r : G.Rows) (u : State) (b d : Arr) : Prop :=
  (u.regs 146 = 0 ∧ Frame w G r u ∧
   ∃ ds : List (List (Plane.Dart e)),
    Written u b (ds.map (cycleEntry r)) ∧ u.regs 145 = ds.length ∧ n+1 ≤ factor*ds.length ∧
    CyclePlan G (ds.map Sum.inl) ∧ ∀ l ∈ ds, ∀ x ∈ l.map G.tail, t.graph.degree x ≤ 12) ∨
  (u.regs 146 = 1 ∧
   ∃ xs : List (PlacementData n), Written u d (xs.map (offer book r)) ∧
    n+1 ≤ factor*xs.length ∧ ConfigurationPlan t (xs.map Sum.inr) ∧
    (∀ a ∈ xs, realized t a ∧ ∀ x, patchSupport a x → t.graph.degree x ≤ 12) ∧
    factor*(remaining xs).length+(n+1) ≤ factor*(n+1) ∧ ChildState G xs u)

set_option maxRecDepth 8000 in
theorem next_frame :
    ∃ (program : Cmd) (b d : Arr) (C c : ℕ), 800 < b ∧ b < d ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {w : ℕ} {s : State} (t : G.Triangulated),
    wordSize c (n+1) ≤ w → s.regs 30 = n+1 →
    Endpoints s G → Arrays s G → Degrees s G →
    ∃ u k, Exec w program s u k ∧ k ≤ C*(n+1+1) ∧
      ∃ r : G.Rows, After w t r u b d := by
  obtain ⟨cmd,b,d,C,c,hb,hd,_,run⟩ := reserved_pass
    (F:=fun r => cycleGroup r) (J:=fun r => offers book r) inspect_cycles (inspect_patches book)
  refine ⟨.seq cmd (.ite (.reg 146) (descend d) .skip),b,d,C+22502,c+4,hb,hd,by omega,?_⟩
  intro n m f G w s t width size ends arr deg
  have wc := Nat.le_trans (wordSize_mono_left (show c ≤ c+4 by omega) _) width
  have low := Nat.le_trans (wordSize_mono_left (show 4 ≤ c+4 by omega) _) width
  obtain ⟨u,k,ex,tm,nu,r,frame,fit,out⟩ := run t wc size ends arr deg
  rcases result r t out with ⟨ds,flag,ok⟩|⟨xs,flag,data,_,many,plan,valid⟩
  · have read : (Expr.reg 146).eval w u = some 0 := by simp [flag]
    exact ⟨_,_,ex.seq (Exec.ite_false read (Exec.skip _)),by rw [Nat.add_mul,Expr.cost_reg];omega,
      r,.inl ⟨flag,frame,ds,ok⟩⟩
  have read : (Expr.reg 146).eval w u = some 1 := by
    have := frame.tables.word
    simp [flag,show 1 < 2^w by omega]
  obtain ⟨ys,eq,h,sep,cap,branch,smaller,conn,restore⟩ := plan
  have id : xs = ys := List.map_injective_iff.mpr (fun _ _ e => Sum.inr.inj e) eq
  subst ys
  obtain ⟨v,l,go,time,keep,child⟩ := descend_spec t frame nu data (Nat.lt_trans (by decide : 300 < 800) (Nat.lt_trans hb hd)) low fit h sep
  have reg (j : ℕ) (good : j = 145 ∨ j = 146 ∨ j = 147) : v.regs j = u.regs j := by
    apply go.regs_eq_of_not_mem_writtenRegs
    rw [show (descend d).writtenRegs = (descend 0).writtenRegs from rfl]
    rcases good with rfl|rfl|rfl <;> decide +kernel
  have written : Written v d (xs.map (offer book r)) := by
    unfold Written
    rw [reg 145 (by simp),reg 147 (by simp),keep d (Nat.lt_trans (by decide : 234 < 800) (Nat.lt_trans hb hd))]
    exact data
  exact ⟨_,_,ex.seq (Exec.ite_true read (by decide) go),by rw [Nat.add_mul,Expr.cost_reg];omega,
    r,.inr ⟨(reg _ (by simp)).trans flag,xs,written,many,
      ⟨xs,rfl,h,sep,cap,branch,smaller,conn,restore⟩,valid,smaller,child⟩⟩

#print axioms next_frame
end
end DFlat.Ram.Local
