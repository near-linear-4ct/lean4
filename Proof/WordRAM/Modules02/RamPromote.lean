import RamImprove

/-! One fixed program for d consecutive levels. All d moves operate
on the very same exterior: insertion is delayed until after the final
filter. This suffices because an already extendible ring admits a
no-op exchange. Only the surviving sublist must advance. -/
namespace DFlat.Ram.Batch
open Plane GraphMinor.Compute Physical Physical.KempeGraph Simultaneous Outside
variable {K N w : ℕ}
open Classical
noncomputable def testLevel (book : Fin K → Trace.Patch) (d : ℕ)
    (i : Fin K) (xs : List Color) : Bool := decide (Extendible (book i) d xs)

theorem level_test {book : Fin K → Trace.Patch} {d i xs} :
    testLevel book d i xs = true ↔ Extendible (book i) d xs := by
  unfold testLevel; exact decide_eq_true_iff

theorem opportunity {H : Fin N → Fin N → Prop} {c : Fin N → Color}
    {r : Simultaneous.Ring N} {d} (proper : Coloring H c) (disk : r.exterior H)
    (h : r.level (d+1) c) :
    ∃ u, Kempe H c u ∧ Extendible r.g d (r.border.map u) := by
  rw [Ring.level,Extendible] at h
  rcases h with done|can
  · exact ⟨c,⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,
      fun _ => rfl⟩,done⟩
  obtain ⟨u,e,_,ready⟩ := can H _ _ c disk.1 disk.2 proper rfl
  exact ⟨u,e,ready⟩

def Stable (A : ℕ) (s t : State) :=
  ∀ i : ℕ, (220 ≤ i ∧ i ≤ 300) ∨ (303 ≤ i ∧ i ≤ 409 ∧ i ≠ 401 ∧ i ≠ 403) ∨
    (500 ≤ i ∧ A < i) → t.arrs i = s.arrs i

structure Layout {α : Type} (B : Fin K → Trace.Patch) (F : Format α N K)
    (R : α → Simultaneous.Ring N) (w : ℕ) (x : α) : Prop where
  format : Conforms F (fun j => (B j).ring) w x
  patch : (R x).g = B (F.kind x)
  order : (R x).border = F.ring x

theorem promote (B : Fin K → Trace.Patch) (short : ∀ j, (B j).ring ≤ 18) (d : ℕ) :
    ∃ (cmd : Cmd) (A L C : ℕ), ∀ {α : Type} {n e f w : ℕ} {G : Rotation n e f}
      (_tri : G.Triangulated) (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Color)
      (F : Format α (n+1) K) (R : α → Simultaneous.Ring (n+1)) (xs : List α) (s : State),
      (∀ x ∈ xs, Layout B F R w x) →
      (∀ x ∈ xs, (R x).exterior (activeAdj G active)) →
      (∀ x ∈ xs, (R x).level d paint) →
      Coloring (activeAdj G active) paint → s.regs 30 = n+1 → Endpoints s G →
      PaintAt s active paint → Stored F xs s →
      wordSize 4 (n+1) ≤ w → Vote.Fits w (n+1) xs.length →
      (n+1)+40*xs.length+K+100 < 2^w → L < 2^w →
      ∃ t l, Exec w cmd s t l ∧ l ≤ C*(n+1+xs.length+1) ∧
        t.regs 30 = n+1 ∧ Endpoints t G ∧ Stable A s t ∧ t.regs 499 = s.regs 499 ∧
        ∃ c, Reaches (activeAdj G active) d paint c ∧ Coloring (activeAdj G active) c ∧
          PaintAt t active c ∧
          ∃ ys : List α, Stored F ys t ∧ ys.Sublist xs ∧ xs.length ≤ factor^d*ys.length ∧
            ∀ x ∈ ys, (R x).level 0 c := by
  induction d with
  | zero =>
    refine ⟨.skip,0,0,1,?_⟩
    intro α n e f w G tri active paint F R xs s layout disk level proper N ends store data _ _ _ _
    exact ⟨_,_,Exec.skip _,by omega,N,ends,fun _ _ => rfl,rfl,paint,rfl,proper,
      store,xs,data,.refl _,by simp,level⟩
  | succ d ih =>
    obtain ⟨cmd,A,L,C,run⟩ := ih
    obtain ⟨step,a,l,c,hi,go⟩ := improve _ short (testLevel B d)
    refine ⟨.seq step cmd,max A a,max L l,c+C,?_⟩
    intro α n e f w G tri active paint F R xs s layout disk levels proper N ends store data width fit big limit
    have can (x) (m : x ∈ xs) : ∃ u, Kempe (activeAdj G active) paint u ∧
        testLevel B d (F.kind x) ((F.ring x).map u) = true := by
      obtain ⟨u,change,ok⟩ := opportunity proper (disk _ m) (levels _ m)
      rw [(layout x m).patch,(layout x m).order] at ok
      exact ⟨u,change,level_test.mpr ok⟩
    obtain ⟨u,j,exec,tm,nu,eu,held,stamp,z,change,valid,atZ,ys,rows,sub,hits,ok⟩ :=
      go tri active paint F xs s (fun _ m => (layout _ m).format) can proper N ends store data
        width fit big (by omega)
    have le := sub.length_le
    have next (x) (m : x ∈ ys) : (R x).level d z := by
      rw [Ring.level,(layout _ (sub.subset m)).patch,(layout _ (sub.subset m)).order]
      exact level_test.mp (ok x m)
    obtain ⟨t,k,ex,time,num,et,keep,saved,y,path,good,atY,ws,record,inc,amount,level⟩ :=
      run tri active z F R ys u (fun _ m => layout _ (sub.subset m))
        (fun _ m => disk _ (sub.subset m)) next valid nu eu atZ rows width
        (by unfold Vote.Fits at *;omega) (by omega) (by omega)
    refine ⟨t,_,exec.seq ex,?_,num,et,?_,saved.trans stamp,y,⟨z,change,valid,path⟩,good,atY,ws,
      record,inc.trans sub,?_,level⟩
    · rw [Nat.add_mul];exact Nat.add_le_add tm (time.trans (Nat.mul_le_mul_left C (by omega)))
    · intro i h
      exact (keep i (by omega)).trans (held i (by omega) (by omega))
    · rw [pow_succ',Nat.mul_assoc]
      exact hits.trans (Nat.mul_le_mul_left factor amount)

#print axioms promote
end DFlat.Ram.Batch
