import DFlat.Cycles.FiveProbe

/-! The local alternatives of Lemma 13.2. We keep each intermediate
coloring. A failed rotation costs at most three successful changes. -/

namespace DFlat.Cycles.Five
open Outside
variable {V : Type} {H : V → V → Prop} {r : Ring V} {c z : V → Color}
    {xs : List (V → Color)} {A B C D : Color}

structure Base (r : Ring V) (c : V → Color) (A B C D : Color) : Prop where
  ab : A ≠ B
  ac : A ≠ C
  ad : A ≠ D
  bc : B ≠ C
  bd : B ≠ D
  cd : C ≠ D
  a : c r.a = A
  b : c r.b = B
  c' : c r.c = C
  d : c r.d = B
  e : c r.e = C

theorem base_exists (h : code (c ∘ r.atPos) = start) (hc : Coloring H c) (disk : r.Disk H) :
    ∃ A B C D, Base r c A B C D := by
  have missing : ∀ a b c : Color, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨d,ad,bd,cd⟩ := missing (c r.a) (c r.b) (c r.c)
  have ab : c r.a ≠ c r.b := (disk.proper hc).1
  have bc : c r.b ≠ c r.c := (disk.proper hc).2.1
  change diag (c r.a) (c r.b) (c r.c) (c r.d) (c r.e) = _ at h
  simp [diag,start] at h
  exact ⟨_,_,_,d,ab,h.1,ad,bc,bd,cd,rfl,rfl,rfl,h.2.1.symm,h.2.2.1.symm⟩

private theorem moved {u : V} (h : c u = A) (ne : A ≠ B) :
    Single H c (flip H c A B u) := ⟨A,B,u,ne,.inl h,rfl⟩

private theorem diag_ring (z : V → Color) (r : Ring V) :
    code (z ∘ r.atPos) = diag (z r.a) (z r.b) (z r.c) (z r.d) (z r.e) := rfl

theorem rotate (s : Base r c A B C D) (disk : r.Disk H)
    (sep : ¬ Joined H c B A r.d r.a) :
    code (flip H c B A r.d ∘ r.rot.atPos) = start := by
  have link : Joined H c B A r.a r.b :=
    .edge (disk.1 (r.a,r.b) (by simp [Ring.arcs,chain])) (.inr s.a) (.inl s.b)
  have miss : ¬ Joined H c B A r.d r.b := fun h => sep (h.trans link.rev)
  rw [code_rot,diag_ring,flip_miss sep,flip_miss miss,
    flip_out (s.c' ▸ (Ne.symm s.bc)) (s.c' ▸ (Ne.symm s.ac)),flip_seed s.d,
    flip_out (s.e ▸ (Ne.symm s.bc)) (s.e ▸ (Ne.symm s.ac))]
  simp [s.a,s.b,s.c',s.e,diag,left,start,s.ac,Ne.symm s.ab,Ne.symm s.bc]

private theorem opposite (s : Base r c A B C D) (disk : r.Disk H)
    (locked : Joined H c B A r.d r.a) : ¬ Joined H c C D r.c r.e := by
  intro cross
  apply Ring.disjoint_paths disk.2 (a:=r.b) (b:=r.c) (d:=r.d) (e:=r.e) _ _ cross locked
  · intro v h₁ h₂
    have := s.bc
    have := s.ac
    have := s.bd
    have := s.ad
    unfold pair at h₁ h₂; grind
  · exact .cons _ (.refl _)

private theorem first_change (s : Base r c A B C D) (disk : r.Disk H)
    (locked : Joined H c B A r.d r.a) :
    code (flip H c C D r.c ∘ r.atPos) = only1 := by
  have no := opposite s disk locked
  rw [diag_ring,flip_out (s.a ▸ s.ac) (s.a ▸ s.ad),flip_out (s.b ▸ s.bc) (s.b ▸ s.bd),
      flip_seed s.c',flip_out (s.d ▸ s.bc) (s.d ▸ s.bd),flip_miss no]
  simp [diag,only1,s.a,s.b,s.d,s.e,s.ad,Ne.symm s.ab,Ne.symm s.cd,Ne.symm s.bc]

private theorem back_change (s : Base r c A B C D) (disk : r.Disk H)
    (joined : Joined H c B D r.b r.d) :
    code (flip H c A C r.a ∘ r.atPos) = left start := by
  have miss : ¬ Joined H c A C r.a r.c := by
    intro cross
    apply Ring.disjoint_paths disk.2 (a:=r.a) (b:=r.b) (d:=r.c) (e:=r.e) _ _ joined cross.rev
    · intro v h₁ h₂
      have := s.ab
      have := s.bc
      have := s.ad
      have := s.cd
      unfold pair at h₁ h₂; grind
    · exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.refl _))))
  have link : Joined H c A C r.a r.e :=
    (Inside.edge (disk.1 (r.e,r.a) (by simp [Ring.arcs,chain]))
      (Or.inr s.e) (Or.inl s.a)).rev
  rw [diag_ring,flip_seed s.a,flip_out (s.b ▸ Ne.symm s.ab) (s.b ▸ s.bc),
    flip_miss miss,flip_out (s.d ▸ Ne.symm s.ab) (s.d ▸ s.bc),flip_hit link]
  simp [diag,left,start,s.b,s.c',s.d,s.e,exchange,Ne.symm s.ac,s.bc,s.ab]

theorem blocked {o : Oracle V} (ok : Correct H o) (hist : Saved H z xs) (seen : c ∈ xs) (ready : code (c ∘ r.atPos) = start)
    (s : Base r c A B C D) (disk : r.Disk H) (locked : Joined H c B A r.d r.a) :
    let ys := Plan.eval o (resolve r c A B C D xs)
    Saved H z ys ∧ ys.length ≤ xs.length + 3 ∧ Result r ys := by
  simp only [resolve,Plan.eval,ok.flip]
  have old : Have r xs start := ⟨c,seen,ready⟩
  let t := flip H c C D r.c
  have first : Saved H z (t::xs) := hist.push seen (moved s.c' s.cd)
  have ht : Have r (t::xs) only1 := ⟨t,List.mem_cons_self,first_change s disk locked⟩
  have mem : c ∈ t::xs := List.mem_cons_of_mem _ seen
  by_cases together : Joined H c B D r.b r.d
  · rw [ite_eq_left ((ok _ _ _ _ _).mpr together)]
    simp only [Plan.eval,ok.flip]
    let u := flip H c A C r.a
    have second : Saved H z (u::t::xs) := first.push mem (moved s.a s.ac)
    have hu : Have r (u::t::xs) (left start) :=
      ⟨u,List.mem_cons_self,back_change s disk together⟩
    exact ⟨second,by simp,(Result.equality ht.push.rot old.push.push.rot hu.rot).back⟩
  rw [ite_eq_right (mt (ok _ _ _ _ _).mp together),Plan.eval]
  let u := flip H c B D r.b
  have second : Saved H z (u::t::xs) := first.push mem (moved s.b s.bd)
  have ua : u r.a = A := (flip_out (s.a ▸ s.ab) (s.a ▸ s.ad)).trans s.a
  have ub : u r.b = D := flip_seed s.b
  have uc : u r.c = C := (flip_out (s.c' ▸ Ne.symm s.bc) (s.c' ▸ s.cd)).trans s.c'
  have ud : u r.d = B := (flip_miss together).trans s.d
  have ue : u r.e = C := (flip_out (s.e ▸ Ne.symm s.bc) (s.e ▸ s.cd)).trans s.e
  have hu : Have r (u::t::xs) only2 := by
    refine ⟨u,List.mem_cons_self,?_⟩
    rw [diag_ring,ua,ub,uc,ud,ue]
    simp [diag,only2,s.ac,Ne.symm s.bd,Ne.symm s.ab,s.cd]
  by_cases contact : Joined H u C D r.e r.c
  · rw [ite_eq_left ((ok _ _ _ _ _).mpr contact)]
    simp only [Plan.eval,ok.flip]
    have avoid : ¬ Joined H u B A r.d r.a := by
      intro cross
      apply Ring.disjoint_paths disk.2 (a:=r.b) (b:=r.c) (d:=r.d) (e:=r.e) _ _ contact.rev cross
      · intro v h₁ h₂
        have := s.bc
        have := s.ac
        have := s.bd
        have := s.ad
        unfold pair at h₁ h₂; grind
      · exact .cons _ (.refl _)
    let x := flip H u B A r.d
    have third : Saved H z (x::u::t::xs) := second.push List.mem_cons_self (moved ud (Ne.symm s.ab))
    have hx : Have r (x::u::t::xs) (left (left (left (left start)))) := by
      refine ⟨x,List.mem_cons_self,?_⟩
      unfold x
      rw [diag_ring,flip_miss avoid,flip_out (ub ▸ Ne.symm s.bd) (ub ▸ Ne.symm s.ad),
        flip_out (uc ▸ Ne.symm s.bc) (uc ▸ Ne.symm s.ac),flip_seed ud,
        flip_out (ue ▸ Ne.symm s.bc) (ue ▸ Ne.symm s.ac),ua,ub,uc,ue]
      simp [diag,left,start,s.ac,Ne.symm s.ad,s.cd]
    exact ⟨third,by simp,(Result.equality hu.push.rot.rot hx.rot.rot old.push.push.push.rot.rot).back.back⟩
  · rw [ite_eq_right (mt (ok _ _ _ _ _).mp contact)]
    simp only [Plan.eval,ok.flip]
    have miss : ¬ Joined H u C D r.e r.b := by
      intro p
      exact contact (p.trans (.edge (disk.1 (r.b,r.c) (by simp [Ring.arcs,chain]))
        (.inr ub) (.inl uc)))
    let x := flip H u C D r.e
    have third : Saved H z (x::u::t::xs) := second.push List.mem_cons_self (moved ue s.cd)
    have hx : Have r (x::u::t::xs) only4 := by
      refine ⟨x,List.mem_cons_self,?_⟩
      unfold x
      rw [diag_ring,flip_out (ua ▸ s.ac) (ua ▸ s.ad),flip_miss miss,flip_miss contact,
        flip_out (ud ▸ s.bc) (ud ▸ s.bd),flip_seed ue,ua,ub,uc,ud]
      simp [diag,only4,s.ac,Ne.symm s.bd,s.cd,Ne.symm s.ab]
    exact ⟨third,by simp,Result.singleton old.push.push.push ht.push.push hu.push hx⟩

theorem advance (hist : Saved H z xs) (seen : c ∈ xs) (ready : code (c ∘ r.atPos) = start)
    (disk : r.Disk H) :
    (∃ ys, Saved H z ys ∧ ys.length ≤ xs.length + 3 ∧ Result r ys) ∨
    (∃ d, Saved H z (d::xs) ∧ code (d ∘ r.rot.atPos) = start) := by
  obtain ⟨A,B,C,D,s⟩ := base_exists ready (hist.proper c seen) disk
  by_cases locked : Joined H c B A r.d r.a
  · obtain ⟨o,ok⟩ := oracle_exists H
    exact .inl ⟨_,blocked ok hist seen ready s disk locked⟩
  · exact .inr ⟨_,hist.push seen (moved s.d (Ne.symm s.ab)),rotate s disk locked⟩

end DFlat.Cycles.Five
