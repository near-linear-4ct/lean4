import DFlat.Cycles.Five

/-! A deterministic schedule for Lemma 13.2. Every oracle call supplies
one component mask. A saved coloring may be reused in multiple branches. -/

namespace DFlat.Cycles.Five
open Outside
variable {V : Type} {H : V → V → Prop} {c z : V → Color} {r : Ring V}
    {o : Oracle V} {xs : List (V → Color)}

def normalize (r : Ring V) (c : V → Color) : Ring V :=
  if code (c ∘ r.atPos) = start then r
  else if code (c ∘ r.rot.atPos) = start then r.rot
  else if code (c ∘ r.rot.rot.atPos) = start then r.rot.rot
  else if code (c ∘ r.rot.rot.rot.atPos) = start then r.rot.rot.rot
  else r.rot.rot.rot.rot

theorem normalize_ok (disk : r.Disk H) (hc : Coloring H c) (h : Three (c ∘ r.atPos)) :
    Shift r (normalize r c) ∧ code (c ∘ (normalize r c).atPos) = start := by
  obtain ⟨s,sh,eq⟩ := align (disk.proper hc) h
  unfold normalize
  split
  · exact ⟨.inl rfl,by assumption⟩
  split
  · exact ⟨.inr (.inl rfl),by assumption⟩
  split
  · exact ⟨.inr (.inr (.inl rfl)),by assumption⟩
  split
  · exact ⟨.inr (.inr (.inr (.inl rfl))),by assumption⟩
  · exact ⟨.inr (.inr (.inr (.inr rfl))),by unfold Shift at sh; grind⟩

def unusedColor (a b c : Color) : Color :=
  if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1
  else if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 then 2
  else 3

theorem base_fixed (ready : code (c ∘ r.atPos) = start) (hc : Coloring H c) (disk : r.Disk H) :
    Base r c (c r.a) (c r.b) (c r.c) (unusedColor (c r.a) (c r.b) (c r.c)) := by
  obtain ⟨A,B,C,D,b⟩ := base_exists ready hc disk
  have missing : ∀ a b c, a ≠ unusedColor a b c ∧ b ≠ unusedColor a b c ∧
      c ≠ unusedColor a b c := by decide
  rw [b.a,b.b,b.c']
  obtain ⟨a,d,e⟩ := missing A B C
  exact ⟨b.ab,b.ac,a,b.bc,d,e,b.a,b.b,b.c',b.d,b.e⟩

def play : Nat → Ring V → (V → Color) → List (V → Color) → Plan V (List (V → Color))
  | 0, _, _, xs => .ret xs
  | n+1, r, c, xs =>
    let A := c r.a
    let B := c r.b
    let C := c r.c
    .probe c B A r.d fun hits =>
      if hits r.a then resolve r c A B C (unusedColor A B C) xs
      else
        let d := recolor c B A hits
        play n r.rot d (d::xs)

def schedule (r : Ring V) (c : V → Color) := play 4 (normalize r c) c [c]

theorem play_cost (n : Nat) (r : Ring V) (c : V → Color)
    (xs : List (V → Color)) (o : Oracle V) :
    Plan.cost o (play n r c xs) ≤ n+4 := by
  induction n generalizing r c xs with
  | zero => simp [play,Plan.cost]
  | succ n ih =>
    rw [play,Plan.cost]
    split
    · have := resolve_cost r c (c r.a) (c r.b) (c r.c) (unusedColor (c r.a) (c r.b) (c r.c)) xs o
      omega
    · apply Nat.succ_le_succ
      exact ih _ _ _

def rotated : Nat → Code
  | 0 => start
  | n+1 => left (rotated n)

theorem play_spec (n : Nat) (bound : n ≤ 4) (ok : Correct H o)
    (disk : r.Disk H) (hist : Saved H z xs) (count : xs.length+n = 5)
    (seen : c ∈ xs) (ready : code (c ∘ r.atPos) = start)
    (all : ∀ i, i+n ≤ 4 → Have r xs (rotated i)) :
    let ys := Plan.eval o (play n r c xs)
    Saved H z ys ∧ ys.length ≤ 7 ∧ Result r ys := by
  induction n generalizing r c xs with
  | zero =>
    exact ⟨hist,by simp [play,Plan.eval]; omega,Result.three (all 0 (by decide))
      (all 1 (by decide)) (all 2 (by decide)) (all 3 (by decide)) (all 4 (by decide))⟩
  | succ n ih =>
    have b := base_fixed ready (hist.proper _ seen) disk
    simp only [play,Plan.eval]
    split
    · rename_i hit
      have res := blocked ok hist seen ready b disk ((ok _ _ _ _ _).mp hit)
      exact ⟨res.1,Nat.le_trans res.2.1 (by omega),res.2.2⟩
    · rename_i miss
      rw [ok.flip]
      let d := flip H c (c r.b) (c r.a) r.d
      have step : Single H c d := ⟨_,_,r.d,Ne.symm b.ab,.inl b.d,rfl⟩
      have next := rotate b disk (mt (ok _ _ _ _ _).mpr miss)
      have mem : d ∈ d::xs := List.mem_cons_self
      have store : ∀ i, i+n ≤ 4 → Have r.rot (d::xs) (rotated i) := by
        intro i le
        cases i with
        | zero => exact ⟨d,mem,next⟩
        | succ i => exact (all i (by omega)).push.rot
      have res := ih (by omega) disk.rot (hist.push seen step) (by simp; omega) mem next store
      exact ⟨res.1,res.2.1,res.2.2.back⟩

/-- A correct component oracle determines the entire list. Locating the
matching ring offset and mode afterwards is a bounded search over the
five shifts, three modes and at most seven saved colorings. -/
theorem schedule_ok (ok : Correct H o) (disk : r.Disk H) (hc : Coloring H c)
    (h : Three (c ∘ r.atPos)) :
    let p := schedule r c
    let ys := Plan.eval o p
    Plan.cost o p ≤ 8 ∧ Saved H c ys ∧ ys.length ≤ 7 ∧ Result r ys := by
  obtain ⟨sh,ready⟩ := normalize_ok disk hc h
  have prev : ∀ i, i+4 ≤ 4 → Have (normalize r c) [c] (rotated i) := by
    intro i le
    rw [show i=0 by omega]
    exact ⟨c,List.mem_cons_self,ready⟩
  have out := play_spec 4 (by decide) ok (sh.disk disk) (.start hc) rfl List.mem_cons_self ready prev
  refine ⟨play_cost _ _ _ _ _,out.1,out.2.1,?_⟩
  have res : Result (normalize r c) (Plan.eval o (schedule r c)) := out.2.2
  generalize schedule r c = program at res ⊢
  rcases sh with eq|eq|eq|eq|eq <;> rw [eq] at res
  · exact res
  · exact res.back
  · exact res.back.back
  · exact res.back.back.back
  · exact res.back.back.back.back

/-- Constant table of all boundary assignments. -/
def allPaints : List Paint :=
  (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b =>
  (List.finRange 4).flatMap fun c =>
  (List.finRange 4).flatMap fun d =>
  (List.finRange 4).flatMap fun e =>
  [(Ring.mk a b c d e).atPos]

theorem allPaints_mem (p : Paint) : p ∈ allPaints := by
  have eq : (Ring.mk (p 0) (p 1) (p 2) (p 3) (p 4)).atPos = p := by
    funext i
    have five : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases five with rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [allPaints,List.mem_flatMap,List.mem_finRange,
    true_and,List.mem_singleton]
  exact ⟨p 0,p 1,p 2,p 3,p 4,eq.symm⟩

instance (p : Paint) : Decidable (Proper p) := by unfold Proper; infer_instance
instance (p : Paint) (m : Mode) : Decidable (Matches m p) := by
  cases m <;> rw [Matches] <;> first | infer_instance | (unfold Three; infer_instance)

def check (s : Ring V) (xs : List (V → Color)) (m : Mode) : Bool :=
  allPaints.all fun p =>
    if Proper p ∧ Matches m p then xs.any fun d => code (d ∘ s.atPos) == code p
    else true

theorem check_spec {s : Ring V} {m : Mode} : check s xs m = true ↔ Covers s xs m := by
  simp only [check,List.all_eq_true,allPaints_mem,true_implies]
  constructor
  · intro h p hp hm
    simpa only [Have,hp,hm,true_and,↓reduceIte,List.any_eq_true,beq_iff_eq] using h p
  · intro h p
    split
    · rename_i good
      simpa only [Have,List.any_eq_true,beq_iff_eq] using h p good.1 good.2
    · rfl

def choices (r : Ring V) :=
  [r,r.rot,r.rot.rot,r.rot.rot.rot,r.rot.rot.rot.rot].flatMap fun u =>
    [(u,Mode.single),(u,Mode.equal),(u,Mode.three)]

theorem mem_choices {s : Ring V} {m : Mode} : (s,m) ∈ choices r ↔ Shift r s := by
  cases m <;> simp [choices,Shift]

def select (r : Ring V) (xs : List (V → Color)) :=
  (choices r).find? fun p => check p.1 xs p.2

theorem select_ok (result : Result r xs) :
    ∃ s m, select r xs = some (s,m) ∧ Shift r s ∧ Covers s xs m := by
  unfold select
  cases h : (choices r).find? (fun p => check p.1 xs p.2) with
  | none =>
    obtain ⟨s,sh,m,cover⟩ := result
    exact False.elim (List.find?_eq_none.mp h (s,m) (mem_choices.mpr sh) (check_spec.mpr cover))
  | some a =>
    obtain ⟨s,m⟩ := a
    have h' := List.find?_some h
    change check s xs m = true at h'
    exact ⟨s,m,rfl,mem_choices.mp (List.mem_of_find?_eq_some h),check_spec.mp h'⟩

theorem determine (ok : Correct H o) (disk : r.Disk H) (hc : Coloring H c)
    (h : Three (c ∘ r.atPos)) :
    let p := schedule r c
    let ys := Plan.eval o p
    Plan.cost o p ≤ 8 ∧ Saved H c ys ∧ ys.length ≤ 7 ∧
      ∃ s m, select r ys = some (s,m) ∧ Shift r s ∧
        ∀ a, Proper a → Matches m a → ∃ d ∈ ys, ∃ f, Permutes f ∧
          Coloring H (f ∘ d) ∧ ∀ i, f (d (s.atPos i)) = a i := by
  obtain ⟨cost,hist,size,result⟩ := schedule_ok ok disk hc h
  obtain ⟨s,m,hs,sh,cover⟩ := select_ok result
  refine ⟨cost,hist,size,s,m,hs,sh,?_⟩
  intro p hp hm
  obtain ⟨d,hd,eq⟩ := cover p hp hm
  exact ⟨d,hd,align_fin p s.atPos (hist.proper _ hd)
    (same_partition hp ((sh.disk disk).proper (hist.proper d hd)) eq.symm)⟩

end DFlat.Cycles.Five
