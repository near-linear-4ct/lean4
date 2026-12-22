import DFlat.Simultaneous.Move

/-! A round of improving moves. All currently extendible patches are inserted
at each stage. Future components use the larger colored graph, even though
vertices retain their original numbers. No assumption on the levels of
rings that stop being active is used. -/

namespace DFlat.Simultaneous
open Outside

variable {α : Type} {k : Nat}

abbrev Graph (k : Nat) := Fin k → Fin k → Prop
abbrev Paint (k : Nat) := Fin k → Color

def Keep (G : Graph k) (c d : Paint k) :=
  ∀ u v, G u v → c u = d u ∧ c v = d v

theorem Keep.border {G : Graph k} {c d : Paint k} (h : Keep G c d) (r : Ring k)
    (e : r.exterior G) : r.border.map c = r.border.map d := by
  suffices ∀ (u a : Fin k) (vs : List (Fin k)), Edges G (chain a vs u) →
      (u::vs).map c = (u::vs).map d from this r.a r.a r.vs e.1
  intro u a vs
  induction vs generalizing u with
  | nil =>
    intro edges
    simp [(h u a (edges (u,a) (by simp [chain]))).1]
  | cons v vs ih =>
    intro edges
    rw [List.map_cons,List.map_cons,(h u v (edges (u,v) (by simp [chain]))).1]
    exact congrArg _ (ih v (fun z hz => edges _ (List.mem_cons_of_mem _ hz)))

/-- Uncolored interiors are isolated vertices in H xs. A path records each
insertion, the colors it has to keep, and each Kempe change on the graph
colored at that moment. Its index counts changes. -/
inductive Path (H : List α → Graph k) (r : α → Ring k) :
    Nat → List α → Paint k → List α → Paint k → Prop where
  | done {xs c} : Path H r 0 xs c xs c
  | insert {n xs ys zs c d e}
      (sub : List.Sublist ys xs)
      (ready : ∀ a ∈ xs, a ∉ ys → (r a).level 0 c)
      (keep : Keep (H xs) c d) (good : Coloring (H ys) d)
      (rest : Path H r n ys d zs e) : Path H r n xs c zs e
  | change {n xs zs c d e}
      (kempe : Kempe (H xs) c d) (good : Coloring (H xs) d)
      (rest : Path H r n xs d zs e) : Path H r (n+1) xs c zs e

variable {H : List α → Graph k} {r : α → Ring k}
    {xs ys zs : List α} {m n : Nat} {c d e : Paint k}

theorem Path.append (p : Path H r m xs c ys d) (q : Path H r n ys d zs e) :
    Path H r (m+n) xs c zs e := by
  induction p with
  | done => simpa using q
  | insert sub ready keep good _ ih => exact .insert sub ready keep good (ih q)
  | change kempe good _ ih => rw [Nat.succ_add]; exact .change kempe good (ih q)

theorem Path.sub (p : Path H r m xs c ys d) : ys.Sublist xs := by
  induction p with
  | done => exact List.Sublist.refl _
  | insert sub _ _ _ _ ih => exact ih.trans sub
  | change _ _ _ ih => exact ih

theorem Path.proper (p : Path H r m xs c ys d) (hc : Coloring (H xs) c) :
    Coloring (H ys) d := by
  induction p with
  | done => exact hc
  | insert _ _ _ hd _ ih => exact ih hd
  | change _ hd _ ih => exact ih hd

/-- These are the geometric inputs needed at the beginning of a round.
The pending list is fixed, but the hypotheses hold for all its sublists.
Readiness is tested in the coloring before insertion. -/
structure Exterior (H : List α → Graph k) (r : α → Ring k) (pending : List α) : Prop where
  disk : ∀ xs, List.Sublist xs pending → ∀ a ∈ xs, (r a).exterior (H xs)
  restore : ∀ xs ys, List.Sublist xs pending → List.Sublist ys xs →
    ∀ c, Coloring (H xs) c → (∀ a ∈ xs, a ∉ ys → (r a).level 0 c) →
    ∃ d, Keep (H xs) c d ∧ Coloring (H ys) d

theorem Exterior.restrict (hx : Exterior H r xs) (hy : ys.Sublist xs) :
    Exterior H r ys where
  disk := fun zs h => hx.disk zs (h.trans hy)
  restore := fun zs ws h => hx.restore zs ws (h.trans hy)

private theorem filter_sum (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (xs.filter fun a => !(f a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h] <;> omega

private theorem progress_count (a b x y z n l : Nat)
    (hxy : y ≤ x) (hyz : z ≤ y) (ha : a ≤ x-y+b)
    (hb : b ≤ factor * l) (hl : l ≤ factor^n * (y-z)) :
    a ≤ factor^(n+1) * (x-z) := by
  have h := Nat.le_trans hb (Nat.mul_le_mul_left factor hl)
  rw [← Nat.mul_assoc,← Nat.pow_succ'] at h
  have pos : 0 < factor^(n+1) := Nat.pow_pos (by decide)
  have hadd := Nat.mul_le_mul_right (x-y) (show 1 ≤ factor^(n+1) from pos)
  rw [Nat.one_mul] at hadd
  rw [show x-z = (x-y)+(y-z) by omega,Nat.mul_add]
  exact Nat.le_trans ha (Nat.add_le_add hadd h)

/-- A nonempty active sublist need not survive the entire round. Its members
that are inserted early count in full toward the final bound. -/
theorem round_active (n : Nat) (hx : Exterior H r xs) (hc : Coloring (H xs) c)
    (active : List α) (sub : active.Sublist xs)
    (levels : ∀ a ∈ active, (r a).level n c) :
    ∃ (ys : List α) (d : Paint k), Path H r n xs c ys d ∧
      active.length ≤ factor^n * (xs.length - ys.length) := by
  classical
  induction n generalizing xs c active with
  | zero =>
    let done := fun a => decide ((r a).level 0 c)
    let ys := xs.filter fun a => !(done a)
    have sy : ys.Sublist xs := List.filter_sublist
    have ok : ∀ a ∈ xs, a ∉ ys → (r a).level 0 c := by simp [ys,done]; grind
    obtain ⟨d,hk,hd⟩ := hx.restore xs ys (List.Sublist.refl _) sy c hc ok
    refine ⟨ys,d,.insert sy ok hk hd .done,?_⟩
    have eq : active.filter done = active := List.filter_eq_self.mpr (by
      intro a ha; exact decide_eq_true (levels a ha))
    have le := (sub.filter done).length_le
    rw [eq] at le
    have sum := filter_sum xs done
    rw [Nat.pow_zero,Nat.one_mul]
    unfold ys; omega
  | succ n ih =>
    let done := fun a => decide ((r a).level 0 c)
    let left := fun a => !(done a)
    let ys := xs.filter left
    let live := active.filter left
    have sy : ys.Sublist xs := List.filter_sublist
    have ok : ∀ a ∈ xs, a ∉ ys → (r a).level 0 c := by simp [ys,left,done]; grind
    obtain ⟨d,hk,hd⟩ := hx.restore xs ys (List.Sublist.refl _) sy c hc ok
    have sl : live.Sublist ys := sub.filter left
    have lev : ∀ a ∈ live, (r a).level (n+1) d := by
      intro a ha
      have hm := (List.mem_filter.mp ha).1
      rw [Ring.level,← hk.border _ (hx.disk _ (List.Sublist.refl _) a (sub.subset hm))]
      exact levels a hm
    obtain ⟨u,win,kempe,hu,sw,improved,hl⟩ :=
      improve_many live r (fun _ => n) hd (fun a ha => hx.disk ys sy a (sl.subset ha)) lev
    obtain ⟨zs,e,path,bound⟩ := ih (hx.restrict sy) hu win (sw.trans sl) hl
    refine ⟨zs,e,.insert sy ok hk hd (.change kempe hu path),?_⟩
    apply progress_count _ _ _ _ _ _ _ sy.length_le path.sub.length_le _ improved bound
    have h := (sub.filter done).length_le
    have ha := filter_sum active done
    have hb := filter_sum xs done
    unfold live ys left
    omega

abbrev scale := factor ^ 25

theorem round (hx : Exterior H r xs) (hc : Coloring (H xs) c)
    (cert : ∀ a ∈ xs, DReducible (r a).g 25) :
    ∃ (ys : List α) (d : Paint k), Path H r 25 xs c ys d ∧
      xs.length ≤ scale * (xs.length - ys.length) := by
  apply round_active 25 hx hc xs (List.Sublist.refl _)
  exact fun a ha => (cert a ha).start (r a).len (hx.disk _ (List.Sublist.refl _) a ha).1 hc

/-- Charge each round at least the final number of pending rings, in units
of 1/scale. This weakens geometric decay but yields a clean halving bound
without real arithmetic. -/
theorem many_rounds (t : Nat) (hx : Exterior H r xs) (hc : Coloring (H xs) c)
    (cert : ∀ a ∈ xs, DReducible (r a).g 25) :
    ∃ (ys : List α) (d : Paint k), Path H r (25*t) xs c ys d ∧
      t * ys.length ≤ scale * (xs.length - ys.length) := by
  induction t generalizing xs c with
  | zero => exact ⟨xs,c,.done,by simp⟩
  | succ t ih =>
    obtain ⟨ys,d,p,b⟩ := round hx hc cert
    obtain ⟨zs,e,q,h⟩ := ih (hx.restrict p.sub) (p.proper hc) (fun a ha => cert a (p.sub.subset ha))
    have l₁ := p.sub.length_le
    have l₂ := q.sub.length_le
    refine ⟨zs,e,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_comm]; exact p.append q
    · rw [Nat.succ_mul,show xs.length - zs.length = (ys.length-zs.length)+(xs.length-ys.length)
        by omega,Nat.mul_add]
      exact Nat.add_le_add h (Nat.le_trans (Nat.le_trans l₂ l₁) b)

theorem logarithmic (b : Nat) (small : xs.length < 2^b)
    (hx : Exterior H r xs) (hc : Coloring (H xs) c)
    (cert : ∀ a ∈ xs, DReducible (r a).g 25) :
    ∃ d, Path H r (25*scale*b) xs c [] d := by
  induction b generalizing xs c with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by simpa using small)
    subst xs; exact ⟨c,.done⟩
  | succ b ih =>
    obtain ⟨ys,d,p,h⟩ := many_rounds scale hx hc cert
    have half : ys.length ≤ xs.length - ys.length :=
      Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
    rw [Nat.pow_succ] at small
    obtain ⟨e,q⟩ := ih (xs:=ys) (by omega) (hx.restrict p.sub)
      (p.proper hc) (fun a ha => cert a (p.sub.subset ha))
    rw [Nat.mul_succ,Nat.add_comm]
    exact ⟨e,p.append q⟩

theorem finish (hx : Exterior H r xs) (hc : Coloring (H xs) c)
    (cert : ∀ a ∈ xs, DReducible (r a).g 25) :
    ∃ d, Path H r (25*scale*(xs.length.log2 + 1)) xs c [] d ∧ Coloring (H []) d := by
  obtain ⟨d,p⟩ := logarithmic _ (Nat.lt_log2_self) hx hc cert
  exact ⟨d,p,p.proper hc⟩

end DFlat.Simultaneous

