import DFlat.Plane.CutSideAtlas
import DFlat.Plane.Restrict

/-! Simultaneous contraction of a matching. Each triangular face loses
at most one dart. Thus the new face permutation requires at most two
reads of the old permutation, including when many vertices are merged.
All parallel edges are retained until the final simplification pass. -/
namespace DFlat.Plane.Rotation.Bulk
open Cut Outside
variable {n e f m k : Nat} {G : Rotation n e f}

def kept (kill : Fin e → Bool) := (List.finRange e).filter (fun i => !(kill i))

@[simp] theorem mem_kept {kill : Fin e → Bool} {i : Fin e} :
    i ∈ kept kill ↔ ¬kill i = true := by simp [kept]

structure Matching (G : Rotation n e f) (kill : Fin e → Bool) : Prop where
  tri : G.Triangulated
  unique : ∀ {x y : Dart e}, kill x.1 = true → kill y.1 = true →
    G.tail x = G.tail y → x = y

theorem Matching.after {kill : Fin e → Bool} (t : Matching G kill) {x : Dart e}
    (h : kill x.1 = true) : ¬kill (G.step x).1 = true := by
  intro next
  have eq : G.step x = rev x := t.unique next (y:=rev x) h (G.follows x)
  apply t.tri.noLoop (G.step (G.step x))
  rw [G.follows,eq,rev_rev]
  have h := G.follows (G.step (G.step x))
  rw [t.tri.tri,eq] at h
  exact h

def skip (G : Rotation n e f) (kill : Fin e → Bool) (x : Dart e) := if kill x.1 = true then G.step x else x

variable {kill : Fin e → Bool} (w : Index (kept kill) m)
def step (G : Rotation n e f) {kill : Fin e → Bool} (w : Index (kept kill) m) (x : Dart m) :=
  code w (skip G kill (G.step (Cut.arc w x)))

theorem survives (t : Matching G kill) (x : Dart e) : (skip G kill x).1 ∈ kept kill := by
  rw [mem_kept]
  unfold skip
  split
  · next h => exact t.after (x:=x) h
  · assumption

theorem step_read (t : Matching G kill) (x : Dart m) :
    Cut.arc w (step G (kill:=kill) w x) = skip G kill (G.step (Cut.arc w x)) :=
  arc_code w _ (survives t _)

theorem periods (t : Matching G kill) (x : Dart m) :
    let p := step G (kill:=kill) w
    p (p x) = x ∨ p (p (p x)) = x := by
  have safe : ¬kill (Cut.arc w x).1 = true := mem_kept.mp (arc_valid w x)
  have done : skip G kill (Cut.arc w x) = Cut.arc w x := ite_eq_right safe
  dsimp only
  by_cases y : kill (G.step (Cut.arc w x)).1 = true
  · have h : skip G kill (G.step (Cut.arc w x)) = G.step (G.step (Cut.arc w x)) := ite_eq_left y
    left
    apply arc_inj w
    rw [step_read w t,step_read w t,h,t.tri.tri,done]
  have h : skip G kill (G.step (Cut.arc w x)) = G.step (Cut.arc w x) := ite_eq_right y
  by_cases z : kill (G.step (G.step (Cut.arc w x))).1 = true
  · have r : skip G kill (G.step (G.step (Cut.arc w x))) = Cut.arc w x := (ite_eq_left z).trans (t.tri.tri _)
    left
    apply arc_inj w
    rw [step_read w t,step_read w t,h,r]
  have r : skip G kill (G.step (G.step (Cut.arc w x))) = G.step (G.step (Cut.arc w x)) := ite_eq_right z
  right
  apply arc_inj w
  rw [step_read w t,step_read w t,step_read w t,h,r,t.tri.tri,done]

theorem face_walk (t : Matching G kill) {x y : Dart m} (eq : G.face (Cut.arc w x) = G.face (Cut.arc w y)) :
    Orbit (step G (kill:=kill) w) x y := by
  have h (u : Dart e) (r : Orbit G.step (Cut.arc w x) u) :
      Orbit (step G (kill:=kill) w) x (code w (skip G kill u)) := by
    induction r with
    | refl =>
      rw [show skip G kill (Cut.arc w x) = Cut.arc w x from ite_eq_right (mem_kept.mp (arc_valid w x)),code_arc]
      exact .refl
    | @next u _ ih =>
      by_cases d : kill u.1 = true
      · rw [show skip G kill u = G.step u from ite_eq_left d] at ih
        rw [show skip G kill (G.step u) = G.step u from ite_eq_right (t.after (x:=u) d)]
        exact ih
      · rw [show skip G kill u = u from ite_eq_right d] at ih
        have p := ih.next
        unfold step at p
        rw [arc_code w u (mem_kept.mpr d)] at p
        exact p
  have r := h _ (G.faceCycle _ _ eq)
  rw [show skip G kill (Cut.arc w y) = Cut.arc w y from ite_eq_right (mem_kept.mp (arc_valid w y)),code_arc] at r
  exact r

abbrev spins (G : Rotation n e f) {kill : Fin e → Bool} (w : Index (kept kill) m) :=
  fun x => step G (kill:=kill) w (rev x)

theorem spin_real (x : Dart m) {u : Dart e} (eq : Cut.arc w x = u)
    (keep : ¬kill (G.step (rev u)).1 = true) :
    spins G (kill:=kill) w x = code w (G.step (rev u)) := by
  unfold spins step
  rw [arc_rev,eq]
  exact congrArg (code w) (ite_eq_right keep)

theorem spin_path (t : Matching G kill) {b : Dart e} (keptB : ¬kill b.1 = true)
    {d : Dart e} (eq : kill d.1 = true) (same : G.tail d = G.tail b) :
    Orbit (spins G (kill:=kill) w) (code w (G.step (rev d))) (code w b) := by
  have visit (u) (r : Orbit (fun z => G.step (rev z)) d u) :
      G.tail d = G.tail u ∧ (¬kill u.1 = true →
        Orbit (spins G (kill:=kill) w) (code w (G.step (rev d))) (code w u)) := by
    induction r with
    | refl => exact ⟨rfl,fun h => False.elim (h eq)⟩
    | @next u _ ih =>
      refine ⟨by rw [G.follows,rev_rev]; exact ih.1,?_⟩
      intro near
      by_cases h : kill u.1 = true
      · have sameUD := t.unique (x:=u) (y:=d) h eq ih.1.symm
        rw [sameUD]
        exact .refl
      · have r := (ih.2 h).next
        rw [spin_real w _ (arc_code w _ (mem_kept.mpr h)) near] at r
        exact r
  exact (visit _ (G.rotation _ _ same)).2 keptB

theorem spin_jump (t : Matching G kill) {x : Dart m}
    {d : Dart e} (eq : kill d.1 = true) (fromD : G.tail (Cut.arc w x) = G.tail d) :
    Orbit (spins G (kill:=kill) w) x (code w (G.step d)) := by
  let src := Cut.arc w x
  have travel (u) (r : Orbit (fun z => G.step (rev z)) src u) :
      G.tail u = G.tail d ∧
      (Orbit (spins G (kill:=kill) w) x (code w (G.step d)) ∨
        ¬kill u.1 = true ∧ Orbit (spins G (kill:=kill) w) x (code w u)) := by
    induction r with
    | refl =>
      refine ⟨fromD,.inr ⟨mem_kept.mp (arc_valid w x),?_⟩⟩
      unfold src;rw [code_arc]
      exact .refl
    | @next u _ ih =>
      have same : G.tail (G.step (rev u)) = G.tail d := by rw [G.follows,rev_rev];exact ih.1
      refine ⟨same,?_⟩
      rcases ih.2 with done|⟨ku,o⟩
      · exact .inl done
      have hop := o.next
      by_cases h : kill (G.step (rev u)).1 = true
      · have p := t.unique (x:=G.step (rev u)) (y:=d) h eq same
        left
        unfold spins step at hop
        rw [arc_rev,arc_code w u (mem_kept.mpr ku)] at hop
        change Orbit _ _ (code w (skip G kill (G.step (rev u)))) at hop
        rw [p,show skip G kill d = G.step d from ite_eq_left eq] at hop
        exact hop
      · rw [spin_real w _ (arc_code w _ (mem_kept.mpr ku)) h] at hop
        exact .inr ⟨h,hop⟩
  exact (travel _ (G.rotation _ _ fromD)).2.resolve_right fun p => p.1 eq

theorem spin_change (t : Matching G kill) {x y : Dart m}
    {d : Dart e} (eq : kill d.1 = true) (fromD : G.tail (Cut.arc w x) = G.tail d)
    (toD : G.tail (Cut.arc w y) = G.head d) :
    Orbit (spins G (kill:=kill) w) x y := by
  have go := spin_jump w t eq fromD
  have last := spin_path w t (mem_kept.mp (arc_valid w y)) (d:=rev d) eq toD.symm
  rw [rev_rev,code_arc] at last
  exact go.follow last

theorem spin_same (t : Matching G kill) {x y : Dart m}
    (eq : G.tail (Cut.arc w x) = G.tail (Cut.arc w y)) :
    Orbit (spins G (kill:=kill) w) x y := by
  by_cases p : ∃ d : Dart e, kill d.1 = true ∧ G.tail (Cut.arc w x) = G.tail d
  · obtain ⟨d,u,v⟩ := p
    have b := spin_jump w t u v
    have h : (G.step d).1 ∈ kept kill := mem_kept.mpr (t.after (x:=d) u)
    apply b.follow
    apply spin_change w t (d:=rev d) u
    · rw [arc_code w _ h,G.follows]
    · rw [head,rev_rev,← eq,v]
  have path (z) (o : Orbit (fun d => G.step (rev d)) (Cut.arc w x) z) :
      G.tail (Cut.arc w x) = G.tail z ∧ Orbit (spins G (kill:=kill) w) x (code w z) := by
    induction o with
    | refl => rw [code_arc]; exact ⟨rfl,.refl⟩
    | @next z _ ih =>
      have ne : ¬kill z.1 = true := fun h => p ⟨z,h,ih.1⟩
      have same : G.tail (Cut.arc w x) = G.tail (G.step (rev z)) := by
        rw [G.follows,rev_rev];exact ih.1
      have r := ih.2.next
      have ok : ¬kill (G.step (rev z)).1 = true := fun h => p ⟨_,h,same⟩
      rw [spin_real w _ (arc_code w _ (mem_kept.mpr ne)) ok] at r
      exact ⟨same,r⟩
  have r := (path _ (G.rotation _ _ eq)).2
  rw [code_arc] at r
  exact r


structure Labels (G : Rotation n e f) (kill : Fin e → Bool) (k : Nat) where
  key : Fin (n+1) → Fin (k+1)
  onto : ∀ i, ∃ x, key x = i
  identify : ∀ d : Dart e, kill d.1 = true → key (G.tail d) = key (G.head d)
  fibers : ∀ x y, key x = key y → x = y ∨
    ∃ d : Dart e, kill d.1 = true ∧ G.tail d = x ∧ G.head d = y

variable (v : Labels G kill k)
def tails (d : Dart m) := v.key (G.tail (Cut.arc w d))

theorem follows (t : Matching G kill) (x : Dart m) :
    v.key (G.tail (Cut.arc w (step G w x))) = v.key (G.tail (Cut.arc w (rev x))) := by
  rw [step_read w t]
  change _ = v.key (G.tail (rev (Cut.arc w x)))
  rw [← G.follows]
  unfold skip
  split
  next eq => rw [G.follows];exact (v.identify _ eq).symm
  · rfl

theorem walks (t : Matching G kill) (x y : Dart m)
    (h : tails w v x = tails w v y) :
    Orbit (spins G w) x y := by
  rcases v.fibers _ _ h with eq|⟨d,p,u,z⟩
  · exact spin_same w t eq
  · exact spin_change w t (d:=d) p u.symm z.symm

theorem along {d : Dart e} (h : ¬kill d.1 = true) :
    adj (tails w v) (v.key (G.tail d)) (v.key (G.head d)) :=
  ⟨code w d,by rw [tails,arc_code w _ (mem_kept.mpr h)],
    by rw [tails,arc_rev,arc_code w _ (mem_kept.mpr h)];rfl⟩

theorem connected : Connected (adj (tails w v)) (fun _ => True) := by
  have lift {x y} (p : Inside G.H (fun _ => True) x y) :
      Inside (adj (tails w v)) (fun _ => True) (v.key x) (v.key y) := by
    induction p with
    | stay => exact .stay trivial
    | edge h _ _ =>
      obtain ⟨d,rfl,rfl⟩ := h
      by_cases eq : kill d.1 = true
      · rw [v.identify d eq]
        exact .stay trivial
      exact .edge (along w v (d:=d) eq) trivial trivial
    | rev _ ih => exact ih.rev
    | trans _ _ h u => exact h.trans u
  intro i j _ _
  obtain ⟨x,rfl⟩ := v.onto i
  obtain ⟨y,rfl⟩ := v.onto j
  exact lift (G.connected _ _ trivial trivial)

theorem six (t : Matching G kill) (x : Dart m) :
    let p := step G w
    p (p (p (p (p (p x))))) = x := by
  dsimp only
  rcases periods w t x with h|h <;> simp only [h]

def result (t : Matching G kill) : Rotation k m f where
  tail := tails w v
  face d := G.face (Cut.arc w d)
  step := step G w
  injective := by
    intro x y eq
    let p := step G w
    exact (six w t x).symm.trans ((congrArg (fun z => p (p (p (p (p z))))) eq).trans (six w t y))
  surjective := by
    intro x
    let p := step G w
    exact ⟨p (p (p (p (p x)))),six w t x⟩
  follows := follows w v t
  stays x := by
    rw [step_read w t]
    unfold skip
    split <;> simp only [G.stays]
  rotation := walks w v t
  faceCycle _ _ := face_walk w t
  hasFace := by
    intro i
    obtain ⟨d,rfl⟩ := G.hasFace i
    refine ⟨code w (skip G kill d),?_⟩
    rw [arc_code w _ (survives t _)]
    unfold skip
    split <;> simp only [G.stays]
  connected := connected w v


end DFlat.Plane.Rotation.Bulk
