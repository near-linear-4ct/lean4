import DFlat.Plane.CycleSides

/-! An arbitrary label constant across non-cycle edges on one side
has a single value there. We use just the rotation at a cycle vertex
to rule out a single change of color around that vertex. -/

namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
  {s : G.Sides ds} {a b : Dart e}

private theorem single_cross (L : Bits (f+1)) (a : Dart e)
    (one : ∀ d, G.tail d = G.tail a → L (G.face d) ≠ L (G.face (rev d)) → d = a) :
    L (G.face a) = L (G.face (rev a)) := by
  have orbit := G.rotation (G.step (rev a)) a (by simp [G.follows])
  suffices ∀ d, Orbit (fun x => G.step (rev x)) (G.step (rev a)) d →
      G.tail d = G.tail a ∧ L (G.face d) = L (G.face (rev a)) from (this a orbit).2
  intro d p
  induction p with
  | refl => simp [G.follows,G.stays]
  | @next d _ ih =>
    refine ⟨by simp [G.follows,ih.1],?_⟩
    rw [G.stays]
    by_cases e : L (G.face d) = L (G.face (rev d))
    · exact e.symm.trans ih.2
    · rw [one _ ih.1 e]

private theorem jump_corner (c : G.Cycle ds) (L : Bits (f+1))
    (sub : ∀ d, L (G.face d) ≠ L (G.face (rev d)) → d ∈ ds ∨ rev d ∈ ds)
    (ha : a ∈ ds) (hb : b ∈ ds) (join : G.head a = G.tail b) :
    L (G.face a) = L (G.face (rev a)) ↔ L (G.face b) = L (G.face (rev b)) := by
  have cases (d) (h : G.tail d = G.tail b) (ne : L (G.face d) ≠ L (G.face (rev d))) :
      d = b ∨ d = rev a := by
    rcases sub d ne with m|m
    · exact .inl (inj_map c.simple m hb h)
    · have heads := c.head_perm.nodup_iff.mpr c.simple
      have eq := inj_map heads m ha (by rw [head,rev_rev,h,join])
      exact .inr (by rw [← eq,rev_rev])
  constructor
  · intro eq
    apply single_cross
    intro d h ne
    exact (cases d h ne).resolve_right (by intro e; rw [e,rev_rev] at ne; exact ne eq.symm)
  · intro eq
    have h : L (G.face (rev a)) = L (G.face (rev (rev a))) := by
      apply single_cross
      intro d t ne
      exact (cases d (t.trans join) ne).resolve_left (by intro e; rw [e] at ne; exact ne eq)
    rw [rev_rev] at h
    exact h.symm

private theorem jump_cycle (c : G.Cycle ds) (L : Bits (f+1))
    (sub : ∀ d, L (G.face d) ≠ L (G.face (rev d)) → d ∈ ds ∨ rev d ∈ ds)
    (ha : a ∈ ds) (hb : b ∈ ds) :
    L (G.face a) = L (G.face (rev a)) ↔ L (G.face b) = L (G.face (rev b)) := by
  let J := fun d => L (G.face d) = L (G.face (rev d))
  have path {u v : Fin (n+1)} (xs : List (Dart e)) (p : G.Walk u xs v) (inc : xs ⊆ ds) :
      ∀ r ∈ xs, ∀ t ∈ xs, J r ↔ J t := by
    induction xs generalizing u with
    | nil => simp
    | cons x xs ih =>
      have eqs : ∀ t ∈ x::xs, J x ↔ J t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact Iff.rfl
        cases xs with
        | nil => contradiction
        | cons y ys =>
          rw [Walk] at p
          have ymem : y ∈ y::ys := .head _
          have join : G.head x = G.tail y := (show G.tail y = G.head x from p.2.1).symm
          exact (jump_corner c L sub (inc (.head _)) (inc (.tail _ ymem)) join).trans
            (ih p.2 (fun _ m => inc (.tail _ m)) y ymem t h)
      exact fun r hr t ht => (eqs r hr).symm.trans (eqs t ht)
  obtain ⟨_,p⟩ := c.closed
  exact path ds p (List.Subset.refl _) a ha b hb

private theorem dual_constant (L : Bits (f+1))
    (e : ∀ d, L (G.face d) = L (G.face (rev d))) (i j : Fin (f+1)) : L i = L j := by
  obtain ⟨a,rfl⟩ := G.hasFace i
  obtain ⟨b,rfl⟩ := G.hasFace j
  exact G.propagate (g := fun d => L (G.face d)) (A := fun _ => True)
    (fun d _ => e d) (fun d _ => by rw [G.stays]; exact e d)
    (G.connected _ _ trivial trivial) a b rfl rfl

theorem Sides.constant (ex : s.Exact) (c : G.Cycle ds) (q : Bool) (y : Bits (f+1))
    (hy : ∀ d, s.faceColor (G.face d) ≠ q → s.faceColor (G.face (rev d)) ≠ q →
      y (G.face d) = y (G.face (rev d)))
    {i j : Fin (f+1)} (hi : s.faceColor i ≠ q) (hj : s.faceColor j ≠ q) :
    y i = y j := by
  let L := fun t => if s.faceColor t = q then false else y t
  have sub : ∀ d, L (G.face d) ≠ L (G.face (rev d)) → d ∈ ds ∨ rev d ∈ ds := by
    intro d ne
    apply (ex d).mp
    intro eq
    apply ne
    unfold L
    by_cases h : s.faceColor (G.face d) = q
    · rw [ite_eq_left h,ite_eq_left (eq.symm.trans h)]
    · have k : s.faceColor (G.face (rev d)) ≠ q := fun m => h (eq.trans m)
      rw [ite_eq_right h,ite_eq_right k,hy d h k]
  by_cases all : ∀ d, L (G.face d) = L (G.face (rev d))
  · simpa [L,hi,hj] using dual_constant L all i j
  obtain ⟨a,ne⟩ := Classical.not_forall.mp all
  have jump : ∀ d ∈ ds, L (G.face d) ≠ L (G.face (rev d)) := by
    intro d hd eq
    apply ne
    rcases sub a ne with m|m
    · exact (jump_cycle c L sub hd m).mp eq
    · have h := (jump_cycle c L sub hd m).mp eq
      rw [rev_rev] at h
      exact h.symm
  let K := fun t => L t ^^ s.faceColor t
  have fixed : ∀ d, K (G.face d) = K (G.face (rev d)) := by
    intro d
    have iff : L (G.face d) ≠ L (G.face (rev d)) ↔
        s.faceColor (G.face d) ≠ s.faceColor (G.face (rev d)) := by
      rw [ex d]
      constructor
      · exact sub d
      · rintro (m|m)
        · exact jump d m
        · have h := jump _ m
          rw [rev_rev] at h
          exact Ne.symm h
    exact (show ∀ a b c d : Bool, (a ≠ b ↔ c ≠ d) → (a ^^ c) = (b ^^ d) by decide) _ _ _ _ iff
  have eq := dual_constant K fixed i j
  have col : s.faceColor i = s.faceColor j :=
    (show ∀ a b q : Bool, a ≠ q → b ≠ q → a = b by decide) _ _ _ hi hj
  unfold K L at eq
  rw [ite_eq_right hi,ite_eq_right hj,col] at eq
  exact Bool.xor_left_inj.mp eq

end DFlat.Plane.Rotation
