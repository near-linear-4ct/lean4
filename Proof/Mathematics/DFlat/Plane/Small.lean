import DFlat.Level

/-! The two one-vertex configurations outside the published 8,200.
The degree-four argument uses just one bicolored component. -/
namespace DFlat.Plane.Small
open Outside

def triangle : Trace.Patch :=
  ⟨3,1,[(0,1),(1,2),(2,0),(0,3),(1,3),(2,3)]⟩

def square : Trace.Patch :=
  ⟨4,1,[(0,1),(1,2),(2,3),(3,0),(0,4),(1,4),(2,4),(3,4)]⟩

variable {k : Nat} {H : Fin k → Fin k → Prop} {c : Fin k → Color}

private theorem missing (x y z : Color) : ∃ t : Color, x ≠ t ∧ y ≠ t ∧ z ≠ t := by
  decide +revert

theorem skip (H : Fin k → Fin k → Prop) (c : Fin k → Color) : Kempe H c c :=
  ⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,fun _ => rfl⟩

private theorem join_pair (hc : Coloring H c) {a b}
    (pair : delta (c a) (c b) = 1) (sep : ¬ Same H c a b) :
    ∃ d, Kempe H c d ∧ Coloring H d ∧ d a = d b := by
  classical
  let take : Fin k → Bool := fun u => decide (Same H c a u)
  have syn : Sync H c take := by
    intro u v e eq
    have h : Same H c u v := .edge e eq
    exact decide_eq_decide.mpr ⟨fun p => p.trans h,fun p => p.trans h.rev⟩
  have flip : ∀ x y, flipOne x = y ↔ delta x y = 1 := by decide
  refine ⟨switched c take,⟨flipOne,take,by decide,by decide,?_,fun _ => rfl⟩,
    switched_proper hc syn,?_⟩
  · exact fun u v e h => syn u v e ((flip _ _).mp h)
  · simp [switched,take,sep,Same.stay,(flip _ _).mpr pair]

private theorem one_move {a b d e : Fin k} (hc : Coloring H c)
    (hd : DiskOrder H (chain a [b,d,e] a))
    (ad : delta (c a) (c d) = 1) (be : delta (c b) (c e) = 1) (ab : side (c a) ≠ side (c b)) :
    ∃ z, Kempe H c z ∧ Coloring H z ∧ (z a = z d ∨ z b = z e) := by
  by_cases ha : Same H c a d
  · have hb : ¬ Same H c b e := by
      intro hb
      have dis : ∀ v, Same H c b v → Same H c a v → False := by
        intro v h1 h2
        have sideeq := (h2.trans h1.rev).side_eq_of
        exact ab sideeq
      exact hd _ _ (Same.connected H c b) (Same.connected H c a) dis
        (a,b) (b,d) (d,e) (e,a) (List.Sublist.refl _) .stay ha hb .stay
    obtain ⟨z,hz,hc',eq⟩ := join_pair hc be hb
    exact ⟨z,hz,hc',Or.inr eq⟩
  · obtain ⟨z,hz,hc',eq⟩ := join_pair hc ad ha
    exact ⟨z,hz,hc',Or.inl eq⟩

private theorem match_diagonals (x y z t : Color)
    (h : ¬ ∃ w : Color, x ≠ w ∧ y ≠ w ∧ z ≠ w ∧ t ≠ w) :
    ∃ i : Fin 3,
      let f := fun x : Color => relabel (V := Color) id i.val x
      delta (f x) (f z) = 1 ∧ delta (f y) (f t) = 1 ∧ side (f x) ≠ side (f y) := by
  decide +kernel +revert

private theorem square_move {a b d e : Fin k} (hc : Coloring H c)
    (hd : DiskOrder H (chain a [b,d,e] a)) :
    ∃ z, Kempe H c z ∧ Coloring H z ∧ ∃ w, z a ≠ w ∧ z b ≠ w ∧ z d ≠ w ∧ z e ≠ w := by
  by_cases hm : ∃ w : Color, c a ≠ w ∧ c b ≠ w ∧ c d ≠ w ∧ c e ≠ w
  · exact ⟨c,skip H c,hc,hm⟩
  obtain ⟨i,h⟩ := match_diagonals _ _ _ _ hm
  let g := relabel (V := Color) id i.val
  obtain ⟨f,fp,eq⟩ := relabel_map i.val (id : Color → Color)
  have gp : Permutes g := by simpa [g,eq]
  have hg : Coloring H (g ∘ c) := fun _ _ e ht => hc _ _ e (gp.inj ht)
  obtain ⟨z,hz,hc',hz'⟩ := one_move hg hd h.1 h.2.1 h.2.2
  obtain ⟨inv,left,right⟩ := gp
  have ip : Permutes inv := ⟨g,right,left⟩
  have mv : Kempe H c (inv ∘ z) := by
    apply pullback (f := g) ⟨inv,left,right⟩
    simpa [Function.comp_def,right] using hz
  let y := inv ∘ z
  refine ⟨y,mv,fun u v edge eq => hc' u v edge (ip.inj eq),?_⟩
  rcases hz' with he|he
  · obtain ⟨w,h1,h2,h3⟩ := missing (y a) (y b) (y e)
    exact ⟨w,h1,h2,(show y a = y d from congrArg inv he) ▸ h1,h3⟩
  · obtain ⟨w,h1,h2,h3⟩ := missing (y a) (y b) (y d)
    exact ⟨w,h1,h2,h3,(show y b = y e from congrArg inv he) ▸ h2⟩

private theorem triangle_ext {a b d : Fin k}
    (h : Edges H (chain a [b,d] a)) (hc : Coloring H c) : Extends triangle [a,b,d] c := by
  obtain ⟨t,h1,h2,h3⟩ := missing (c a) (c b) (c d)
  let paint : Nat → Color := fun i => match i with
    | 0 => c a | 1 => c b | 2 => c d | _ => t
  refine ⟨paint,?_,?_⟩
  · intro i v e
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp e
    subst v
    match i with
    | 0 | 1 | 2 => rfl
    | i+3 => simp at hi; omega
  · intro edge he
    have ab := hc a b (h (a,b) (by simp [chain]))
    have bd := hc b d (h (b,d) (by simp [chain]))
    have da := hc d a (h (d,a) (by simp [chain]))
    simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem square_ext {a b d e : Fin k} (h : Edges H (chain a [b,d,e] a))
    (hc : Coloring H c) (hm : ∃ t, c a ≠ t ∧ c b ≠ t ∧ c d ≠ t ∧ c e ≠ t) :
    Extends square [a,b,d,e] c := by
  obtain ⟨t,h1,h2,h3,h4⟩ := hm
  let paint : Nat → Color := fun i => match i with
    | 0 => c a | 1 => c b | 2 => c d | 3 => c e | _ => t
  refine ⟨paint,?_,?_⟩
  · intro i v eq
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp eq
    subst v
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i+4 => simp at hi; omega
  · intro edge he
    have ab := hc a b (h (a,b) (by simp [chain]))
    have bd := hc b d (h (b,d) (by simp [chain]))
    have de := hc d e (h (d,e) (by simp [chain]))
    have ea := hc e a (h (e,a) (by simp [chain]))
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/-- Lemma 2.1, the degree-three vertex. -/
theorem degree_three : FaceReducible triangle 0 := by
  intro n H a vs len face c hc
  obtain _|⟨b,_|⟨d,_|⟨_,_⟩⟩⟩ := vs <;> simp [triangle] at len
  exact ⟨c,rfl,hc,triangle_ext face.properties.1 hc⟩

/-- Lemma 2.1, the degree-four vertex. -/
theorem degree_four : FaceReducible square 1 := by
  intro n H a vs len face c hc
  obtain _|⟨b,_|⟨d,_|⟨e,_|⟨_,_⟩⟩⟩⟩ := vs <;> simp [square] at len
  obtain ⟨edges,hd⟩ := face.properties
  obtain ⟨z,hz,hc',hm⟩ := square_move hc hd
  exact ⟨z,⟨z,hz,hc',rfl⟩,hc',square_ext edges hc' hm⟩

/-- Lemma 2.1 in the recursive, exterior-independent sense of §2. -/
theorem triangle_level : DReducible triangle 0 := by
  intro x xs len he
  obtain _|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩ := xs <;> simp [triangle] at len
  exact triangle_ext (H := (· ≠ ·)) (c := id) he (fun _ _ h => h)

theorem square_level : DReducible square 1 := by
  intro x xs len _
  rw [Extendible]
  right
  intro k H a vs c he hd hc eq
  have l := congrArg List.length eq
  rw [List.length_map, len] at l
  obtain _|⟨b,_|⟨d,_|⟨e,_|⟨_,_⟩⟩⟩⟩ := vs <;> simp [square] at l
  obtain ⟨z,hz,hc',hm⟩ := square_move hc hd
  exact ⟨z,hz,hc',extends_map_iff.mpr (square_ext he hc' hm)⟩

end DFlat.Plane.Small
