import DFlat.Plane.Diagonal
import DFlat.Plane.Mirror
import DFlat.Plane.Separation

/-! An ear of a face whose boundary may repeat vertices. The two
possible windows use only the next four corners. -/
namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {a b c d : Dart e}

/-- Append consecutive portions of a face traversal. -/
theorem Along.extend {l r} (p : G.Along a l b) (q : G.Along b r c) :
    G.Along a (l++r) c := by
  induction l generalizing a with
  | nil => exact (show a=b from p).symm ▸ q
  | cons z l ih => exact ⟨p.1,ih p.2⟩

private theorem truncate {l r} (p : G.Along a (l++c::r) b) :
    G.Along a (l++[c]) c := by
  induction l generalizing a with
  | nil => exact ⟨p.1,rfl⟩
  | cons z l ih => exact ⟨p.1,ih p.2⟩

private theorem to_face (p : Orbit G.step a b) :
    ∃ l, (a::l).Nodup ∧ G.Along a l b := by
  induction p with
  | refl => exact ⟨[],by simp,rfl⟩
  | @next b _ ih =>
    obtain ⟨l,nd,w⟩ := ih
    by_cases h : G.step b ∈ a::l
    · rcases List.mem_cons.mp h with h|h
      · exact ⟨[],by simp,h.symm⟩
      · obtain ⟨u,v,rfl⟩ := List.append_of_mem h
        have d : ((a::u) ++ G.step b::v).Nodup := nd
        have z := List.nodup_append.mp d
        refine ⟨_,?_,truncate w⟩
        change ((a::u)++[G.step b]).Nodup
        rw [List.nodup_append]
        exact ⟨z.1,by simp,fun x m y p => z.2.2 _ m _
          (by rw [List.mem_singleton.mp p];exact List.mem_cons_self)⟩
    · refine ⟨l++[G.step b],?_,w.extend (show G.Along b [G.step b] (G.step b) from ⟨rfl,rfl⟩)⟩
      change ((a::l)++[G.step b]).Nodup
      rw [List.nodup_append]
      exact ⟨nd,by simp,fun x m y p eq => h ((eq.trans (List.mem_singleton.mp p)) ▸ m)⟩

theorem face_from (G : Rotation n e f) (a) : ∃ l, G.Face (a::l) := by
  obtain ⟨b,hb⟩ := G.surjective a
  have hf : G.face a = G.face b := hb ▸ G.stays b
  obtain ⟨l,nd,p⟩ := to_face (G.faceCycle _ _ hf)
  exact ⟨l,nd,a,l,rfl,p.extend (show G.Along b [a] a from ⟨hb,rfl⟩)⟩

private theorem fixes (p : G.step (rev a) = a) {b} (e : G.tail b = G.tail a) : b=a := by
  have path := G.rotation a b e.symm
  clear e
  induction path with
  | refl => rfl
  | next _ ih => rw [ih,p]

private theorem only_two (p : G.step (rev a) = a) (q : G.step a = rev a)
    (x) : x = G.tail a ∨ x = G.head a := by
  let A := fun y => y = G.tail a ∨ y = G.head a
  have edge {u v} (h : G.H u v) (m : A u) : A v := by
    obtain ⟨d,rfl,rfl⟩ := h
    rcases m with h|h
    · exact .inr (by rw [fixes p h])
    · have r : G.step (rev (rev a)) = rev a := by rwa [rev_rev]
      exact .inl (by rw [fixes r h,rev_rev])
  have path {u v} (h : Inside G.H (fun _ => True) u v) : A u ↔ A v := by
    induction h with
    | stay => rfl
    | edge h =>
      refine ⟨edge h,edge ?_⟩
      obtain ⟨d,rfl,rfl⟩ := h
      exact ⟨rev d,rfl,by simp⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  exact (path (G.connected _ x trivial trivial)).mp (.inl rfl)

theorem Simple.not_two (h : G.Simple) (ord : 3 ≤ n+1) (a : Dart e) :
    G.step (G.step a) ≠ a := by
  intro eq
  have s : G.step a = rev a := h.unique _ _ (G.follows _) (by
    rw [head,head,rev_rev,← G.follows,eq])
  have f : G.step (rev a) = a := by rwa [← s]
  have distinct := only_two f s
  have zero := distinct ⟨0,by omega⟩
  have one := distinct ⟨1,by omega⟩
  have two := distinct ⟨2,by omega⟩
  simp only [Fin.ext_iff] at zero one two
  omega

theorem Simple.starts {a} (h : G.Simple) (ord : 3 ≤ n+1)
    (long : G.step (G.step (G.step a)) ≠ a) :
    ∃ rest, G.Face (a :: G.step a :: G.step (G.step a) :: G.step (G.step (G.step a)) :: rest) := by
  obtain ⟨l,nd,b,tail,eq,walk⟩ := G.face_from a
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  cases l with
  | nil => exact False.elim (h.noLoop a (by
      have e : G.step a = a := walk.1
      rw [head,← G.follows,e]))
  | cons b l =>
    have s : G.step a = b := walk.1
    subst b
    cases l with
    | nil => exact False.elim (h.not_two ord a walk.2.1)
    | cons c l =>
      have s : G.step (G.step a) = c := walk.2.1
      subst c
      cases l with
      | nil => exact False.elim (long walk.2.2.1)
      | cons d l =>
        have s : G.step (G.step (G.step a)) = d := walk.2.2.1
        subst d
        exact ⟨l,nd,a,_,rfl,walk⟩

private theorem connected_pair {u v : Fin (n+1)} (e : u = v ∨ G.H u v) :
    Connected G.H (fun x => x=u ∨ x=v) := by
  have path : Inside G.H (fun x => x=u ∨ x=v) u v := by
    rcases e with rfl|e
    · exact .stay (.inl rfl)
    · exact .edge e (.inl rfl) (.inr rfl)
  rintro x y (rfl|rfl) (rfl|rfl)
  · exact .stay (.inl rfl)
  · exact path
  · exact path.rev
  · exact .stay (.inr rfl)

theorem window (h : G.Simple) (s : G.Spherical) {l}
    (fa : G.Face (a::b::c::d::l)) (ab : G.step a = b) (bc : G.step b = c)
    (cd : G.step c = d) (ends : G.head a ≠ G.head d) :
    (G.head a ≠ G.head c ∧ ¬G.H (G.head a) (G.head c)) ∨
    (G.head b ≠ G.head d ∧ ¬G.H (G.head b) (G.head d)) := by
  have e₁ : G.head a ≠ G.head b := by rw [head,← G.follows,ab];exact h.noLoop _
  have e₂ : G.head b ≠ G.head c := by rw [head,← G.follows,bc];exact h.noLoop _
  have e₃ : G.head c ≠ G.head d := by rw [head,← G.follows,cd];exact h.noLoop _
  have choice (x y : Fin (n+1)) :
      (x ≠ y ∧ ¬G.H x y) ∨ (x = y ∨ G.H x y) := by
    by_cases edge : G.H x y
    · exact .inr (.inr edge)
    by_cases eq : x=y
    · exact .inr (.inl eq)
    · exact .inl ⟨eq,edge⟩
  rcases choice (G.head a) (G.head c) with p|p
  · exact .inl p
  rcases choice (G.head b) (G.head d) with q|q
  · exact .inr q
  have inc : [a,b,c,d].Sublist (a::b::c::d::l) :=
    .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
  exact False.elim (face_separates s fa (connected_pair p) (connected_pair q)
    (by intro x m k; grind) inc (.inl rfl) (.inl rfl) (.inr rfl) (.inr rfl))

theorem Simple.diagonal (h : G.Simple) (s : G.Spherical) (ord : 3 ≤ n+1)
    {a} (long : G.step (G.step (G.step a)) ≠ a) :
    G.Diagonal (G.prev a) ∨ G.Diagonal a ∨ G.Diagonal (G.step a) := by
  have ok {z} (m : G.step (G.step (G.step z)) ≠ z)
      (e : G.head z ≠ G.head (G.step (G.step z)) ∧ ¬ G.H (G.head z) (G.head (G.step (G.step z)))) :
      G.Diagonal z := by
    obtain ⟨l,f⟩ := h.starts ord m
    have inc : [z,G.step z,G.step (G.step z),G.step (G.step (G.step z))].Sublist
        (z::G.step z::G.step (G.step z)::G.step (G.step (G.step z))::l) := by
      repeat' apply List.Sublist.cons_cons
      exact List.nil_sublist _
    exact ⟨inc.nodup f.1,e.1,e.2⟩
  have cases {z} (m : G.step (G.step (G.step z)) ≠ z)
      (md : G.step (G.step (G.step (G.step z))) ≠ G.step z)
      (e : G.head z ≠ G.head (G.step (G.step (G.step z)))) :
      G.Diagonal z ∨ G.Diagonal (G.step z) := by
    obtain ⟨l,f⟩ := h.starts ord m
    exact (window h s f rfl rfl rfl e).imp (ok m) (ok md)
  by_cases e : G.head a = G.head (G.step (G.step (G.step a)))
  · have m : G.step (G.step (G.step (G.prev a))) ≠ G.prev a := by
      intro j
      have l := congrArg G.step j
      simp only [G.step_prev] at l
      exact long l
    have diff : G.head (G.prev a) ≠ G.head (G.step (G.step (G.step (G.prev a)))) := by
      intro d
      simp only [head,← G.follows,G.step_prev] at d
      exact long (h.unique _ _ d.symm e.symm)
    exact (cases m (by simpa) diff).elim Or.inl
      (fun j => .inr (.inl (by simpa using j)))
  · exact .inr (cases long (fun p => long (G.injective _ _ p)) e)

end DFlat.Plane.Rotation
