import DFlat.Plane.Reinsert

/-! A level is a property of the boundary coloring alone. In particular an
opponent may change the exterior between two successive moves. -/
namespace DFlat
open Outside Trace

def Extendible (g : Patch) : Nat → List Color → Prop
  | 0, xs => Extends g xs id
  | n+1, xs => Extendible g n xs ∨
    ∀ {k : Nat} (H : Fin k → Fin k → Prop) (a : Fin k) (vs : List (Fin k))
      (c : Fin k → Color), Edges H (chain a vs a) → DiskOrder H (chain a vs a) →
      Coloring H c → (a::vs).map c = xs →
      ∃ d, Kempe H c d ∧ Coloring H d ∧ Extendible g n ((a::vs).map d)

def DReducible (g : Patch) (n : Nat) : Prop :=
  ∀ (x : Color) (xs : List Color), (x::xs).length = g.ring →
    Edges (· ≠ ·) (chain x xs x) → Extendible g n (x::xs)


variable {g : Patch} {m n : Nat} {x : Color} {xs : List Color}

theorem Extendible.weaken {ys : List Color} (h : Extendible g m ys) (le : m ≤ n) :
    Extendible g n ys := by
  induction le with
  | refl => exact h
  | step _ ih => rw [Extendible]; exact .inl ih

theorem DReducible.weaken (h : DReducible g m) (le : m ≤ n) : DReducible g n :=
  fun x xs len ok => (h x xs len ok).weaken le

theorem diff_chain_map {V : Type} (c : V → Color) (a b : V) (vs : List V)
    (p : Color → Color) :
    diffList p (chain (c a) (vs.map c) (c b)) =
      diffList (p ∘ c) (chain a vs b) := by
  induction vs generalizing b with
  | nil => rfl
  | cons y ys ih =>
    simp only [chain, List.map_cons, diffList] at ih ⊢
    rw [ih]; rfl

private theorem game_level {f : Color → Color} (hf : Permutes f)
    (h : Game g n (diffList f (chain x xs x))) : Extendible g n (x::xs) := by
  induction n generalizing x xs f with
  | zero =>
    obtain ⟨extra,he⟩ := h
    exact extend_from_trace (c := id) hf (extra := extra) he
  | succ n ih =>
    rw [Extendible]
    right
    intro k H a vs c he hd hc eq
    simp only [List.map_cons,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [diff_chain_map, Game] at h
    obtain ⟨pat,s,_,hr,steps⟩ := h
    have hc' : Coloring H (f ∘ c) := fun _ _ e eq => hc _ _ e (hf.inj eq)
    obtain ⟨i,_,hcol,hw⟩ := relabel_exists hc' he hr
    obtain ⟨tag,owner,ht,hp,ha⟩ := noninterleaving_of_disk he hd _ hcol
    have hi : cuts (relabel (f ∘ c) i) (chain a vs a) = arity pat := by
      rw [cuts,hw,word,cut_arity]
    rw [hi] at hp ha
    obtain ⟨z,hz,hg⟩ := steps owner hp
    obtain ⟨take,hs,hnew⟩ := lift_move he ht ha hw hz
    rw [← hnew] at hg
    let t := relabel (f ∘ c) i
    let u := switched t take
    have move : Kempe H t u := by
      refine ⟨flipOne,take,by decide,by decide,?_,fun _ => rfl⟩
      have e : ∀ a b : Color, flipOne a = b → delta a b = 1 := by decide
      exact fun a b edge eq => hs a b edge (e _ _ eq)
    obtain ⟨p,hp',ep⟩ := relabel_map i (f ∘ c)
    let r := p ∘ f
    have perm : Permutes r := hp'.comp hf
    obtain ⟨q,l,rh⟩ := perm
    let d := q ∘ u
    have eq : r ∘ d = u := funext fun a => rh _
    have et : t = r ∘ c := ep
    have mv : Kempe H c d := pullback (f := r) ⟨q,l,rh⟩ (by rwa [eq,← et])
    have hd' : Coloring H d := fun a b e h =>
      switched_proper hcol hs a b e (show u a = u b by rw [← eq]; exact congrArg r h)
    refine ⟨d,mv,hd',?_⟩
    rw [List.map_cons]
    apply ih (f := r) ⟨q,l,rh⟩
    rw [diff_chain_map,eq]
    exact hg

theorem Trace.Certified.reducible (cert : Certified g n) : DReducible g n := by
  intro x xs len he
  apply game_level (f := id) ⟨id,fun _ => rfl,fun _ => rfl⟩
  apply cert
  · simpa [diffList,chain_length] using len
  · intro y hy
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := List.mem_map.mp hy
    exact delta_ne _ _ (he _ hu)
  · simp [closed,chain_xor,delta]

theorem extends_map_iff {V : Type} {c : V → Color} {vs : List V} :
    Extends g (vs.map c) id ↔ Extends g vs c := by
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,fun i v hi => h i (c v) (by simp [hi]),e⟩
  · rintro ⟨p,h,e⟩
    refine ⟨p,?_,e⟩
    intro i w hw
    rw [List.getElem?_map] at hw
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact h i v hv

variable {k : Nat} {H : Fin k → Fin k → Prop} {c : Fin k → Color}
    {a : Fin k} {vs : List (Fin k)}

theorem Extendible.play (h : Extendible g n ((a::vs).map c))
    (he : Edges H (chain a vs a)) (hd : DiskOrder H (chain a vs a)) (hc : Coloring H c) :
    ∃ d, Reaches H n c d ∧ Coloring H d ∧ Extends g (a::vs) d := by
  induction n generalizing c with
  | zero => exact ⟨c,rfl,hc,extends_map_iff.mp h⟩
  | succ n ih =>
    rw [Extendible] at h
    rcases h with h | h
    · obtain ⟨d,path,col,ext⟩ := ih h hc
      have skip : Kempe H c c :=
        ⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,fun _ => rfl⟩
      exact ⟨d,⟨c,skip,hc,path⟩,col,ext⟩
    · obtain ⟨b,mv,hb,step⟩ := h H a vs c he hd hc rfl
      obtain ⟨d,path,col,ext⟩ := ih step hb
      exact ⟨d,⟨b,mv,hb,path⟩,col,ext⟩

theorem DReducible.start (h : DReducible g n) (len : (a::vs).length = g.ring)
    (he : Edges H (chain a vs a)) (hc : Coloring H c) :
    Extendible g n ((a::vs).map c) := by
  rw [List.map_cons]
  apply h
  · simpa using len
  · suffices ∀ (b : Fin k) (ws : List (Fin k)), Edges H (chain a ws b) →
        Edges (· ≠ ·) (chain (c a) (ws.map c) (c b)) from this a vs he
    intro b ws
    induction ws generalizing b with
    | nil =>
      intro edges e hi
      simp [chain] at hi
      subst e
      exact hc _ _ (edges (b,a) (by simp [chain]))
    | cons u us ih =>
      intro edges e hi
      rw [List.map_cons,chain,List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hc _ _ (edges (b,u) (by simp [chain]))
      · exact ih u (fun e he => edges e (List.mem_cons_of_mem _ he)) e hi

theorem DReducible.onFace (h : DReducible g n) : FaceReducible g n := by
  intro k H a vs len face c hc
  obtain ⟨he,hd⟩ := face.properties
  exact (h.start len he hc).play he hd hc

end DFlat
