import DFlat.Lift

namespace DFlat.Outside
open DFlat.Trace

variable {V : Type} {H : V → V → Prop} {c : V → Color}
  {es : List (V × V)} {g : Patch} {n : Nat}

/-- Simultaneous switches on the two complementary color pairs. An involution
with no fixed points on four colors gives exactly such a partition. -/
def Kempe (H : V → V → Prop) (c c' : V → Color) : Prop :=
  ∃ (pair : Color → Color) (take : V → Bool),
    (∀ a, pair (pair a) = a) ∧ (∀ a, pair a ≠ a) ∧
    (∀ u v, H u v → pair (c u) = c v → take u = take v) ∧
    ∀ u, c' u = if take u then pair (c u) else c u

def Reaches (H : V → V → Prop) : Nat → (V → Color) → (V → Color) → Prop
  | 0, c, c' => c = c'
  | k+1, c, c' => ∃ d, Kempe H c d ∧ Coloring H d ∧ Reaches H k d c'

def Permutes (f : Color → Color) := ∃ inv : Color → Color,
  (∀ x, inv (f x) = x) ∧ (∀ x, f (inv x) = x)

theorem Permutes.inj {f : Color → Color} (h : Permutes f) {x y} (e : f x = f y) : x = y := by
  obtain ⟨p,hp,_⟩ := h
  exact (hp x).symm.trans ((congrArg p e).trans (hp y))

theorem Permutes.comp {f k : Color → Color} (hf : Permutes f) (hk : Permutes k) :
    Permutes (f ∘ k) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hk
  exact ⟨q ∘ p, by simp [hp,hq], by simp [hp',hq']⟩

theorem turn_perm : Permutes turn :=
  ⟨turn ∘ turn,turn_three,turn_three⟩

theorem relabel_map (k : Nat) (c : V → Color) :
    ∃ f, Permutes f ∧ relabel c k = f ∘ c := by
  induction k with
  | zero => exact ⟨id,⟨id,fun _ => rfl,fun _ => rfl⟩, rfl⟩
  | succ k ih =>
    obtain ⟨f,hf,e⟩ := ih
    exact ⟨turn ∘ f, turn_perm.comp hf, by rw [relabel,e]; rfl⟩

/-- A global color renaming costs no Kempe move. Pull each move back
through the renaming rather than counting it as an extra exchange. -/
theorem pullback {f : Color → Color} (hf : Permutes f) {a b : V → Color}
    (h : Kempe H (f ∘ a) (f ∘ b)) : Kempe H a b := by
  obtain ⟨pair,take,inv,ne,syn,ex⟩ := h
  obtain ⟨p,hp,hp'⟩ := hf
  refine ⟨fun i => p (pair (f i)),take,?_,?_,?_,?_⟩
  · intro i; simp [hp',inv,hp]
  · intro i he
    have e := congrArg f he
    rw [hp'] at e
    exact ne _ e
  · intro u v he eq
    apply syn u v he
    have e := congrArg f eq
    rwa [hp'] at e
  · intro u
    have e := congrArg p (ex u)
    simpa [Function.comp_apply,hp,apply_ite] using e

theorem game_recolor (hc : Coloring H c) (he : Edges H es)
    (plane : Noninterleaving H es)
    (game : Game g n (diffList c es)) :
    ∃ (d : V → Color) (f : Color → Color) (extra : Word),
      Reaches H n c d ∧ Coloring H d ∧ Permutes f ∧
      proper g (diffList (f ∘ d) es) extra = true := by
  induction n generalizing c with
  | zero =>
    obtain ⟨extra,hok⟩ := game
    exact ⟨c,id,extra,rfl,hc,⟨id,fun _ => rfl,fun _ => rfl⟩,hok⟩
  | succ n ih =>
    rw [Game] at game
    obtain ⟨pat,s,_,hr,steps⟩ := game
    obtain ⟨k,_,hcol,hw⟩ := relabel_exists hc he hr
    obtain ⟨tag,owner,ht,hp,ha⟩ := plane _ hcol
    have hk : cuts (relabel c k) es = arity pat := by rw [cuts,hw,word,cut_arity]
    rw [hk] at hp ha
    obtain ⟨z,hz,hg⟩ := steps owner hp
    obtain ⟨take,hs,hnew⟩ := lift_move he ht ha hw hz
    rw [← hnew] at hg
    obtain ⟨b,F,extra,reach,hb,hF,hproper⟩ := ih (switched_proper hcol hs) hg
    obtain ⟨f,hf,hk'⟩ := relabel_map k c
    obtain ⟨p,hp,hp'⟩ := hf
    have pi : Permutes p := ⟨f,hp',hp⟩
    have back {a b : V → Color} (hh : Kempe H a b) : Kempe H (p ∘ a) (p ∘ b) := by
      apply pullback (f:=f) ⟨p,hp,hp'⟩
      simpa [Function.comp_def,hp'] using hh
    have pull (m : Nat) {u v : V → Color} (h : Reaches H m u v) :
        Reaches H m (p ∘ u) (p ∘ v) := by
      induction m generalizing u with
      | zero => exact congrArg (fun y => p ∘ y) (show u=v from h)
      | succ m ih' =>
        obtain ⟨d,h1,h2,h3⟩ := h
        exact ⟨p ∘ d,back h1,fun _ _ e eq => h2 _ _ e (pi.inj eq),ih' h3⟩
    have sw : Kempe H (relabel c k) (switched (relabel c k) take) := by
      refine ⟨flipOne,take,by decide,by decide,?_,fun _ => rfl⟩
      have h : ∀ a b : Color, flipOne a = b → delta a b = 1 := by decide
      exact fun u v e heq => hs u v e (h _ _ heq)
    have mv := back sw
    have ep : p ∘ relabel c k = c := by rw [hk']; simp [Function.comp_def,hp]
    rw [ep] at mv
    refine ⟨p ∘ b,F ∘ f,extra,?_,fun _ _ e eq => hb _ _ e (pi.inj eq),
      hF.comp ⟨p,hp,hp'⟩,?_⟩
    · exact ⟨_,mv,fun _ _ e eq => switched_proper hcol hs _ _ e (pi.inj eq),pull n reach⟩
    · simpa [Function.comp_def,hp'] using hproper

/-- The patch is attached by its first vertices, in the given cyclic order.
Multiple boundary positions may denote the same exterior vertex. -/
def Extends (g : Patch) (border : List V) (d : V → Color) : Prop :=
  ∃ paint : Nat → Color,
    (∀ i v, border[i]? = some v → paint i = d v) ∧
    ∀ e ∈ g.edges, paint e.1 ≠ paint e.2

private theorem scan_chain (c : V → Color) (a z : V) (vs : List V) (q : Nat) :
    ((diffList c (chain a vs z)).scanl (· ^^^ ·) (q ^^^ (c z).val)).dropLast =
      (z::vs).map (fun x => q ^^^ (c x).val) := by
  induction vs generalizing z with
  | nil => rfl
  | cons v vs ih =>
    change ((delta (c z) (c v) :: diffList c (chain a vs v)).scanl (· ^^^ ·)
      (q ^^^ (c z).val)).dropLast = _
    rw [List.scanl_cons]
    have e : q ^^^ (c z).val ^^^ delta (c z) (c v) = q ^^^ (c v).val := by
      simp [delta, Nat.xor_assoc, ← Nat.xor_assoc (c z).val (c z).val]
    rw [e]
    simp [List.dropLast_cons_of_ne_nil, ih]

theorem extend_from_trace {a : V} {vs : List V} {f : Color → Color} {extra : Word}
    (hf : Permutes f) (hok : proper g (diffList (f ∘ c) (chain a vs a)) extra = true) :
    Extends g (a::vs) c := by
  obtain ⟨p,hp,hp2⟩ := hf
  let q := (f (c a)).val
  let xs := (a::vs).map (fun x => q ^^^ (f (c x)).val)
  have hxs : colors (diffList (f ∘ c) (chain a vs a)) = xs := by
    have hs := scan_chain (f ∘ c) a a vs q
    simpa [colors, q, xs] using hs
  unfold proper at hok
  rw [hxs] at hok
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hok
  let get := fun i : Nat => (xs ++ extra)[i]!
  let decode := fun x : Nat => p ⟨(q ^^^ x)%4,by omega⟩
  have round (x : Color) : decode (q ^^^ (f x).val) = x := by
    simp [decode, ← Nat.xor_assoc, Nat.mod_eq_of_lt (f x).isLt,hp]
  refine ⟨fun i => decode (get i),?_,?_⟩
  · intro i v h
    have hx : xs[i]? = some (q ^^^ (f (c v)).val) := by simp only [xs,List.getElem?_map,h,Option.map_some]
    have hl : i < xs.length := (List.getElem?_eq_some_iff.mp hx).choose
    have hm : (xs++extra)[i]? = some (q ^^^ (f (c v)).val) := by
      rwa [List.getElem?_append_left hl]
    have val : get i = q ^^^ (f (c v)).val := by
      simp [get, hm]
    change decode (get i) = _
    rw [val,round]
  · intro e he
    obtain ⟨⟨ha,hb⟩,hne⟩ := hok.2 e he
    have hval (i : Nat) (hi : i < (xs++extra).length) : get i < 4 := by
      simpa [get,List.getElem?_eq_getElem hi] using hok.1.2 _ (List.getElem_mem hi)
    have hdec : ∀ u v x : Color, (u.val ^^^ v.val)%4 = (u.val ^^^ x.val)%4 → v = x := by
      decide
    have hpi : Permutes p := ⟨f, hp2, hp⟩
    intro eq
    have ee := congrArg Fin.val (hpi.inj eq)
    have hg := hdec (f (c a)) ⟨_,hval _ ha⟩ ⟨_,hval _ hb⟩ ee
    exact (bne_iff_ne.mp hne) (congrArg Fin.val hg)

/-- A certified configuration can be reinserted after at most n simultaneous
Kempe changes on an exterior satisfying the noninterleaving condition.
No identification of distinct boundary positions is ruled out. -/
theorem reinsert {a : V} {vs : List V} (cert : Certified g n)
    (len : (a::vs).length = g.ring) (he : Edges H (chain a vs a))
    (plane : Noninterleaving H (chain a vs a)) (hc : Coloring H c) :
    ∃ d, Reaches H n c d ∧ Coloring H d ∧ Extends g (a::vs) d := by
  have hlen : (diffList c (chain a vs a)).length = g.ring := by
    simpa [diffList,chain_length] using len
  have hclosed : closed (diffList c (chain a vs a)) = true := by
    simp [closed,chain_xor,delta]
  have game := cert _ hlen (by
    intro x hx
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := List.mem_map.mp hx
    exact delta_ne _ _ (hc _ _ (he _ hu))) hclosed
  obtain ⟨d,f,extra,path,hd,hf,hok⟩ := game_recolor hc he plane game
  exact ⟨d,path,hd,extend_from_trace hf hok⟩

end DFlat.Outside
