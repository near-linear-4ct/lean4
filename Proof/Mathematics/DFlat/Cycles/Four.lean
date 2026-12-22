import DFlat.Plane.Component
import DFlat.Extension

/-! Lemma 13.1 for a four-sided face. Opposite colors can always be
put into two complementary pairs. At most one of the two pairs can
connect its opposite corners. Flip the component containing the first
corner of a disconnected pair. -/

namespace DFlat.Cycles.Four
open Outside
variable {V : Type} {H : V → V → Prop} {c : V → Color} {x y z w : V}

def pair (i : Fin 3) (a : Color) : Color := ⟨(a.val ^^^ (i.val+1)) % 4, by omega⟩
theorem involutive : ∀ i a, pair i (pair i a) = a := by decide
theorem changes : ∀ i a, pair i a ≠ a := by decide

def inPair (i : Fin 3) (a b : Color) : Prop := b = a ∨ b = pair i a
instance (i a b) : Decidable (inPair i a b) := by unfold inPair; infer_instance

def Proper (a b d e : Color) : Prop := a ≠ b ∧ b ≠ d ∧ d ≠ e ∧ e ≠ a
instance (a b d e) : Decidable (Proper a b d e) := by unfold Proper; infer_instance

set_option maxRecDepth 2048 in
theorem split_colors : ∀ a b d e : Color, Proper a b d e →
    ∃ i, inPair i a d ∧ inPair i b e ∧ ¬inPair i a b := by decide +kernel

theorem disjoint : ∀ i a b u, ¬ inPair i a b → inPair i a u → ¬ inPair i b u := by decide

def comp (H : V → V → Prop) (c : V → Color) (i : Fin 3) (x : V) : V → Prop :=
  Inside H (fun y => inPair i (c x) (c y)) x

variable {i : Fin 3}

theorem root (H : V → V → Prop) (c : V → Color) (i : Fin 3) (x : V) :
    comp H c i x x := .stay (.inl rfl)

private theorem ends {A : V → Prop} (h : Inside H A x y) : A x ∧ A y := by
  induction h with
  | stay h => exact ⟨h,h⟩
  | edge _ p q => exact ⟨p,q⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem member (h : comp H c i x y) : inPair i (c x) (c y) := (ends h).2

private theorem restrict {A : V → Prop} (p : Inside H A y z) (h : Inside H A x y) :
    Inside H (Inside H A x) y z := by
  induction p with
  | stay => exact .stay h
  | edge e a b => exact .edge e h (h.trans (.edge e a b))
  | rev p ih => exact (ih (h.trans p.rev)).rev
  | trans p _ ih jh => exact .trans (ih h) (jh (h.trans p))

private theorem connected : Connected H (comp H c i x) :=
  fun _ _ a b => restrict (Inside.trans (Inside.rev a) b) a

private theorem adjacent (e : H y z) (eq : pair i (c y) = c z) :
    comp H c i x y ↔ comp H c i x z := by
  have both : inPair i (c x) (c y) ↔ inPair i (c x) (c z) := by
    rw [← eq]
    exact (show ∀ i a b, inPair i a b ↔ inPair i a (pair i b) by decide) _ _ _
  constructor
  · intro h
    exact Inside.trans h (.edge e (member h) (both.mp (member h)))
  · intro h
    exact Inside.trans h (.rev (.edge e (both.mpr (member h)) (member h)))

open Classical in
noncomputable def exchange (H : V → V → Prop) (c : V → Color) (i : Fin 3) (x y : V) :=
  if comp H c i x y then pair i (c y) else c y

theorem one_change (H : V → V → Prop) (c : V → Color) (i : Fin 3) (x : V) :
    Kempe H c (exchange H c i x) := by
  classical
  exact ⟨pair i,fun y => decide (comp H c i x y),involutive i,changes i,
    fun _ _ e q => decide_eq_decide.mpr (adjacent e q),fun u => by simp [exchange]⟩

private theorem proper_change (hc : Coloring H c) : Coloring H (exchange H c i x) := by
  intro u v e eq
  unfold exchange at eq
  split at eq <;> split at eq
  · have he := congrArg (pair i) eq
    rw [involutive,involutive] at he
    exact hc _ _ e he
  · exact absurd ((adjacent e eq).mp (by assumption : comp H c i x u)) (by assumption)
  · have he := congrArg (pair i) eq
    rw [involutive] at he
    exact absurd ((adjacent e he).mpr (by assumption : comp H c i x v)) (by assumption)
  · exact hc _ _ e eq

private theorem toggle (h : ¬comp H c i x z) (p : inPair i (c x) (c z)) :
    exchange H c i x x = exchange H c i x z ↔ c x ≠ c z := by
  classical
  simp only [exchange,ite_eq_left (root H c i x),ite_eq_right h]
  rcases p with p|p
  · rw [p]
    simp [changes]
  · rw [p]
    simp [Ne.symm (changes i (c x))]

private theorem unchanged (d : ¬inPair i (c x) (c y)) (p : inPair i (c y) (c w)) :
    exchange H c i x w = c w := by
  classical
  exact ite_eq_right (fun h => disjoint i _ _ _ d (member h) p : ¬comp H c i x w)

private theorem boundary (edges : Edges H [(x,y),(y,z),(z,w),(w,x)]) (hc : Coloring H c) :
    Proper (c x) (c y) (c z) (c w) :=
  ⟨hc _ _ (edges (x,y) (by simp)),hc _ _ (edges (y,z) (by simp)),
    hc _ _ (edges (z,w) (by simp)),hc _ _ (edges (w,x) (by simp))⟩

/-- One diagonal keeps its equality type, and the other one toggles it. -/
theorem change (order : DiskOrder H [(x,y),(y,z),(z,w),(w,x)])
    (edges : Edges H [(x,y),(y,z),(z,w),(w,x)]) (hc : Coloring H c) :
    ∃ (i : Fin 3) (r : V), (r = x ∨ r = y) ∧
      let d := exchange H c i r
      Coloring H d ∧ Kempe H c d ∧
        (((d x = d z ↔ c x = c z) ∧ (d y = d w ↔ c y ≠ c w)) ∨
         ((d x = d z ↔ c x ≠ c z) ∧ (d y = d w ↔ c y = c w))) := by
  obtain ⟨i,a,b,sep⟩ := split_colors _ _ _ _ (boundary edges hc)
  by_cases h : comp H c i x z
  · have miss : ¬comp H c i y w := by
      intro t
      exact order (comp H c i y) (comp H c i x) connected connected
        (fun u l r => disjoint _ _ _ _ sep (member r) (member l))
        (x,y) (y,z) (z,w) (w,x) (List.Sublist.refl _) (root _ _ _ _) h t (root _ _ _ _)
    have rev : ¬inPair i (c y) (c x) := disjoint _ _ _ _ sep (.inl rfl)
    refine ⟨i,y,.inr rfl,proper_change hc,one_change _ _ _ _,.inl ⟨?_,toggle miss b⟩⟩
    rw [unchanged rev (.inl rfl),unchanged rev a]
  · refine ⟨i,x,.inl rfl,proper_change hc,one_change _ _ _ _,.inr ⟨toggle h a,?_⟩⟩
    rw [unchanged sep (.inl rfl),unchanged sep b]

private def swapColors (a b u : Color) :=
  if u = a then b else if u = b then a else u

private theorem swapPerm (a b : Color) : Permutes (swapColors a b) := by
  have inv : ∀ x, swapColors a b (swapColors a b x) = x := by
    intro x
    unfold swapColors
    grind
  exact ⟨_,inv,inv⟩

/-- Extend any consistent partial bijection of the palette by
correcting one image at a time. -/
theorem extend (l : List (Color × Color))
    (same : ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 ↔ a.2 = b.2) :
    ∃ f, Permutes f ∧ ∀ a ∈ l, f a.1 = a.2 := by
  induction l with
  | nil => exact ⟨id,⟨id,fun _ => rfl,fun _ => rfl⟩,by simp⟩
  | cons x l ih =>
    obtain ⟨f,hf,e⟩ := ih (fun a ha b hb => same a (.tail _ ha) b (.tail _ hb))
    refine ⟨swapColors (f x.1) x.2 ∘ f, (swapPerm _ _).comp hf,?_⟩
    intro a ha
    rw [Function.comp_apply]
    rcases List.mem_cons.mp ha with rfl|m
    · simp [swapColors]
    have h := same a (.tail _ m) x (.head _)
    by_cases eq : a.1 = x.1
    · rw [eq,h.mp eq]
      simp [swapColors]
    · have n1 : f a.1 ≠ f x.1 := fun q => eq (hf.inj q)
      have n2 : f a.1 ≠ x.2 := fun q => eq (h.mpr ((e a m).symm.trans q))
      rw [swapColors,ite_eq_right n1,ite_eq_right n2,e a m]

def Matches (c : V → Color) (x y z w : V) (a b d e : Color) :=
  ∃ f, Permutes f ∧ f (c x) = a ∧ f (c y) = b ∧ f (c z) = d ∧ f (c w) = e

theorem match_of_diagonals {a b d e : Color}
    (p : Proper (c x) (c y) (c z) (c w)) (q : Proper a b d e)
    (h : c x = c z ↔ a = d) (k : c y = c w ↔ b = e) : Matches c x y z w a b d e := by
  let pairs := [(c x,a),(c y,b),(c z,d),(c w,e)]
  have same : ∀ u ∈ pairs, ∀ v ∈ pairs, u.1 = v.1 ↔ u.2 = v.2 := by
    unfold Proper at p q
    intro u hu v hv
    simp [pairs] at hu hv
    grind
  obtain ⟨f,hf,eq⟩ := extend pairs same
  exact ⟨f,hf,eq (c x,a) (by simp [pairs]),eq (c y,b) (by simp [pairs]),
    eq (c z,d) (by simp [pairs]),eq (c w,e) (by simp [pairs])⟩

/-- `first` addresses the first and third corner, `second` the second
and fourth. `equal` selects identification, `different` a new edge. -/
inductive Diagonal where
  | first
  | second

inductive Mode where
  | equal
  | different

def accepts (j : Diagonal) (m : Mode) (a b d e : Color) : Prop :=
  match j,m with
  | .first,.equal => a = d
  | .first,.different => a ≠ d
  | .second,.equal => b = e
  | .second,.different => b ≠ e

def covers (x y z w : V) (c d : V → Color) (j : Diagonal) (m : Mode) : Prop :=
  accepts j m (c x) (c y) (c z) (c w) ∧ accepts j m (d x) (d y) (d z) (d w) ∧
  ∀ a b r s, Proper a b r s → accepts j m a b r s →
    Matches c x y z w a b r s ∨ Matches d x y z w a b r s

/-- Lemma 13.1, including the compatibility with any coloring of
the exterior satisfying the chosen diagonal constraint. The second
coloring uses precisely one bichromatic component, rooted at x or y. -/
theorem reduce_disk (order : DiskOrder H [(x,y),(y,z),(z,w),(w,x)])
    (edges : Edges H [(x,y),(y,z),(z,w),(w,x)]) (hc : Coloring H c) :
    ∃ i r j m, (r = x ∨ r = y) ∧
      let d := exchange H c i r
      Coloring H d ∧ Kempe H c d ∧ covers x y z w c d j m := by
  obtain ⟨i,r,rooted,hd,mv,alt⟩ := change order edges hc
  let d := exchange H c i r
  have h := boundary edges hc
  have k := boundary edges hd
  have cover (j : Diagonal) (m : Mode)
      (p : accepts j m (c x) (c y) (c z) (c w))
      (q : accepts j m (d x) (d y) (d z) (d w))
      (strong : ∀ a b r s, accepts j m a b r s →
        ((c x = c z ↔ a = r) ∧ (c y = c w ↔ b = s)) ∨
        ((d x = d z ↔ a = r) ∧ (d y = d w ↔ b = s))) : covers x y z w c d j m := by
    refine ⟨p,q,?_⟩
    intro a b r s pro acc
    rcases strong a b r s acc with ⟨ax,by'⟩|⟨ax,by'⟩
    · exact .inl (match_of_diagonals h pro ax by')
    · exact .inr (match_of_diagonals k pro ax by')
  change ((d x = d z ↔ c x = c z) ∧ (d y = d w ↔ c y ≠ c w)) ∨
         ((d x = d z ↔ c x ≠ c z) ∧ (d y = d w ↔ c y = c w)) at alt
  rcases alt with alt|alt
  · by_cases e : c x = c z
    · refine ⟨i,r,.first,.equal,rooted,hd,mv,cover _ _ e (alt.1.mpr e) ?_⟩ <;>
        simp only [accepts] <;> grind
    · refine ⟨i,r,.first,.different,rooted,hd,mv,cover _ _ e (mt alt.1.mp e) ?_⟩ <;>
        simp only [accepts] <;> grind
  · by_cases e : c y = c w
    · refine ⟨i,r,.second,.equal,rooted,hd,mv,cover _ _ e (alt.2.mpr e) ?_⟩ <;>
        simp only [accepts] <;> grind
    · refine ⟨i,r,.second,.different,rooted,hd,mv,cover _ _ e (mt alt.2.mp e) ?_⟩ <;>
        simp only [accepts] <;> grind

theorem reduce (face : Plane.Facial H [(x,y),(y,z),(z,w),(w,x)]) (hc : Coloring H c) :
    ∃ i r j m, (r = x ∨ r = y) ∧
      let d := exchange H c i r
      Coloring H d ∧ Kempe H c d ∧ covers x y z w c d j m := by
  obtain ⟨edges,order⟩ := face.properties
  exact reduce_disk order edges hc

/-- Once a coloring on the exterior has been chosen, rename one
of the two precomputed interior colorings to agree with it. -/
theorem covers.extend {d : V → Color} {j : Diagonal} {m : Mode}
    (h : covers x y z w c d j m) (hc : Coloring H c) (hd : Coloring H d)
    {a b r s : Color} (p : Proper a b r s) (q : accepts j m a b r s) :
    ∃ u f, (u = c ∨ u = d) ∧ Permutes f ∧ Coloring H (f ∘ u) ∧
      f (u x) = a ∧ f (u y) = b ∧ f (u z) = r ∧ f (u w) = s := by
  rcases h.2.2 a b r s p q with ⟨f,hf,e⟩|⟨f,hf,e⟩
  · exact ⟨c,f,.inl rfl,hf,fun i j m eq => hc _ _ m (hf.inj eq),e⟩
  · exact ⟨d,f,.inr rfl,hf,fun i j m eq => hd _ _ m (hf.inj eq),e⟩

end DFlat.Cycles.Four
