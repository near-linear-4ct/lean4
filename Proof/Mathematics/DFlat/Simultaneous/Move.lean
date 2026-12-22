import DFlat.Simultaneous.Choice
import DFlat.Level

/-! A Kempe change for many rings in a common exterior. Component tags
are shared by all rings. Requests are extracted from actual improving
moves and only require agreement on components meeting the ring. -/

namespace DFlat.Simultaneous
open Outside Trace

def swap (t : Fin 3) (x : Color) : Color :=
  ⟨(x.val ^^^ (t.val+1)) % 4,by omega⟩

theorem involution : ∀ t x, swap t (swap t x) = x := by decide
theorem fixed_free : ∀ t x, swap t x ≠ x := by decide

private theorem classify {f : Color → Color} (inv : ∀ a, f (f a) = a) (ne : ∀ a, f a ≠ a) :
    ∃ t : Fin 3, f = swap t := by
  have zero := ne 0
  let t : Fin 3 := ⟨(f 0).val - 1, by omega⟩
  have hz : f 0 = swap t 0 := by
    have lem : ∀ (a : Color) (j : Fin 3), a ≠ 0 → j.val = a.val-1 → a = swap j 0 := by decide
    exact lem _ _ zero rfl
  have uniq : ∀ (j : Fin 3) (x y : Color), x ≠ y →
      (x = 0 ↔ y = swap j 0) → (y = 0 ↔ x = swap j 0) → y = swap j x := by decide
  refine ⟨t,funext fun x => uniq t x (f x) (Ne.symm (ne x)) ?_ ?_⟩
  · rw [← hz]
    exact ⟨congrArg f, fun e => by simpa [inv] using congrArg f e⟩
  · rw [← hz]
    exact ⟨fun e => by simpa [inv] using congrArg f e, fun e => by rw [e,inv]⟩

private theorem same_swap : ∀ (t : Fin 3) (a b : Color),
    delta (relabel (fun _ : Unit => a) ((3-t.val)%3) ())
      (relabel (fun _ : Unit => b) ((3-t.val)%3) ()) = 1 ↔ swap t a = b := by decide

variable {k : Nat} {H : Fin k → Fin k → Prop} {c : Fin k → Color}

def turned (c : Fin k → Color) (t : Fin 3) := relabel c ((3-t.val)%3)

theorem turned_delta (c : Fin k → Color) (t : Fin 3) (u v : Fin k) :
    delta (turned c t u) (turned c t v) = 1 ↔ swap t (c u) = c v := by
  have point (n : Nat) (w : Fin k) :
      relabel c n w = relabel (fun _ : Unit => c w) n () := by
    induction n with
    | zero => rfl
    | succ n ih => simp [relabel,ih]
  unfold turned
  rw [point _ u,point _ v]
  exact same_swap _ _ _

structure Tags (H : Fin k → Fin k → Prop) (c : Fin k → Color) where
  label : Fin 3 → Fin k → Nat
  exact_label : ∀ t u v, label t u = label t v ↔ Same H (turned c t) u v

theorem tags_exist (H : Fin k → Fin k → Prop) (c : Fin k → Color) :
    Nonempty (Tags H c) := by
  have h := fun t => label_exists H (turned c t)
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩

def move (T : Tags H c) (t : Fin 3) (p : Picks) (u : Fin k) : Color :=
  if p (T.label t u) then swap t (c u) else c u

theorem move_legal (T : Tags H c) (t : Fin 3) (p : Picks) (hc : Coloring H c) :
    Kempe H c (move T t p) ∧ Coloring H (move T t p) := by
  have eq (u v) (h : H u v) (e : swap t (c u) = c v) : p (T.label t u) = p (T.label t v) :=
    congrArg p ((T.exact_label t u v).mpr (.edge h ((turned_delta c t u v).mpr e)))
  refine ⟨⟨swap t,p ∘ T.label t,involution t,fixed_free t,eq,fun _ => rfl⟩,?_⟩
  intro u v h
  have local_ok : ∀ (t : Fin 3) (x y : Color) (a b : Bool), x ≠ y →
      (swap t x = y → a = b) → (if a then swap t x else x) ≠ (if b then swap t y else y) := by
    decide
  exact local_ok _ _ _ _ _ (hc u v h) (eq u v h)

theorem move_complete (T : Tags H c) {d : Fin k → Color} (h : Kempe H c d) :
    ∃ t p, d = move T t p := by
  classical
  obtain ⟨f,take,hi,hn,hs,hd⟩ := h
  obtain ⟨t,rfl⟩ := classify hi hn
  let p := fun i => decide (∃ u, T.label t u = i ∧ take u = true)
  have sync (u v : Fin k) (e : Same H (turned c t) u v) : take u = take v := by
    induction e with
    | stay => rfl
    | edge h e => exact hs _ _ h ((turned_delta c t _ _).mp e)
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have hp (u) : p (T.label t u) = take u := by
    apply Bool.eq_iff_iff.mpr
    simp only [p,decide_eq_true_eq]
    constructor
    · rintro ⟨v,he,hv⟩
      exact (sync v u ((T.exact_label _ _ _).mp he)).symm.trans hv
    · exact fun hu => ⟨u,rfl,hu⟩
  exact ⟨t,p,funext fun u => by rw [hd,move,hp]⟩

theorem on_border (T : Tags H c) (t : Fin 3) (b : List (Fin k)) (p r : Picks)
    (h : ∀ i ∈ b.map (T.label t), p i = r i) :
    b.map (move T t p) = b.map (move T t r) := by
  apply List.map_congr_left
  intro u hu
  rw [move,move,h _ (List.mem_map_of_mem hu)]

variable {α : Type}

/-- A shared move satisfying at least a 1/(3·2^18) fraction of the local
goals, provided each goal is attainable by one move. The sublist preserves
input order and may be computed directly with the winning requests. -/
theorem simultaneous (T : Tags H c) (hc : Coloring H c) (as : List α)
    (border : α → List (Fin k)) (goal : α → List Color → Prop)
    (short : ∀ a ∈ as, (border a).length ≤ 18)
    (improve : ∀ a ∈ as, ∃ d, Kempe H c d ∧ goal a ((border a).map d)) :
    ∃ d, ∃ bs : List α, Kempe H c d ∧ Coloring H d ∧ bs.Sublist as ∧
      as.length ≤ factor * bs.length ∧ ∀ a ∈ bs, goal a ((border a).map d) := by
  classical
  have choice (a : α) : ∃ r : Request,
      r.scope = distinct ((border a).map (T.label r.partition)) ∧
      (a ∈ as → goal a ((border a).map (move T r.partition r.want))) := by
    by_cases ha : a ∈ as
    · obtain ⟨d,hk,hg⟩ := improve a ha
      obtain ⟨t,p,rfl⟩ := move_complete T hk
      exact ⟨⟨t, distinct ((border a).map (T.label t)), p⟩, rfl, fun _ => hg⟩
    · exact ⟨⟨0, distinct ((border a).map (T.label 0)), fun _ => false⟩, rfl, by simp [ha]⟩
  let q := fun a => (choice a).choose
  have spec := fun a => (choice a).choose_spec
  let t := majority q as
  let p := decisions q (group q as t)
  have leg := move_legal T t p hc
  have sub := survivors_sublist q as
  refine ⟨_,_,leg.1,leg.2,sub,survivors_size q as ?_,?_⟩
  · intro a ha
    change ((choice a).choose.scope).length ≤ _
    rw [(spec a).1]
    apply Nat.le_trans (length_distinct _)
    rw [List.length_map]
    exact short a ha
  · intro a ha
    obtain ⟨ht,hp⟩ := survivors_agree q as ha
    have ht' : (q a).partition = t := ht
    have eq : (q a).scope = distinct ((border a).map (T.label t)) := (spec a).1.trans (by rw [← ht'])
    simp only [eq,mem_distinct] at hp
    rw [on_border T t (border a) p (q a).want hp,← ht']
    exact (spec a).2 (sub.subset ha)

/-- The boundary is allowed to visit a vertex or a component repeatedly. -/
structure Ring (k : Nat) where
  g : Patch
  a : Fin k
  vs : List (Fin k)
  len : (a::vs).length = g.ring
  short : g.ring ≤ 18

def Ring.border (r : Ring k) := r.a :: r.vs
def Ring.exterior (r : Ring k) (H : Fin k → Fin k → Prop) :=
  Edges H (chain r.a r.vs r.a) ∧ DiskOrder H (chain r.a r.vs r.a)
def Ring.level (r : Ring k) (n : Nat) (c : Fin k → Color) :=
  Extendible r.g n (r.border.map c)

/-- Lemma 12.1, combinatorial part. The ring-specific bounds may differ.
For least positive levels every selected ring strictly improves. -/
theorem improve_many (as : List α) (r : α → Ring k) (n : α → Nat) (hc : Coloring H c)
    (ex : ∀ a ∈ as, (r a).exterior H)
    (levels : ∀ a ∈ as, (r a).level (n a + 1) c) :
    ∃ d, ∃ bs : List α, Kempe H c d ∧ Coloring H d ∧ bs.Sublist as ∧
      as.length ≤ factor * bs.length ∧ ∀ a ∈ bs, (r a).level (n a) d := by
  obtain ⟨T⟩ := tags_exist H c
  apply simultaneous T hc as (fun a => (r a).border) (fun a xs => Extendible (r a).g (n a) xs)
  · exact fun a _ => by rw [Ring.border,(r a).len]; exact (r a).short
  · intro a ha
    have he := levels a ha
    rw [Ring.level,Extendible] at he
    rcases he with hl|hs
    · exact ⟨c,⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,fun _ => rfl⟩,hl⟩
    · obtain ⟨d,hd,_,hm⟩ := hs H _ _ c (ex a ha).1 (ex a ha).2 hc rfl
      exact ⟨d,hd,hm⟩

end DFlat.Simultaneous
