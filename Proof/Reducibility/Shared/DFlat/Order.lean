import DFlat.Components
namespace DFlat.Outside
variable {V : Type} {H : V → V → Prop} {c : V → Color}
  {es : List (V × V)} {tag : V → Nat}

/-- Extract ordered witnesses without assuming that list elements are distinct. -/
private theorem four_sublist {α : Type} {l : List α} {a b c d : Nat}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < l.length) :
    [l[a],l[b],l[c],l[d]].Sublist l := by
  have one {w : List α} {i : Nat} (hi : i < w.length) : [w[i]].Sublist w :=
    List.singleton_sublist.mpr (List.getElem_mem hi)
  have two {w : List α} {i j : Nat} (hi : i < j) (hj : j < w.length) :
      [w[i],w[j]].Sublist w := by
    induction w generalizing i j with
    | nil => simp at hj
    | cons x xs ih =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact .cons_cons x (one (by simpa using hj : j < xs.length))
        | succ i => exact .cons x (ih (by omega : i < j) (by simpa using hj))
  have three {w : List α} {i j k : Nat} (hi : i < j) (hj : j < k) (hk : k < w.length) :
      [w[i],w[j],w[k]].Sublist w := by
    induction w generalizing i j k with
    | nil => simp at hk
    | cons x xs ih =>
      cases k with
      | zero => omega
      | succ k =>
        cases j with
        | zero => omega
        | succ j =>
          cases i with
          | zero => exact .cons_cons x (two (by omega : j < k) (by simpa using hk : k < xs.length))
          | succ i => exact .cons x (ih (by omega : i < j) (by omega : j < k) (by simpa using hk))
  induction l generalizing a b c d with
  | nil => simp at h4
  | cons x xs ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases c with
      | zero => omega
      | succ c =>
        cases b with
        | zero => omega
        | succ b =>
          cases a with
          | zero =>
            exact .cons_cons x (three (by omega : b<c) (by omega : c<d) (by simpa using h4 : d<xs.length))
          | succ a =>
            exact .cons x (ih (by omega : a<b) (by omega : b<c) (by omega : c<d) (by simpa using h4) @two @three)

def crossings (c : V → Color) (es : List (V × V)) :=
  es.filter fun (x,y) => delta (c x) (c y) != 1

theorem crossings_length (c : V → Color) (es : List (V × V)) :
    (crossings c es).length = cuts c es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    unfold crossings cuts diffList at *
    simp only [List.filter_cons, List.map_cons]
    split <;> simp_all

/-- A list of changes of color pair after contracting all non-crossing edges. -/
def Segments (c : V → Color) (tag : V → Nat) (z : V) :
    V → List (V × V) → Prop
  | u, [] => tag u = tag z
  | u, (x,y)::xs => tag u = tag x ∧ side (c y) = !(side (c x)) ∧
      Segments c tag z y xs

theorem segments_chain (hc : Coloring H c)
    (hs : ∀ a b, tag a = tag b ↔ Same H c a b) (a z : V) (vs : List V)
    (he : Edges H (chain a vs z)) :
    Segments c tag a z (crossings c (chain a vs z)) := by
  have aux {x y : V} {tail : List (V × V)} (e : H x y)
      (ht : Segments c tag a y (crossings c tail)) :
      Segments c tag a x (crossings c ((x,y)::tail)) := by
    have tr {u v : V} {l : List (V × V)} (eq : tag u = tag v)
        (h : Segments c tag a v l) : Segments c tag a u l := by
      cases l with
      | nil => exact eq.trans h
      | cons q l => cases q; rw [Segments] at *; exact ⟨eq.trans h.1,h.2⟩
    by_cases hd : delta (c x) (c y) = 1
    · simpa [crossings, hd] using tr ((hs x y).mpr (.edge e hd)) ht
    · have h : crossings c ((x,y)::tail) = (x,y)::crossings c tail := by simp [crossings,hd]
      rw [h,Segments]
      exact ⟨rfl,side_flip _ _ (hc _ _ e) hd,ht⟩
  induction vs generalizing z with
  | nil => exact aux (tail := []) (he (z,a) List.mem_cons_self) rfl
  | cons x xs ih =>
    rw [chain] at he ⊢
    exact aux (he _ List.mem_cons_self) (ih x (fun e h => he e (List.mem_cons_of_mem _ h)))

variable {start finish : V} {m : Nat} {owner : Nat → Nat}

theorem Segments.side_at (hs : ∀ a b, tag a = tag b ↔ Same H c a b)
    (h : Segments c tag finish start es) (i : Nat) (hi : i < es.length) :
    side (c es[i].2) = if i%2=0 then !(side (c start)) else side (c start) := by
  induction es generalizing i start with
  | nil => simp at hi
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    rw [Segments] at h
    have eq := ((hs _ _).mp h.1).side_eq_of
    cases i with
    | zero => simpa only [List.getElem_cons_zero, Nat.zero_mod, ite_true, eq] using h.2.1
    | succ i =>
      have il : i < xs.length := by simpa using hi
      rw [List.getElem_cons_succ, ih h.2.2 i il, h.2.1, eq]
      split <;> split <;> first | omega | simp

theorem Segments.last_tag (h : Segments c tag finish start es) (hn : 0 < es.length) :
    tag es[es.length-1].2 = tag finish := by
  induction es generalizing start with
  | nil => simp at hn
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    rw [Segments] at h
    cases xs with
    | nil => exact h.2.2
    | cons q xs => exact ih h.2.2 (by simp)

private theorem aligned_of_segments (k : Nat) (es : List (V × V))
    (h : Segments c tag finish start (crossings c es))
    (prev : 0 < (crossings c es).length →
      tag start = owner (if k=0 then m-1 else k-1))
    (seen : ∀ i (hi : i < (crossings c es).length),
      tag (crossings c es)[i].2 = owner (k+i)) :
    Aligned c tag m owner k es := by
  induction es generalizing k start with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨x,y⟩ := e
    rw [Aligned]
    split
    · rename_i he
      have eq : crossings c ((x,y)::xs) = crossings c xs := by simp [crossings,he]
      simp only [eq] at h prev seen
      exact ih k h prev seen
    · rename_i he
      have eq : crossings c ((x,y)::xs) = (x,y)::crossings c xs := by simp [crossings,he]
      simp only [eq] at h prev seen
      rw [Segments] at h
      have hy : tag y = owner k := by simpa using seen 0 (by simp)
      refine ⟨h.1.symm.trans (prev (by simp)),hy,ih (k+1) h.2.2 ?_ ?_⟩
      · intro _; simp [hy]
      · intro i hi
        simpa [show k+(i+1) = k+1+i by omega] using seen (i+1) (by simpa using hi)

theorem noninterleaving_of_disk {n : Nat} {G : Fin n → Fin n → Prop}
    {a : Fin n} {vs : List (Fin n)} (he : Edges G (chain a vs a))
    (disk : DiskOrder G (chain a vs a)) : Noninterleaving G (chain a vs a) := by
  intro f hc
  obtain ⟨t,ht⟩ := label_exists G f
  let xs := crossings f (chain a vs a)
  let o := fun (i : Nat) => t (xs[i]?.getD (a,a)).2
  have seen (i : Nat) (hi : i < xs.length) : t xs[i].2 = o i := by
    simp [o,List.getElem?_eq_getElem hi]
  have h : Segments f t a a xs := segments_chain hc ht a a vs he
  refine ⟨t,o,fun x y e hx => (ht _ _).mpr (.edge e hx),?_⟩
  rw [← crossings_length]
  constructor
  · constructor
    · intro i j hij hj eq
      have hi : i < xs.length := Nat.lt_trans hij hj
      rw [← seen i hi, ← seen j hj] at eq
      have se := ((ht _ _).mp eq).side_eq_of
      rw [h.side_at ht i hi,h.side_at ht j hj] at se
      split at se <;> split at se <;> first | omega | simp at se
    · intro i j k l hij hjk hkl hl e1 e2
      have hk : k < xs.length := Nat.lt_trans hkl hl
      have hj : j < xs.length := Nat.lt_trans hjk hk
      have hi : i < xs.length := Nat.lt_trans hij hj
      have sc : [xs[i],xs[j],xs[k],xs[l]].Sublist (chain a vs a) :=
        (four_sublist hij hjk hkl (show l < xs.length from hl)).trans List.filter_sublist
      rw [← seen i hi, ← seen k hk] at e1
      rw [← seen j hj, ← seen l hl] at e2
      rw [← seen i hi, ← seen j hj]
      apply Classical.byContradiction
      intro hne
      exact disk _ _ (Same.connected G f xs[i].2) (Same.connected G f xs[j].2)
        (fun u h1 h2 => hne ((ht _ _).mpr (h1.trans h2.rev)))
        _ _ _ _ sc .stay .stay ((ht _ _).mp e1) ((ht _ _).mp e2)
  · apply aligned_of_segments 0 _ h
    · intro hpos
      simp only [ite_true]
      exact (h.last_tag hpos).symm.trans (seen _ (by change 0 < xs.length at hpos; change xs.length-1 < xs.length; omega))
    · intro i hi
      rw [Nat.zero_add]
      exact seen i hi

end DFlat.Outside
