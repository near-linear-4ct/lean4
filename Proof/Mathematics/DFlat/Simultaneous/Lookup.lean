import DFlat.Simultaneous.Move
import DFlat.Simultaneous.Sparse

/-! Deterministic construction in Lemma 12.1, parameterized by the
component labels and a table for the boundary predicate. The request search
only enumerates the distinct labels on the current ring. -/

namespace DFlat.Simultaneous
open Outside

def assignments : List Nat → List Picks
  | [] => [fun _ => false]
  | i::is =>
    let tail := assignments is
    (tail.map fun p => setBit p i false) ++ (tail.map fun p => setBit p i true)

theorem assignments_size (is : List Nat) : (assignments is).length = 2^is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [assignments,List.length_append,List.length_map,List.length_map,ih,
      List.length_cons,Nat.pow_succ]; omega

theorem assignments_complete (is : List Nat) (p : Picks) :
    ∃ q ∈ assignments is, ∀ i ∈ is, q i = p i := by
  induction is with
  | nil => exact ⟨fun _ => false, List.mem_cons_self, by simp⟩
  | cons i is ih =>
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨setBit q i (p i),?_,?_⟩
    · rw [assignments,List.mem_append]
      cases p i
      · exact Or.inl (List.mem_map.mpr ⟨q,hq,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨q,hq,rfl⟩)
    · intro j hj
      by_cases e : j=i
      · simp [setBit,e]
      · simp [setBit,e,eq j ((List.mem_cons.mp hj).resolve_left e)]

variable {k : Nat} {H : Fin k → Fin k → Prop} {c : Fin k → Color}
    (T : Tags H c) (border : List (Fin k)) (test : List Color → Bool)

def tagsOn (t : Fin 3) := distinct (border.map (T.label t))

def requests (t : Fin 3) :=
  let s := tagsOn T border t
  (assignments s).map fun p => Request.mk t s p

def options := requests T border 0 ++ requests T border 1 ++ requests T border 2

theorem options_size (short : border.length ≤ 18) :
    (options T border).length ≤ factor := by
  have h (t : Fin 3) : (requests T border t).length ≤ 2^18 := by
    simp only [requests,List.length_map,assignments_size]
    apply Nat.pow_le_pow_right (by decide)
    have le := length_distinct (border.map (T.label t))
    rw [List.length_map] at le
    exact Nat.le_trans le short
  rw [options,List.length_append,List.length_append]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (by decide)

def passes (q : Request) : Bool :=
  test (border.map (move T q.partition q.want))

theorem options_complete {d : Fin k → Color} (hd : Kempe H c d)
    (ok : test (border.map d) = true) :
    ∃ q ∈ options T border, passes T border test q = true := by
  obtain ⟨t,p,rfl⟩ := move_complete T hd
  obtain ⟨x,hx,h⟩ := assignments_complete (tagsOn T border t) p
  let q := Request.mk t (tagsOn T border t) x
  refine ⟨q,?_,?_⟩
  · have m : q ∈ requests T border t := List.mem_map.mpr ⟨x,hx,rfl⟩
    simp only [options,List.mem_append]
    have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with e|e|e <;> rw [e] at m
    · exact Or.inl (Or.inl m)
    · exact Or.inl (Or.inr m)
    · exact Or.inr m
  · change test (border.map (move T t x)) = true
    rw [on_border T t border x p (fun i hi => h i (mem_distinct.mpr hi))]
    exact ok

/-- The default is irrelevant on rings for which an improving move exists. -/
def request :=
  ((options T border).find? (passes T border test)).getD
    (Request.mk 0 [] (fun _ => false))

theorem request_spec (can : ∃ d, Kempe H c d ∧ test (border.map d) = true) :
    let q := request T border test
    q.scope = tagsOn T border q.partition ∧ passes T border test q = true := by
  obtain ⟨d,hd,h⟩ := can
  obtain ⟨x,hx,hp⟩ := options_complete T border test hd h
  cases eq : (options T border).find? (passes T border test) with
  | none => exact (List.find?_eq_none.mp eq _ hx hp).elim
  | some q =>
    have m := List.mem_of_find?_eq_some eq
    simp only [request,eq,Option.getD_some]
    refine ⟨?_,List.find?_some eq⟩
    have inv (t) (e : q ∈ requests T border t) : q.scope = tagsOn T border q.partition := by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
      rfl
    simp only [options,List.mem_append] at m
    rcases m with (m|m)|m <;> exact inv _ m

variable {α : Type} (as : List α) (r : α → Ring k) (lookup : α → List Color → Bool)

def deterministic : (Fin k → Color) × List α :=
  let q := fun a => request T (r a).border (lookup a)
  let t := majority q as
  let support := group q as t
  let todo := agenda q support
  let p := sparse q (fun i => incident q i support) todo todo.contains (fun _ => false)
  (move T t p, support.filter (fun a => accepts (q a) p))

theorem deterministic_ok (hc : Coloring H c)
    (can : ∀ a ∈ as, ∃ d, Kempe H c d ∧ lookup a ((r a).border.map d) = true) :
    let (d,bs) := deterministic T as r lookup
    Kempe H c d ∧ Coloring H d ∧ bs.Sublist as ∧ as.length ≤ factor * bs.length ∧
      ∀ a ∈ bs, lookup a ((r a).border.map d) = true := by
  let q := fun a => request T (r a).border (lookup a)
  let t := majority q as
  let support := group q as t
  let p := decisions q support
  have out : deterministic T as r lookup = (move T t p,survivors q as) := by
    change (move T t (sparse q (fun i => incident q i support) (agenda q support)
      (agenda q support).contains (fun _ => false)),
      support.filter (fun a => accepts (q a) (sparse q (fun i => incident q i support)
        (agenda q support) (agenda q support).contains (fun _ => false)))) = _
    rw [sparse_eq q support _ (fun _ => rfl) (agenda q support) (nodup_distinct _)]
    rfl
  rw [out]
  have ok := move_legal T t p hc
  have sub := survivors_sublist q as
  refine ⟨ok.1,ok.2,sub,survivors_size q as ?_,?_⟩
  · intro a ha
    have eq : (q a).scope = tagsOn T (r a).border (q a).partition :=
      (request_spec T _ _ (can a ha)).1
    rw [eq,tagsOn]
    apply Nat.le_trans (length_distinct _)
    rw [List.length_map,Ring.border,(r a).len]
    exact (r a).short
  · intro a ha
    obtain ⟨ht,hp⟩ := survivors_agree q as ha
    have ht' : (q a).partition = t := ht
    have spec := request_spec T _ _ (can a (sub.subset ha))
    have eq : (q a).scope = tagsOn T (r a).border t := spec.1.trans (by rw [← ht'])
    simp only [eq,tagsOn,mem_distinct] at hp
    rw [on_border T t (r a).border p (q a).want hp,← ht']
    exact spec.2

/-- A correct boundary lookup table for each target level suffices. One
request search per ring enumerates at most 3·2^18 candidates. -/
theorem lemma12_1 (levels : α → Nat)
    (table : ∀ a ∈ as, ∀ xs, lookup a xs = true ↔ Extendible (r a).g (levels a) xs)
    (hc : Coloring H c) (ex : ∀ a ∈ as, (r a).exterior H)
    (ok : ∀ a ∈ as, (r a).level (levels a + 1) c) :
    let (d,bs) := deterministic T as r lookup
    Kempe H c d ∧ Coloring H d ∧ bs.Sublist as ∧ as.length ≤ factor * bs.length ∧
      ∀ a ∈ bs, (r a).level (levels a) d := by
  have can : ∀ a ∈ as, ∃ d, Kempe H c d ∧ lookup a ((r a).border.map d) = true := by
    intro a ha
    have h := ok a ha
    rw [Ring.level,Extendible] at h
    rcases h with hl|hs
    · exact ⟨c,⟨flipOne,fun _ => false,by decide,by decide,fun _ _ _ _ => rfl,fun _ => rfl⟩,
        (table a ha _).mpr hl⟩
    · obtain ⟨d,hd,_,hm⟩ := hs H _ _ c (ex a ha).1 (ex a ha).2 hc rfl
      exact ⟨d,hd,(table a ha _).mpr hm⟩
  have spec := deterministic_ok T as r lookup hc can
  cases eq : deterministic T as r lookup with
  | mk d bs =>
    rw [eq] at spec
    obtain ⟨kempe,hd,sub,size,advance⟩ := spec
    exact ⟨kempe,hd,sub,size,fun a ha => (table a (sub.subset ha) _).mp (advance a ha)⟩

end DFlat.Simultaneous
