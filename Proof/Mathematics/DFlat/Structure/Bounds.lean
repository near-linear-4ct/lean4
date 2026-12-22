import DFlat.Trace

/-!
Numerical parts of Lemma 3.2 for a patch. Vertex labels are zero based.
Distances use only internal vertices. Degrees count *all* distinct neighbors,
including vertices of the ring in the free completion.
-/
namespace DFlat.Structure
open Trace

def Internal (g : Patch) (v : Nat) : Prop :=
  g.ring ≤ v ∧ v < g.ring + g.inner

def vertices (g : Patch) := List.range' g.ring g.inner

@[simp] theorem mem_vertices {g : Patch} {v : Nat} :
    v ∈ vertices g ↔ Internal g v := by
  simp [vertices, Internal, List.mem_range']
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · intro h
    exact ⟨v-g.ring,by omega,by omega⟩

def adjacent (g : Patch) (u v : Nat) : Prop :=
  (u,v) ∈ g.edges ∨ (v,u) ∈ g.edges

def neighbors (g : Patch) (u : Nat) : List Nat :=
  g.edges.filterMap fun (a,b) =>
    if a == u then some b else if b == u then some a else none

def degree (g : Patch) (v : Nat) := (neighbors g v).length

theorem mem_neighbors {g : Patch} {u v : Nat} :
    v ∈ neighbors g u ↔ adjacent g u v := by
  simp only [neighbors,List.mem_filterMap,adjacent]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    split at e
    · simp_all
    · split at e <;> simp_all
  · rintro (h|h)
    · exact ⟨(u,v),h,by simp⟩
    · exact ⟨(v,u),h,by by_cases e : v = u <;> simp [e]⟩

/-- A walk of length at most k in the configuration, ignoring the ring. -/
inductive Within (g : Patch) : Nat → Nat → Nat → Prop where
  | stay {u k} : Internal g u → Within g k u u
  | step {u v w k} : Internal g u → adjacent g u v → Within g k v w → Within g (k+1) u w

variable {g : Patch} {u v w k : Nat}

theorem Within.first (h : Within g k u v) : Internal g u := by
  cases h with
  | stay i | step i => exact i

theorem Within.weaken (h : Within g k u v) {n : Nat} (le : k ≤ n) : Within g n u v := by
  induction h generalizing n with
  | stay i => exact .stay i
  | step i e _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step i e (ih (by omega))

theorem Within.trans {l : Nat} (a : Within g k u v) (b : Within g l v w) :
    Within g (k+l) u w := by
  induction a with
  | stay => exact b.weaken (by omega)
  | step i e _ ih =>
    rw [Nat.succ_add]
    exact .step i e (ih b)

theorem Within.symm (h : Within g k u v) : Within g k v u := by
  induction h with
  | stay i => exact .stay i
  | step i e h ih =>
    exact ih.trans (.step h.first (Or.symm e) (.stay i))

def Center (g : Patch) (k c : Nat) : Prop :=
  Internal g c ∧ ∀ v, Internal g v → Within g k c v

def BoundedDiameter (g : Patch) (k : Nat) : Prop :=
  ∀ u v, Internal g u → Internal g v → Within g k u v

theorem Center.diameter {c : Nat} (h : Center g k c) : BoundedDiameter g (k+k) :=
  fun u v hu hv => ((h.2 u hu).symm).trans (h.2 v hv)

def Size (g : Patch) : Prop := g.inner ≤ 19 ∧ g.ring ≤ 18

def Ordinary (g : Patch) : Prop :=
  ∃ c, Center g 2 c ∧ ∀ v, Internal g v → degree g v > 8 → v = c

def Exceptional (g : Patch) : Prop :=
  (∃ c, Center g 3 c) ∧ (¬ ∃ c, Center g 2 c) ∧
  (∀ v, Internal g v → degree g v = 5 ∨ degree g v = 7) ∧
  BoundedDiameter g 4

structure Bounds (i : Nat) (g : Patch) : Prop where
  size : Size g
  simple : ∀ v, Internal g v → (neighbors g v).Nodup ∧
    ∀ w, adjacent g v w → v ≠ w ∧ w < g.ring + g.inner
  limits : ∀ v, Internal g v → 5 ≤ degree g v ∧ degree g v ≤ 12
  ordinary : i ≠ 5059 → Ordinary g
  exceptional : i = 5059 → Exceptional g

theorem Bounds.diameter {i : Nat} (h : Bounds i g) : BoundedDiameter g 4 := by
  by_cases e : i = 5059
  · exact (h.exceptional e).2.2.2
  obtain ⟨_,h,_⟩ := h.ordinary e
  exact h.diameter

/-- The search is run only on internal starting vertices. -/
def walk (g : Patch) : Nat → Nat → Nat → Bool
  | 0, u, v => u == v
  | k+1, u, v => u == v || (neighbors g u).any fun w =>
      g.ring ≤ w && w < g.ring + g.inner && walk g k w v

theorem walk_iff (hu : Internal g u) : walk g k u v = true ↔ Within g k u v := by
  induction k generalizing u with
  | zero =>
    simp only [walk,beq_iff_eq]
    constructor
    · rintro rfl
      exact .stay hu
    · intro h
      cases h
      rfl
  | succ k ih =>
    simp only [walk,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,mem_neighbors,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (rfl|⟨w,e,hw,h⟩)
      · exact .stay hu
      · exact .step hu e ((ih hw).mp h)
    · intro h
      cases h with
      | stay => exact .inl rfl
      | step _ e p => exact .inr ⟨_,e,p.first,(ih p.first).mpr p⟩

def center (g : Patch) (k c : Nat) :=
  (vertices g).all fun v => walk g k c v

theorem center_iff (hu : Internal g u) : center g k u = true ↔ Center g k u := by
  simp [center,walk_iff hu,Center,hu]

def distinct : List Nat → Bool
  | [] => true
  | a :: xs => !xs.contains a && distinct xs

theorem distinct_iff (xs : List Nat) : distinct xs = true ↔ xs.Nodup := by
  induction xs <;> simp_all [distinct]

def validRow (g : Patch) (v : Nat) :=
  let ns := neighbors g v
  (distinct ns && ns.all (fun w => v != w && w < g.ring + g.inner)) &&
    (5 ≤ ns.length && ns.length ≤ 12)

theorem validRow_iff : validRow g v = true ↔
    ((neighbors g v).Nodup ∧ ∀ w, adjacent g v w → v ≠ w ∧ w < g.ring + g.inner) ∧
    (5 ≤ degree g v ∧ degree g v ≤ 12) := by
  simp [validRow,distinct_iff,mem_neighbors,degree]

def exceptional (g : Patch) :=
  let vs := vertices g
  vs.any (center g 3) && (!vs.any (center g 2) &&
  (vs.all (fun v => degree g v == 5 || degree g v == 7) &&
   vs.all (fun u => center g 4 u)))

theorem exceptional_sound (h : exceptional g = true) : Exceptional g := by
  simp only [exceptional,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    List.all_eq_true,mem_vertices,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨c,hc,ce⟩,no,deg,dia⟩ := h
  refine ⟨⟨c,(center_iff hc).mp ce⟩,?_,deg,?_⟩
  · rintro ⟨d,hd⟩
    have eq : (vertices g).any (center g 2) = true := List.any_eq_true.mpr
      ⟨d,mem_vertices.mpr hd.1,(center_iff hd.1).mpr hd⟩
    simp [eq] at no
  · exact fun a b ha hb => ((center_iff ha).mp (dia a ha)).2 b hb

def check (i : Nat) (g : Patch) (c : Nat) :=
  (g.inner ≤ 19 && g.ring ≤ 18) &&
    ((vertices g).all (validRow g) &&
    (if i == 5059 then exceptional g else
      (g.ring ≤ c && c < g.ring + g.inner) &&
       (center g 2 c && (vertices g).all (fun v => degree g v ≤ 8 || v == c))))

theorem check_sound {i c : Nat} (h : check i g c = true) : Bounds i g := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    validRow_iff,mem_vertices,beq_iff_eq] at h
  obtain ⟨s,r,b⟩ := h
  refine ⟨s,fun v hv => (r v hv).1,fun v hv => (r v hv).2,?_,?_⟩
  · intro hi
    simp only [ite_eq_right hi,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,mem_vertices,
      Bool.or_eq_true,beq_iff_eq] at b
    exact ⟨c,(center_iff b.1).mp b.2.1,fun v hv d =>
      (b.2.2 v hv).resolve_left (Nat.not_le.mpr d)⟩
  · intro hi
    rw [ite_eq_left hi] at b
    exact exceptional_sound b


def FromIndex (i : Nat) (xs : List Patch) :=
  ∀ (j : Nat) (h : j < xs.length), Bounds (i+j) xs[j]

def batch : Nat → List Patch → List Nat → Bool
  | _, [], [] => true
  | i, x::xs, c::cs => check i x c && batch (i+1) xs cs
  | _, _, _ => false

theorem batch_sound {xs : List Patch} {i : Nat} (cs : List Nat)
    (ok : batch i xs cs = true) : FromIndex i xs := by
  induction xs generalizing i cs with
  | nil => simp [FromIndex]
  | cons x xs ih =>
    cases cs with
    | nil => simp [batch] at ok
    | cons c cs =>
      simp only [batch,Bool.and_eq_true] at ok
      intro j hj
      cases j with
      | zero => exact check_sound ok.1
      | succ j =>
        rw [List.getElem_cons_succ,show i+j.succ = i+1+j by omega]
        exact ih cs ok.2 j _

theorem combine {i j : Nat} {xs ys : List Patch} (a : FromIndex i xs)
    (b : FromIndex j ys) (len : i + xs.length = j) : FromIndex i (xs ++ ys) := by
  intro k hk
  by_cases h : k < xs.length
  · rw [List.getElem_append_left h]
    exact a k h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h),show i+k = j+(k-xs.length) by omega]
    exact b _ _

end DFlat.Structure
