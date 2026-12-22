import DFlat.Cartwheel.Words

/-! Cyclic symmetry reduction for centers of degrees seven through ten.
Minimize over valid cyclic numberings themselves. No unproved
symmetry claim about a precomputed list of wheels is necessary. -/
namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation

def rank (w : List Nat) := w.foldl (fun t x => 10*t + x) 0

def rotate1 {α : Type} (xs : List α) := xs.drop 1 ++ xs.take 1

def least (r : Nat) (w : List Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (r ≤ rank w) && least r (rotate1 w) n

def canonical (w : List Nat) := least (rank w) w w.length

def bucket (d a b c : Nat) : List (List Nat) :=
  let fuel := 60-5*d
  let z := loss a b c
  if z ≤ fuel then
    ((tails a b (d-3) b c (fuel-z)).map (fun l => a::b::c::l)).filter canonical
  else []

def successor (d i : Nat) := if i = 0 then 0 else if i = d then 1 else i+1

variable {n e f d : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v : Nat → Fin (n+1)}

def Numbering (t : G.Triangulated) (x : Fin (n+1)) (d : Nat) (v : Nat → Fin (n+1)) :=
  v 0 = x ∧ ((Wheel.rim d).map v).Perm (t.graph.nb x) ∧
  ∀ p ∈ turns (Wheel.rim d), Turn G x (v p.1) (v p.2)

private theorem rotated {α : Type} (v : Nat → α) (small : d=7 ∨ d=8 ∨ d=9 ∨ d=10) :
    (Wheel.rim d).map (v ∘ successor d) = rotate1 ((Wheel.rim d).map v) := by
  have eq : (Wheel.rim d).map (successor d) = rotate1 (Wheel.rim d) := by
    rcases small with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [← List.map_map,eq]
  simp only [rotate1,List.map_append,List.map_drop,List.map_take]

private theorem Numbering.next (h : Numbering t x d v) (small : d=7 ∨ d=8 ∨ d=9 ∨ d=10) :
    Numbering t x d (v ∘ successor d) := by
  refine ⟨h.1,?_,?_⟩
  · rw [rotated _ small]
    exact (List.perm_append_comm.trans (by rw [List.take_append_drop])).trans h.2.1
  · intro p hp
    have ok : (turns (Wheel.rim d)).all (fun p =>
        (turns (Wheel.rim d)).contains (successor d p.1,successor d p.2)) = true := by
      rcases small with rfl|rfl|rfl|rfl <;> decide +kernel
    exact h.2.2 _ (List.contains_iff_mem.mp (List.all_eq_true.mp ok p hp))

private theorem minimize {α : Type} (f : α → Nat) (P : α → Prop) (has : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a,m⟩ := has
  suffices ∀ k, ∀ a, P a → f a = k → ∃ b, P b ∧ ∀ c, P c → f b ≤ f c from this _ _ m rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u p eq
    by_cases better : ∃ v, P v ∧ f v < k
    · obtain ⟨v,p,lt⟩ := better
      exact ih _ lt _ p rfl
    · exact ⟨u,p,fun b m => eq.symm ▸ Nat.le_of_not_gt (fun gt => better ⟨b,m,gt⟩)⟩

theorem normalize (t : G.Triangulated) (small : d=7 ∨ d=8 ∨ d=9 ∨ d=10)
    (dg : t.graph.degree x = d) :
    ∃ v, Numbering t x d v ∧ canonical ((Wheel.rim d).map (stamp t ∘ v)) = true := by
  let w := fun u : Nat → Fin (n+1) => (Wheel.rim d).map (stamp t ∘ u)
  have has : ∃ v, Numbering t x d v := by
    have ne : ∃ y, G.H x y := by
      change (t.graph.nb x).length = d at dg
      cases h : t.graph.nb x with
      | nil => rw [h,List.length_nil] at dg; omega
      | cons y ys => exact ⟨y,(t.adjacency _ _).mp (by simp [h])⟩
    obtain ⟨_,e⟩ := ne
    obtain ⟨v,h,_,perm,turn⟩ := enumerate t dg (by omega) e
    exact ⟨v,h,perm,turn⟩
  obtain ⟨v,h,minimal⟩ := minimize (rank ∘ w) _ has
  have all (k) (u) (ok : Numbering t x d u) : least (rank (w v)) (w u) k = true := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [least,Bool.and_eq_true]
      refine ⟨decide_eq_true (minimal u ok),?_⟩
      unfold w
      rw [← rotated _ small]
      exact ih _ (ok.next small)
  exact ⟨v,h,all _ v h⟩

private theorem regroup {w : List Nat} (small : d = 9 ∨ d = 10) (len : w.length = d)
    (ok : canonical w = true) (mem : w ∈ words d (60-5*d)) :
    ∃ a ∈ alphabet, ∃ b ∈ alphabet, ∃ c ∈ alphabet, w ∈ bucket d a b c := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
  obtain ⟨l,m,rfl⟩ := List.mem_map.mp h
  cases l with
  | nil => simp at len; omega
  | cons c l =>
    have h := tails_iff.mp m
    rw [List.length_cons,List.cons_subset,cost] at h
    refine ⟨a,ha,b,hb,c,h.2.1.1,?_⟩
    unfold bucket
    simp only [ite_eq_left (show loss a b c ≤ 60-5*d by omega)]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,tails_iff.mpr
      ⟨by omega,h.2.1.2,by omega⟩,rfl⟩,ok⟩

theorem representatives (t : G.Triangulated) (hd : d=9 ∨ d=10)
    (dg : t.graph.degree x = d)
    (bound : BoundedAt t x) (five : ∀ y, G.H x y → phi t y x ≤ 5)
    (lo : ∀ y, G.H x y → 5 ≤ t.graph.degree y)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    ∃ v, Numbering t x d v ∧
      ∃ a ∈ alphabet, ∃ b ∈ alphabet, ∃ c ∈ alphabet,
        (Wheel.rim d).map (stamp t ∘ v) ∈ bucket d a b c := by
  obtain ⟨v,h,ok⟩ := normalize t (.inr (.inr hd)) dg
  have m := covered_order dg (by omega) bound five lo pos h.2.1 h.2.2
  exact ⟨v,h,regroup hd (by simp [Wheel.rim]) ok m⟩

end DFlat.Cartwheel
