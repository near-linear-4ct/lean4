import DFlat.Cartwheel.Energy
import DFlat.Rules.RimBound

/-! Enumerate the degree words surviving the initial charge bound.
Only the preceding two degrees and the two starting degrees influence
the cost of completing a suffix. The last two terms wrap around. -/
namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation

def alphabet := [5,6,7,8,9]

theorem letter {v : Nat} (lo : 5 ≤ v) (hi : v ≤ 9) : v ∈ alphabet := by
  simp [alphabet]; omega

def loss (a b c : Nat) := 5 - rimBound a b c

def cost (a b : Nat) : Nat → Nat → List Nat → Nat
  | x, y, [] => loss x y a + loss y a b
  | x, y, z::zs => loss x y z + cost a b y z zs

def tails (a b : Nat) : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, x, y, fuel => if loss x y a + loss y a b ≤ fuel then [[]] else []
  | k+1, x, y, fuel => alphabet.flatMap fun z =>
      if loss x y z ≤ fuel then (tails a b k y z (fuel-loss x y z)).map (z::·) else []

def words (k fuel : Nat) := alphabet.flatMap fun a =>
  alphabet.flatMap fun b => (tails a b (k-2) a b fuel).map (fun xs => a::b::xs)

theorem tails_iff {a b k x y fuel : Nat} {l : List Nat} :
    l ∈ tails a b k x y fuel ↔ l.length = k ∧ l ⊆ alphabet ∧ cost a b x y l ≤ fuel := by
  induction k generalizing l x y fuel with
  | zero =>
    rw [tails]
    cases l <;> split <;> simp_all [cost]
  | succ k ih =>
    rw [tails,List.mem_flatMap]
    cases l with
    | nil =>
      constructor
      · rintro ⟨_,_,m⟩
        split at m <;> simp at m
      · simp
    | cons z l =>
      constructor
      · rintro ⟨c,hc,m⟩
        split at m
        · obtain ⟨t,ht,eq⟩ := List.mem_map.mp m
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain ⟨len,sub,bound⟩ := ih.mp ht
          rw [List.length_cons,List.cons_subset,cost]
          exact ⟨by omega,⟨hc,sub⟩,by omega⟩
        · contradiction
      · rw [List.length_cons,List.cons_subset,cost]
        rintro ⟨len,⟨hz,hs⟩,bound⟩
        refine ⟨z,hz,?_⟩
        simp only [ite_eq_left (show loss x y z ≤ fuel by omega)]
        exact List.mem_map.mpr ⟨l,ih.mpr ⟨by omega,hs,by omega⟩,rfl⟩

theorem survives {a b fuel : Nat} {l : List Nat} (valid : a::b::l ⊆ alphabet)
    (low : cost a b a b l ≤ fuel) : a::b::l ∈ words (l.length+2) fuel := by
  rw [List.cons_subset,List.cons_subset] at valid
  exact List.mem_flatMap.mpr ⟨a,valid.1,List.mem_flatMap.mpr ⟨b,valid.2.1,
    List.mem_map.mpr ⟨l,tails_iff.mpr ⟨by omega,valid.2.2,low⟩,rfl⟩⟩⟩

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)}

def stamp (t : G.Triangulated) (v : Fin (n+1)) := min (t.graph.degree v) 9

def BoundedAt (t : G.Triangulated) (x : Fin (n+1)) :=
  ∀ a b c, Turn G x a b → Turn G x b c →
    phi t b x ≤ (rimBound (stamp t a) (stamp t b) (stamp t c) : Int)

private theorem cost_le {x : Fin (n+1)} (bound : BoundedAt t x)
    (five : ∀ y, G.H x y → phi t y x ≤ 5)
    {a b y z : Fin (n+1)} (start : Turn G x a b)
    (edge : Turn G x y z) {l : List (Fin (n+1))}
    (h : ∀ p ∈ (z::l).zip (l++[a]), Turn G x p.1 p.2) :
    (cost (stamp t a) (stamp t b) (stamp t y) (stamp t z) (l.map (stamp t)) : Int) ≤
      ((z::l).map (deficit t x)).sum + deficit t x a := by
  have one {i j k} (ij : Turn G x i j) (jk : Turn G x j k) :
      (loss (stamp t i) (stamp t j) (stamp t k) : Int) ≤ deficit t x j := by
    have bnd := bound _ _ _ ij jk
    have cap := five j jk.edge
    unfold loss deficit
    omega
  induction l generalizing y z with
  | nil =>
    have step : Turn G x z a := h (z,a) (by simp)
    simp only [List.map_nil,cost,List.map_cons,List.sum_cons,List.sum_nil,Int.natCast_add]
    have := one edge step
    have := one step start
    omega
  | cons u l ih =>
    rw [List.cons_append,List.zip_cons_cons] at h
    have step : Turn G x z u := h _ List.mem_cons_self
    have bnd := one edge step
    have lo := ih step (fun p hp => h _ (List.mem_cons_of_mem _ hp))
    rw [List.map_cons,cost,Int.natCast_add,List.map_cons,List.sum_cons]
    omega
theorem covered_order {k} (d : t.graph.degree x = k) (large : 9 ≤ k)
    (bound : BoundedAt t x) (five : ∀ y, G.H x y → phi t y x ≤ 5)
    (lo : ∀ y, G.H x y → 5 ≤ t.graph.degree y)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) {v : Nat → Fin (n+1)}
    (perm : ((Wheel.rim k).map v).Perm (t.graph.nb x))
    (steps : ∀ p ∈ turns (Wheel.rim k), Turn G x (v p.1) (v p.2)) :
    ((Wheel.rim k).map (stamp t ∘ v)) ∈ words k (60-5*k) := by
  have sz : (Wheel.rim k).length = k := by simp [Wheel.rim]
  have bnd := budget perm pos (by omega)
  rw [sz] at bnd
  have letters : ((Wheel.rim k).map (stamp t ∘ v)) ⊆ alphabet := by
    intro a h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := lo _ ((t.adjacency _ _).mp (perm.mem_iff.mp (List.mem_map_of_mem hi)))
    apply letter <;> simp [stamp] <;> omega
  generalize Wheel.rim k = is at letters steps sz bnd ⊢
  obtain _|⟨a,_|⟨b,l⟩⟩ := is <;> simp only [List.length_nil,List.length_cons] at sz
  · omega
  · omega
  have pair : Turn G x (v a) (v b) := steps (a,b) (by simp [turns])
  have last : ∀ p ∈ (v b :: l.map v).zip (l.map v ++ [v a]), Turn G x p.1 p.2 := by
    have aux : ∀ xs ys : List Nat, (∀ p ∈ xs.zip ys, Turn G x (v p.1) (v p.2)) →
        ∀ p ∈ (xs.map v).zip (ys.map v), Turn G x p.1 p.2 := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rintro (_|⟨j,ys⟩) h p hp
        · simp at hp
        · rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
          rcases hp with rfl|hp
          · exact h _ List.mem_cons_self
          · exact ih ys (fun _ h' => h _ (List.mem_cons_of_mem _ h')) p hp
    have z := aux (b::l) (l++[a]) (fun p h => steps _ (List.mem_cons_of_mem _ h))
    simpa using z
  have low := cost_le bound five pair pair last
  rw [List.map_cons,List.sum_cons,List.map_map] at low
  rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons] at bnd
  rw [List.map_map] at low
  change _ + (_ + (l.map (deficit t x ∘ v)).sum) ≤ _ at bnd
  rw [List.map_cons,List.map_cons] at letters ⊢
  have h : cost (stamp t (v a)) (stamp t (v b)) (stamp t (v a)) (stamp t (v b))
      (l.map (stamp t ∘ v)) ≤ 60 - 5*k := by omega
  have ok := survives letters h
  rw [List.length_map,show l.length+2=k by omega] at ok
  exact ok

/-- Every possible ordered degree word occurs in the finite search.
The first neighbor is arbitrary. Its choice does not restrict the
orientation or require any symmetry convention. -/
theorem covered {k} (d : t.graph.degree x = k) (large : 9 ≤ k) (small : k ≤ 11)
    (bound : BoundedAt t x) (five : ∀ y, G.H x y → phi t y x ≤ 5)
    (lo : ∀ y, G.H x y → 5 ≤ t.graph.degree y)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) {y} (m : G.H x y) :
    ∃ v : Nat → Fin (n+1), v 0 = x ∧ v 1 = y ∧
      ((Wheel.rim k).map v).Perm (t.graph.nb x) ∧
      (∀ p ∈ turns (Wheel.rim k), Turn G x (v p.1) (v p.2)) ∧
      ((Wheel.rim k).map (stamp t ∘ v)) ∈ words k (60-5*k) := by
  obtain ⟨v,v0,v1,perm,steps⟩ := enumerate t d small m
  refine ⟨v,v0,v1,perm,steps,?_⟩
  exact covered_order d large bound five lo pos perm steps

end DFlat.Cartwheel
