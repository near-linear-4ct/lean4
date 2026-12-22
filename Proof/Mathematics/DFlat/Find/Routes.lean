import DFlat.Find.Recognize

/-! Enumerate local maps by traversing the fixed patch. Each new label
is chosen among at most 12 neighbors of an already placed interior
vertex. Repeated vertices on the ring are allowed. -/
namespace DFlat.Find
open Trace Structure Plane Plane.Rotation

abbrev Instruction := Nat × Nat

def arcs (g : Patch) : List Instruction :=
  (vertices g).flatMap fun i => (neighbors g i).map (i,·)

def routes (g : Patch) : Nat → List Instruction
  | 0 => []
  | k+1 => routes g k ++ arcs g

def expand (seen : List Nat) : List Instruction → List Nat
  | [] => seen
  | p::ps =>
    if p.1 ∈ seen ∧ p.2 ∉ seen then expand (p.2::seen) ps else expand seen ps

variable {g : Patch} {i j k : Nat} {ps : List Instruction} {seen : List Nat}

theorem arcs_mem : (i,j) ∈ arcs g ↔ Internal g i ∧ adjacent g i j := by
  simp [arcs,mem_vertices,mem_neighbors]

theorem routes_mem (m : (i,j) ∈ routes g k) : Internal g i ∧ adjacent g i j := by
  induction k with
  | zero => simp [routes] at m
  | succ k ih =>
    rw [routes,List.mem_append] at m
    exact m.elim ih arcs_mem.mp

theorem expand_append (seen : List Nat) (a b : List Instruction) :
    expand seen (a++b) = expand (expand seen a) b := by
  induction a generalizing seen with
  | nil => rfl
  | cons p a ih =>
    simp only [List.cons_append,expand]
    split <;> exact ih _

theorem expand_le (seen) (ps) : seen ⊆ expand seen ps := by
  induction ps generalizing seen with
  | nil => exact List.Subset.refl _
  | cons p ps ih =>
    rw [expand]
    split
    · exact fun _ m => ih _ (List.mem_cons_of_mem _ m)
    · exact ih _

theorem expands (has : i ∈ seen) (m : (i,j) ∈ ps) : j ∈ expand seen ps := by
  induction ps generalizing seen with
  | nil => contradiction
  | cons p ps ih =>
    rw [expand]
    rcases List.mem_cons.mp m with rfl|mem
    · by_cases e : j ∈ seen
      · rw [ite_eq_right (fun h => h.2 e)]; exact expand_le _ _ e
      · rw [ite_eq_left ⟨has,e⟩]; exact expand_le _ _ List.mem_cons_self
    · split
      · exact ih (List.mem_cons_of_mem _ has) mem
      · exact ih has mem

theorem visited (path : Within g k i j) : i ∈ expand [j] (routes g k) := by
  induction path with
  | stay => exact expand_le _ _ List.mem_cons_self
  | step h e p ih =>
    rw [routes,expand_append]
    exact expands ih (arcs_mem.mpr ⟨p.first,e.symm⟩)

theorem visits_ring {s : Spoke} {l : List Spoke} (b : Belt g s l) (hj : j < g.ring) :
    ∃ i, Internal g i ∧ adjacent g i j := by
  have last (a : Nat) (l : List Nat) :
      (Outside.chain 0 l a).map Prod.snd = l ++ [0] := by
    induction l generalizing a with
    | nil => rfl
    | cons x l ih => simp [Outside.chain,ih]
  have h : j ∈ (sides s (l++[s])).map Prod.snd := by
    rw [b.boundary,last]
    by_cases z : j = 0
    · simp [z]
    · exact List.mem_append_left _ (List.mem_range'.mpr ⟨j-1,by omega,by omega⟩)
  have sub (x : Spoke) (ys : List Spoke) : (sides x ys).map Prod.snd ⊆ ys.map Prod.snd := by
    induction ys generalizing x with
    | nil => simp [sides]
    | cons y ys ih =>
      rw [sides,List.map_cons]
      split
      · exact fun _ h => List.mem_cons_of_mem _ (ih y h)
      · exact List.cons_subset_cons _ (ih y)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (sub _ _ h)
  have m := b.linked _ hy
  exact ⟨_,m.1,m.2.2⟩

theorem covers {s : Spoke} {l} (b : Belt g s l) (d : BoundedDiameter g 4)
    (hj : j < g.ring+g.inner) : j ∈ expand [s.1] (routes g 5) := by
  have root := (b.linked s (List.mem_append_right _ List.mem_cons_self)).1
  rw [routes,expand_append]
  by_cases lo : j < g.ring
  · obtain ⟨i,hi,h⟩ := visits_ring b lo
    exact expands (visited (d _ _ hi root)) (arcs_mem.mpr ⟨hi,h⟩)
  · exact expand_le _ _ (visited (d _ _ ⟨Nat.le_of_not_lt lo,hj⟩ root))

variable {n e f : Nat} {G : Rotation n e f}
abbrev MapV (n : Nat) := Nat → Fin (n+1)

def write (v : MapV n) (j : Nat) (y : Fin (n+1)) : MapV n :=
  fun i => if i=j then y else v i

def enumerate (r : G.Rows) (seen : List Nat) (v : MapV n) : List Instruction → List (MapV n)
  | [] => [v]
  | p::ps =>
    if p.1 ∈ seen ∧ p.2 ∉ seen then
      (r.boundedRow (v p.1)).flatMap fun d =>
        enumerate r (p.2::seen) (write v p.2 (G.head d)) ps
    else enumerate r seen v ps

theorem enum_bound (r : G.Rows) (v : MapV n) (nd : seen.Nodup)
    (range : ∀ i ∈ seen, i < k) (fits : ∀ p ∈ ps, p.2 < k) :
    (enumerate r seen v ps).length ≤ 12^(k-seen.length) := by
  induction ps generalizing seen v with
  | nil =>
    exact Nat.pow_pos (by decide)
  | cons p ps ih =>
    have rest : ∀ a ∈ ps, a.2 < k := fun _ h => fits _ (List.mem_cons_of_mem _ h)
    rw [enumerate]
    split
    next m =>
      have distinct := List.nodup_cons.mpr ⟨m.2,nd⟩
      have small : ∀ i ∈ p.2::seen, i < k := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl|h
        · exact fits _ List.mem_cons_self
        · exact range i h
      have le := distinct.length_le_of_subset (l₂ := List.range k)
        (fun _ h => List.mem_range.mpr (small _ h))
      rw [List.length_range,List.length_cons] at le
      have cost := Charge.flatBound (s:=r.boundedRow (v p.1))
        (fun d => enumerate r (p.2::seen) (write v p.2 (G.head d)) ps)
        (12^(k-(p.2::seen).length)) (fun d _ => ih _ distinct small rest)
      apply Nat.le_trans cost
      rw [List.length_cons,show k-seen.length = k-(seen.length+1)+1 by omega,Nat.pow_succ]
      exact Nat.mul_le_mul_left _ (r.boundedRow_le _)
    · exact ih _ nd range rest

end DFlat.Find
