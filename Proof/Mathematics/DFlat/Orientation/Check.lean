import DFlat.Orientation.Order

/-! An oriented spanning forest of the inner faces of a triangulated disk.
The initial known faces are exactly the triangles witnessed by the
cyclic list of spokes. A move consumes no assumptions from a generator:
it names one previously known face and the opposite common neighbor. -/
namespace DFlat.Orientation
open Plane Plane.Rotation Structure Trace
abbrev Face := Nat × Nat × Nat
abbrev Move := Nat × Nat × Nat × Nat

def cyclic (a b c : Nat) : Face :=
  if a ≤ b ∧ a ≤ c then (a,b,c) else if b ≤ c then (b,c,a) else (c,a,b)

def value (a b c : Nat) := (a*64+b)*64+c

private theorem inject {a b c i j k : Nat} (hb : b < 64) (hc : c < 64)
    (hj : j < 64) (hk : k < 64) (h : value a b c = value i j k) :
    (a,b,c) = (i,j,k) := by
  unfold value at h
  simp only [Prod.mk.injEq]
  omega

def valid (t : Face) := t.2.1 < 64 && t.2.2 < 64 && t.1 < 64

def index (t : Face) := value t.1 t.2.1 t.2.2
def insert (bits : Nat) (t : Face) : Nat :=
  if valid t then bits ||| (2 ^ index t) else bits
def seen (bits : Nat) (t : Face) := valid t && bits.testBit (index t)

def seed : Spoke → List Spoke → Nat → Nat
  | _, [], b => b
  | x, y::l, b =>
    seed y l (insert b (cyclic x.1 x.2 (if x.2 = y.2 then y.1 else y.2)))

def propagate (g : Patch) (rs : Rows) : List Move → Nat → Option Nat
  | [], b => some b
  | (i,j,k,l)::ms,b =>
    let c := common g rs i j
    if inside g i && inside g j && (row g rs i).contains j &&
       c.contains k && c.contains l && k != l && seen b (cyclic i j k) then
      propagate g rs ms (insert b (cyclic j i l))
    else none

def covers (g : Patch) (rs : Rows) (bits : Nat) :=
  (vertices g).all fun i =>
    (Rules.turns (row g rs i)).all fun t => seen bits (cyclic i t.1 t.2)

def check (g : Patch) (rs : Rows) (s : Spoke) (l : List Spoke) (ms : List Move) :=
  checkRows g rs && (checkEdges g rs &&
    match propagate g rs ms (seed s (l++[s]) 0) with
    | some bits => covers g rs bits
    | none => false)

variable {n e f : Nat} {G : Rotation n e f} {g : Patch} {v : Nat → Fin (n+1)}
    {rs : Rows} {bits next : Nat} {i j k : Nat}

def At (G : Rotation n e f) (v : Nat → Fin (n+1)) (t : Face) :=
  G.Triangle (v t.1) (v t.2.1) (v t.2.2)

private theorem cycle_iff (m : Geometry g G v) :
    At G v (cyclic i j k) ↔ G.Triangle (v i) (v j) (v k) := by
  unfold cyclic
  split
  · exact Iff.rfl
  split
  · exact ⟨fun h => rotate m (rotate m h), rotate m⟩
  · exact ⟨rotate m,fun h => rotate m (rotate m h)⟩

def Known (G : Rotation n e f) (v : Nat → Fin (n+1)) (bits : Nat) :=
  ∀ t, seen bits t = true → At G v t

private theorem Known.add (p : Known G v bits) {a : Face} (h : At G v a) :
    Known G v (insert bits a) := by
  unfold insert
  split
  · next good =>
    intro t ht
    obtain ⟨ok,right⟩ := Bool.and_eq_true_iff.mp ht
    rw [Nat.testBit_or,Nat.testBit_two_pow] at right
    rcases Bool.or_eq_true_iff.mp right with old|fresh
    · exact p t (Bool.and_eq_true_iff.mpr ⟨ok,old⟩)
    have eq : a = t := by
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at good ok
      exact inject good.1.1 good.1.2 ok.1.1 ok.1.2 (of_decide_eq_true fresh)
    exact eq ▸ h
  exact p

theorem initial (m : Geometry g G v) {s : Spoke} {l : List Spoke}
    (p : G.Oriented v s l) (ok : Known G v bits) : Known G v (seed s l bits) := by
  induction l generalizing s bits with
  | nil => exact ok
  | cons a l ih =>
    rw [seed]
    exact ih p.2 (ok.add ((cycle_iff m).mpr p.1))

theorem propagate_ok (m : Geometry g G v) (o : Order g rs) (r : Regular g)
    {ms : List Move} (p : Known G v bits) (ok : propagate g rs ms bits = some next) :
    Known G v next := by
  induction ms generalizing bits with
  | nil => exact (Option.some.inj ok : bits = next) ▸ p
  | cons a ms ih =>
    obtain ⟨i,j,k,l⟩ := a
    rw [propagate] at ok
    dsimp only at ok
    split at ok
    · next good =>
      simp only [Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,inside_iff] at good
      obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,e⟩,a⟩,b⟩,ne⟩,old⟩ := good
      obtain ⟨ik,jk⟩ := (common_iff o hi hj).mp a
      obtain ⟨il,jl⟩ := (common_iff o hi hj).mp b
      have z := across m r hi hj ((o.adj i hi j).mp e) ik jk il jl ne
        ((cycle_iff m).mp (p _ old))
      exact ih (p.add ((cycle_iff m).mpr z)) ok
    contradiction

structure Checked (g : Patch) (rs : Rows) (s : Spoke) (l : List Spoke) : Prop where
  order : Order g rs
  regular : Regular g
  all : ∀ {n e f : Nat} {G : Rotation n e f} {v : Nat → Fin (n+1)},
    Geometry g G v → G.Oriented v s (l++[s]) → oriented g rs G v

theorem sound {s : Spoke} {l : List Spoke} (ms : List Move)
    (h : check g rs s l ms = true) : Checked g rs s l := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨a,b,c⟩ := h
  have order := checkRows_sound a
  have reg := checkEdges_sound order b
  refine ⟨order,reg,?_⟩
  intro n e f G v m p i hi t ht
  split at c
  · next bits ok =>
    have seenHere := List.all_eq_true.mp (List.all_eq_true.mp c _ (mem_vertices.mpr hi)) t ht
    have root := initial m p (bits:=0) (by simp [Known,seen])
    exact (cycle_iff m).mp (propagate_ok m order reg root ok _ seenHere)
  contradiction

end DFlat.Orientation
