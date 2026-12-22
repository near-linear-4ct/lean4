import FastTable

namespace DFlat.Cartwheel.Cover.Adj
open Plane Rules Rules.Wheel Structure Trace

def pushNeighbor : Nat → Nat → List (List Nat) → List (List Nat)
  | 0, v, [] => [[v]]
  | 0, v, row::rest => (v::row)::rest
  | i+1, v, [] => []::pushNeighbor i v []
  | i+1, v, row::rest => row::pushNeighbor i v rest

def edgeRows : List (Nat × Nat) → List (List Nat)
  | [] => []
  | (a,b)::rest =>
    let tail := edgeRows rest
    if a == b then pushNeighbor a b tail
    else pushNeighbor a b (pushNeighbor b a tail)

def nth (rows : List (List Nat)) (i : Nat) := (rows[i]?).getD []

theorem nth_pushNeighbor {i j v : Nat} {rows : List (List Nat)} :
    nth (pushNeighbor i v rows) j = if j == i then v :: nth rows j else nth rows j := by
  induction i generalizing j rows with
  | zero => cases j <;> cases rows <;> rfl
  | succ i ih =>
    cases j with
    | zero => cases rows <;> rfl
    | succ j => cases rows <;> exact ih

theorem nth_edgeRows (es : List (Nat × Nat)) (i : Nat) :
    nth (edgeRows es) i =
      es.filterMap (fun (a,b) => if a == i then some b else if b == i then some a else none) := by
  induction es with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    simp only [edgeRows, List.filterMap_cons]
    by_cases eq : a = b
    · subst b
      simp only [beq_self_eq_true, ite_true, nth_pushNeighbor, ih]
      rw [show (i == a) = (a == i) from BEq.comm]
      split <;> rfl
    · have ne : (a == b) = false := beq_eq_false_iff_ne.mpr eq
      simp only [ne, Bool.false_eq_true, ite_false, nth_pushNeighbor, ih]
      rw [show (i == a) = (a == i) from BEq.comm, show (i == b) = (b == i) from BEq.comm]
      by_cases ia : (a == i) = true
      · have ib : (b == i) = false := beq_eq_false_iff_ne.mpr
          (by intro bi; exact eq ((beq_iff_eq.mp ia).trans bi.symm))
        simp only [ia, ib, ite_true, Bool.false_eq_true, ite_false]
      · have ia' : (a == i) = false := by cases h : (a == i) <;> simp_all
        simp only [ia', Bool.false_eq_true, ite_false]
        split <;> rfl

def interiorRow (g : Patch) (row : List Nat) :=
  row.filter fun x => g.ring ≤ x && x < g.ring + g.inner

structure Data (g : Patch) where
  rows : List (List Nat)
  inside : List (List Nat)
  rows_eq : rows = edgeRows g.edges
  inside_eq : inside = rows.map (interiorRow g)

theorem rows_sound {g : Patch} (a : Data g) (i : Nat) : nth a.rows i = neighbors g i := by
  rw [a.rows_eq]
  exact nth_edgeRows g.edges i

theorem inside_sound {g : Patch} (a : Data g) (i : Nat) : nth a.inside i = insideNeighbors g i := by
  rw [a.inside_eq]
  have outside : nth (a.rows.map (interiorRow g)) i = interiorRow g (nth a.rows i) := by
    unfold nth
    rw [List.getElem?_map]
    cases a.rows[i]? <;> rfl
  rw [outside, rows_sound a i]
  rfl

def reachWith (inside : Nat → List Nat) (g : Patch) (rs : Star.Rows) (k i j : Nat) : Nat → Bool
  | 0 => i == j
  | n+1 => i == j || (inside k).any (fun b =>
      Star.link g rs k i b && reachWith inside g rs k b j n)

def slotWith (inside : Nat → List Nat) (g : Patch) (rs : Star.Rows) (i j : Nat) : Bool :=
  if g.ring ≤ j then
    (Star.row g rs i).any fun k => Star.step g rs i j k && (Star.row g rs j).contains k
  else
    (inside j).all fun b => reachWith inside g rs j i b 3

def starWith (ns inside : Nat → List Nat) (g : Patch) (rs : Star.Rows) (a : Spoke) (l : List Spoke) : Bool :=
  ((vertices g).all fun i =>
    let row := Star.row g rs i
    (row.length == (ns i).length) && (row.any fun j => g.ring ≤ j) &&
      row.all (fun j => j < g.ring+g.inner && slotWith inside g rs i j)) &&
  (Star.orient g rs false a (l++[a]) || Star.orient g rs true a (l++[a]))

theorem reachWith_eq {g : Patch} {rs : Star.Rows} {k i j fuel : Nat} :
    reachWith (insideNeighbors g) g rs k i j fuel = Star.reach g rs k i j fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => simp only [reachWith,Star.reach,ih]

theorem starWith_eq {g : Patch} {rs : Star.Rows} {a : Spoke} {l : List Spoke} :
    starWith (neighbors g) (insideNeighbors g) g rs a l = Star.check g rs a l := by
  simp only [starWith, Star.check, Structure.degree, slotWith, Star.slot, reachWith_eq]

def testWith (ns : Nat → List Nat) (g : Patch) (m : Probe.Evidence) (tri : Triples) (i : Nat) :=
  let r := Star.row g m.copy.orders i
  let z := Probe.addr m i
  Probe.present m i && distinct r && r.all (fun j => (ns i).contains j) &&
    (ns i).all r.contains && r.any (Probe.present m) &&
    decide (((turns r).filter fun p => Probe.present m p.1 && !(Probe.present m p.2)).length ≤ 1) &&
    (r.all fun j => !(Probe.present m j) || tri.any (fun p => p.1 == z &&
      (p.2.1 == Probe.addr m j || p.2.2 == Probe.addr m j))) &&
    (turns r).all (fun p => !(Probe.present m p.1 && Probe.present m p.2) ||
      tri.contains (z,Probe.addr m p.1,Probe.addr m p.2))

structure Row extends ProbeRow where
  adjacency : Data patch

def fitsAdj (k : Key) (m : Probe.Evidence) (r : Row) :=
  m.id == r.id &&
  (starWith (nth r.adjacency.rows) (nth r.adjacency.inside) r.patch m.copy.orders r.spokes.1 r.spokes.2 &&
   (vertices r.patch).all (testWith (nth r.adjacency.rows) r.patch m (Fan.triangles k.base))) &&
  (Probe.needs r.patch m).all (meets k)

theorem fitsAdj_eq (k : Key) (m : Probe.Evidence) (r : Row) : fitsAdj k m r = fitsExplicit k m r.toProbeRow := by
  have rows_eq : nth r.adjacency.rows = neighbors r.patch := funext (rows_sound r.adjacency)
  have inside_eq : nth r.adjacency.inside = insideNeighbors r.patch := funext (inside_sound r.adjacency)
  simp only [fitsAdj, rows_eq, inside_eq, starWith_eq, fitsExplicit, Probe.check]
  rfl

def checkAdj : List Key → List Probe.Evidence → List Row → Bool
  | [], [], [] => true
  | k::ks, m::ms, r::rs => fitsAdj k m r && checkAdj ks ms rs
  | _, _, _ => false

theorem checkedAdj {ks : List Key} (ms : List Probe.Evidence) (rs : List Row)
    (ok : checkAdj ks ms rs = true) : Packed ks := by
  apply table_sound ms
  induction ks generalizing ms rs with
  | nil => cases ms <;> cases rs <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ms <;> cases rs
    all_goals try contradiction
    next m ms r rs =>
      obtain ⟨thisRow, remaining⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨fits_of_explicit (fitsAdj_eq k m r ▸ thisRow), ih ms rs remaining⟩

end DFlat.Cartwheel.Cover.Adj
