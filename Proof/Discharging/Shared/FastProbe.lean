import FasterMeets

namespace DFlat.Cartwheel.Cover.FastProbe
open Plane Rules Rules.Wheel Structure ChartPacked
open PackedRows (Prepared)
open Adj (nth)

structure Images where
  size : Nat
  bits : Nat

def Images.value (l : Images) (i : Nat) := (l.bits >>> (6*i)) % 64
def Images.lookup (l : Images) (i : Nat) := if i < l.size then l.value i else 0
def Images.materialize (l : Images) := (List.range l.size).map l.value

def evidence (p : Prepared) (l : Images) : Probe.Evidence :=
  ⟨p.row.id, ⟨l.materialize,p.orders⟩⟩

theorem lookup_eq (p : Prepared) (l : Images) (i : Nat) :
    l.lookup i = (evidence p l).copy.atV i := by
  simp only [Images.lookup, Copy.atV, evidence, Images.materialize, List.getElem?_map]
  by_cases h : i < l.size <;> simp [h]

def containsPair (a b : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, bits => ((bits % 64 == a) && ((bits >>> 6) % 64 == b)) ||
      containsPair a b n (bits >>> 12)

def containsEdge (a : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, bits => ((bits % 64 == a) || ((bits >>> 6) % 64 == a)) ||
      containsEdge a n (bits >>> 12)

theorem containsPair_eq (a b n bits : Nat) :
    containsPair a b n bits = (chartPairs n bits).contains (a,b) := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    simp only [containsPair, chartPairs, List.contains_cons, ih]
    have same : ((a,b) == (bits % 64, (bits >>> 6) % 64)) =
        ((bits % 64 == a) && ((bits >>> 6) % 64 == b)) := by
      change ((a == bits % 64) && (b == (bits >>> 6) % 64)) = _
      rw [show (a == bits % 64) = (bits % 64 == a) from BEq.comm,
        show (b == (bits >>> 6) % 64) = ((bits >>> 6) % 64 == b) from BEq.comm]
    rw [same]

theorem containsEdge_eq (a n bits : Nat) :
    containsEdge a n bits = (chartPairs n bits).any (fun (x,y) => x == a || y == a) := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih => simp only [containsEdge, chartPairs, List.any_cons, ih]

def field (c : Chart) (i : Nat) := if i < c.size then (c.packed >>> (c.width*i)) % 2^c.width else 0
def edge (c : Chart) (i a : Nat) :=
  let x := field c i
  containsEdge a (x%64) (x >>> 6)
def pair (c : Chart) (i a b : Nat) :=
  let x := field c i
  containsPair a b (x%64) (x >>> 6)

theorem edge_eq (c : Chart) (i a : Nat) :
    edge c i a = (find c i).any (fun (x,y) => x == a || y == a) := by
  by_cases h : i < c.size <;> simp [edge, field, h, find, ChartPacked.read, containsEdge_eq, chartPairs]

theorem pair_eq (c : Chart) (i a b : Nat) :
    pair c i a b = (find c i).contains (a,b) := by
  by_cases h : i < c.size <;> simp [pair, field, h, find, ChartPacked.read, containsPair_eq, chartPairs]

def test (p : Prepared) (l : Images) (chart : Chart) (i : Nat) :=
  let g := p.row.patch
  let r := Star.row g p.orders i
  let ns := nth p.row.adjacency.rows i
  let present := fun k => l.lookup k != 0
  let addr := fun k => l.lookup k - 1
  let z := addr i
  present i && distinct r && r.all ns.contains &&
    ns.all r.contains && r.any present &&
    decide (((turns r).filter fun q => present q.1 && !(present q.2)).length ≤ 1) &&
    (r.all fun j => !(present j) || edge chart z (addr j)) &&
    (turns r).all (fun q => !(present q.1 && present q.2) || pair chart z (addr q.1) (addr q.2))

theorem test_eq (p : Prepared) (l : Images) (chart : Chart) :
    test p l chart = testWith (nth p.row.adjacency.rows) chart p.row.patch (evidence p l) := by
  funext i
  simp only [test, testWith, edge_eq, pair_eq, lookup_eq p l, Probe.present, Probe.addr, evidence]
  rfl

def needs (p : Prepared) (l : Images) :=
  (vertices p.row.patch).map fun i => (l.lookup i - 1, (Star.row p.row.patch p.orders i).length)

theorem needs_eq (p : Prepared) (l : Images) :
    needs p l = Probe.needs p.row.patch (evidence p l) := by
  simp only [needs, Probe.needs, Probe.addr, lookup_eq p l]
  rfl

def fits (k : Key) (l : Images) (p : Prepared) (chart : Chart) :=
  (k.base == chart.word) &&
  (vertices p.row.patch).all (test p l chart) &&
  (needs p l).all (FasterMeets.meetsIndexed k chart)

theorem fits_sound {k : Key} {l : Images} {p : Prepared} {chart : Chart}
    (ok : fits k l p chart = true) : Cover.fits k (evidence p l) = true := by
  apply fits_of_explicit (r := p.row.toProbeRow)
  have explicit_eq := Adj.fitsAdj_eq k (evidence p l) p.row
  rw [← explicit_eq]
  apply PackedRows.fitsChart_sound (chart := chart)
  simp only [fits, Bool.and_eq_true] at ok
  obtain ⟨⟨word,rows⟩,requirements⟩ := ok
  have w := beq_iff_eq.mp word
  rw [test_eq] at rows
  rw [needs_eq, FasterMeets.meetsIndexed_eq w] at requirements
  simp only [PackedRows.fitsChart, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨rfl,w⟩,rfl⟩, rows⟩,requirements⟩

def check : List Key → List Images → List Prepared → List Chart → Bool
  | [], [], [], [] => true
  | k::ks, m::ms, r::rs, c::cs => fits k m r c && check ks ms rs cs
  | _, _, _, _ => false

theorem checked {ks : List Key} (ms : List Images) (rs : List Prepared) (cs : List Chart)
    (ok : check ks ms rs cs = true) : Packed ks := by
  apply table_sound (rs.zipWith evidence ms)
  induction ks generalizing ms rs cs with
  | nil => cases ms <;> cases rs <;> cases cs <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ms <;> cases rs <;> cases cs
    all_goals try contradiction
    next m ms r rs c cs =>
      obtain ⟨thisRow, remaining⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨fits_sound thisRow, ih ms rs cs remaining⟩

end DFlat.Cartwheel.Cover.FastProbe
