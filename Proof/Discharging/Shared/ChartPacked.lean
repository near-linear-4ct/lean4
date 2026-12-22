import FastChartRows
import CompactChart

namespace DFlat.Cartwheel.Cover.ChartPacked
open Plane Rules Rules.Wheel Structure Trace
open Adj (nth)

def read (width packed i : Nat) : List (Nat × Nat) :=
  let field := (packed >>> (width*i)) % 2^width
  chartPairs (field%64) (field >>> 6)

structure Chart where
  word : List Nat
  size : Nat
  width : Nat
  packed : Nat
  agrees : (List.range size).map (read width packed) = FastChartRows.buckets (Fan.triangles word)

def find (c : Chart) (i : Nat) := if i < c.size then read c.width c.packed i else []

def unpack (c : Chart) : FastChartRows.Chart :=
  ⟨c.word, (List.range c.size).map (read c.width c.packed), c.agrees⟩

theorem find_eq (c : Chart) (i : Nat) : find c i = FastChartRows.find (unpack c) i := by
  simp only [find, FastChartRows.find, FastChartRows.atIndex, unpack, List.getElem?_map]
  by_cases h : i < c.size <;> simp [h]

def testWith (ns : Nat → List Nat) (chart : Chart)
    (g : Patch) (m : Probe.Evidence) (i : Nat) :=
  let r := Star.row g m.copy.orders i
  let z := Probe.addr m i
  Probe.present m i && distinct r && r.all (fun j => (ns i).contains j) &&
    (ns i).all r.contains && r.any (Probe.present m) &&
    decide (((turns r).filter fun p => Probe.present m p.1 && !(Probe.present m p.2)).length ≤ 1) &&
    (r.all fun j => !(Probe.present m j) || (find chart z).any (fun (a,b) =>
      a == Probe.addr m j || b == Probe.addr m j)) &&
    (turns r).all (fun p => !(Probe.present m p.1 && Probe.present m p.2) ||
      (find chart z).contains (Probe.addr m p.1,Probe.addr m p.2))

theorem testWith_eq (g : Patch) (ns : Nat → List Nat) (m : Probe.Evidence) (chart : Chart) (i : Nat) :
    testWith ns chart g m i = Adj.testWith ns g m (Fan.triangles chart.word) i := by
  change _ = Adj.testWith ns g m (Fan.triangles (unpack chart).word) i
  rw [← FastChartRows.testWith_eq g ns m (unpack chart) i]
  simp only [testWith, FastChartRows.testWith, find_eq]

end DFlat.Cartwheel.Cover.ChartPacked
