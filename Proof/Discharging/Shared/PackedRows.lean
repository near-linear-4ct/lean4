import ChartPacked

namespace DFlat.Cartwheel.Cover.PackedRows
open Plane Rules Rules.Wheel Structure Trace
open Adj (nth)

open DFlat.Cartwheel.Cover.ChartPacked

structure Prepared where
  row : Adj.Row
  orders : Star.Rows
  checked : Adj.starWith (nth row.adjacency.rows) (nth row.adjacency.inside)
    row.patch orders row.spokes.1 row.spokes.2 = true

def fitsChart (k : Key) (m : Probe.Evidence) (p : Prepared) (chart : Chart) :=
  let r := p.row
  (m.id == r.id && k.base == chart.word && m.copy.orders == p.orders) &&
   (vertices r.patch).all (testWith (nth r.adjacency.rows) chart r.patch m) &&
  (Probe.needs r.patch m).all (meets k)

theorem fitsChart_sound {k : Key} {m : Probe.Evidence} {p : Prepared} {chart : Chart}
    (ok : fitsChart k m p chart = true) : Adj.fitsAdj k m p.row = true := by
  simp only [fitsChart, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨id, word⟩, orders⟩, test⟩, meets⟩ := ok
  have tests_eq := funext (testWith_eq p.row.patch (nth p.row.adjacency.rows) m chart)
  rw [tests_eq, ← word] at test
  simp only [Adj.fitsAdj, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨id, orders ▸ p.checked, test⟩, meets⟩

def checkChart : List Key → List Probe.Evidence → List Prepared → List Chart → Bool
  | [], [], [], [] => true
  | k::ks, m::ms, r::rs, c::cs => fitsChart k m r c && checkChart ks ms rs cs
  | _, _, _, _ => false

theorem checkedChart {ks : List Key} (ms : List Probe.Evidence) (rs : List Prepared) (cs : List Chart)
    (ok : checkChart ks ms rs cs = true) : Packed ks := by
  apply Adj.checkedAdj ms (rs.map Prepared.row)
  induction ks generalizing ms rs cs with
  | nil => cases ms <;> cases rs <;> cases cs <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ms <;> cases rs <;> cases cs
    all_goals try contradiction
    next m ms r rs c cs =>
      obtain ⟨thisRow, remaining⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨fitsChart_sound thisRow, ih ms rs cs remaining⟩

end DFlat.Cartwheel.Cover.PackedRows
