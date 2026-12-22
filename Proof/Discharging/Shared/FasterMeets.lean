import PackedRows

namespace DFlat.Cartwheel.Cover.FasterMeets
open Rules Rules.Wheel Structure ChartPacked
open PackedRows (Prepared)
open Adj (nth)

def tiedIndexed (k : Key) (chart : Chart) (i : Nat) :=
  (rim k.base.length).any fun a => get k.base a ≤ 8 &&
    (find chart a).any (fun (b,c) => b == i || c == i)

theorem tiedIndexed_eq {k : Key} {chart : Chart} (word : k.base = chart.word) (i : Nat) :
    tiedIndexed k chart i =
      (Fan.triangles k.base).any (fun p => (rim k.base.length).contains p.1 &&
        get k.base p.1 ≤ 8 && (p.2.1 == i || p.2.2 == i)) := by
  have mem_find {a b c : Nat} : (b,c) ∈ find chart a ↔ (a,b,c) ∈ Fan.triangles k.base := by
    rw [find_eq]
    have h := @FastChartRows.mem_find (ChartPacked.unpack chart) a b c
    simpa only [ChartPacked.unpack, ← word] using h
  apply Bool.eq_iff_iff.mpr
  simp only [tiedIndexed, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,low,⟨⟨b,c⟩,mem,ok⟩⟩
    exact ⟨(a,b,c),mem_find.mp mem,⟨ha,low⟩,ok⟩
  · rintro ⟨⟨a,b,c⟩,mem,⟨ha,low⟩,ok⟩
    exact ⟨a,ha,low,⟨(b,c),mem_find.mpr mem,ok⟩⟩

def meetsIndexed (k : Key) (chart : Chart) (p : Nat × Nat) : Bool :=
  if p.1 = 0 then p.2 == k.base.length
  else if p.1 ≤ k.base.length then (p.2 ≤ 8) && get k.base p.1 == p.2
  else ((5 ≤ p.2 && p.2 ≤ 8) && k.clause.contains (10*p.1+p.2)) && tiedIndexed k chart p.1

theorem meetsIndexed_eq {k : Key} {chart : Chart} (word : k.base = chart.word) :
    meetsIndexed k chart = meets k := by
  funext p
  simp only [meetsIndexed, tiedIndexed_eq word]
  rfl

def fitsIndexed (k : Key) (m : Probe.Evidence) (p : Prepared) (chart : Chart) :=
  let r := p.row
  (m.id == r.id && k.base == chart.word && m.copy.orders == p.orders) &&
   (vertices r.patch).all (testWith (nth r.adjacency.rows) chart r.patch m) &&
  (Probe.needs r.patch m).all (meetsIndexed k chart)

theorem fitsIndexed_sound {k : Key} {m : Probe.Evidence} {p : Prepared} {chart : Chart}
    (ok : fitsIndexed k m p chart = true) : PackedRows.fitsChart k m p chart = true := by
  simp only [fitsIndexed, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨matchInput, test⟩, meets⟩ := ok
  rw [meetsIndexed_eq matchInput.1.2] at meets
  simp only [PackedRows.fitsChart, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨matchInput,test⟩,meets⟩

def checkChart : List Key → List Probe.Evidence → List Prepared → List Chart → Bool
  | [], [], [], [] => true
  | k::ks, m::ms, r::rs, c::cs => fitsIndexed k m r c && checkChart ks ms rs cs
  | _, _, _, _ => false

theorem checkedChart {ks : List Key} (ms : List Probe.Evidence) (rs : List Prepared) (cs : List Chart)
    (ok : checkChart ks ms rs cs = true) : Packed ks := by
  apply PackedRows.checkedChart ms rs cs
  induction ks generalizing ms rs cs with
  | nil => cases ms <;> cases rs <;> cases cs <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ms <;> cases rs <;> cases cs
    all_goals try contradiction
    next m ms r rs c cs =>
      obtain ⟨thisRow, remaining⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨fitsIndexed_sound thisRow, ih ms rs cs remaining⟩

end DFlat.Cartwheel.Cover.FasterMeets
