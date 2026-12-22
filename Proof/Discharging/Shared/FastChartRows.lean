import FastAdj

namespace DFlat.Cartwheel.Cover.FastChartRows
open Plane Rules Rules.Wheel Structure Trace
open Adj (nth)

def push : Nat → (Nat × Nat) → List (List (Nat × Nat)) → List (List (Nat × Nat))
  | 0, p, [] => [[p]]
  | 0, p, row::rest => (p::row)::rest
  | i+1, p, [] => []::push i p []
  | i+1, p, row::rest => row::push i p rest

def buckets : Triples → List (List (Nat × Nat))
  | [] => []
  | (i,a,b)::rest => push i (a,b) (buckets rest)

def atIndex (rows : List (List (Nat × Nat))) (i : Nat) := (rows[i]?).getD []

theorem mem_push {i j : Nat} {p q : Nat × Nat} {rows : List (List (Nat × Nat))} :
    q ∈ atIndex (push i p rows) j ↔ (j = i ∧ q = p) ∨ q ∈ atIndex rows j := by
  induction i generalizing j rows with
  | zero => cases j <;> cases rows <;> simp [atIndex, push]
  | succ i ih =>
    cases j <;> cases rows <;> simp [atIndex, push]
    · simpa [atIndex] using ih (rows := [])
    · exact ih

theorem mem_buckets {tri : Triples} {i a b : Nat} :
    (a,b) ∈ atIndex (buckets tri) i ↔ (i,a,b) ∈ tri := by
  induction tri with
  | nil => simp [buckets, atIndex]
  | cons t ts ih =>
    obtain ⟨j,c,d⟩ := t
    simp only [buckets, mem_push, ih, List.mem_cons, Prod.mk.injEq]

structure Chart where
  word : List Nat
  rows : List (List (Nat × Nat))
  agrees : rows = buckets (Fan.triangles word)

def find (c : Chart) (i : Nat) := atIndex c.rows i

theorem mem_find {c : Chart} {i a b : Nat} :
    (a,b) ∈ find c i ↔ (i,a,b) ∈ Fan.triangles c.word := by
  unfold find
  rw [c.agrees]
  exact mem_buckets

theorem any_find (c : Chart) (i : Nat) (test : Nat × Nat → Bool) :
    (find c i).any test = (Fan.triangles c.word).any (fun p => p.1 == i && test p.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,m,f⟩
    exact ⟨(i,a,b), mem_find.mp m, rfl,f⟩
  · rintro ⟨⟨j,a,b⟩,m,eq,f⟩
    cases eq
    exact ⟨(a,b), mem_find.mpr m, f⟩

theorem contains_find (c : Chart) (i a b : Nat) :
    (find c i).contains (a,b) = (Fan.triangles c.word).contains (i,a,b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, mem_find]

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
  simp only [testWith, Adj.testWith, any_find, contains_find]

end DFlat.Cartwheel.Cover.FastChartRows
