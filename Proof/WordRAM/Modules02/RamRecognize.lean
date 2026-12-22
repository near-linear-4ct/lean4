import RamRowTest

/-! The full patch test is a bounded observation of the machine
arrays, even if an attempted assignment hits a high-degree vertex.
A false degree guard short-circuits inspection of that row. -/
namespace DFlat.Ram.Local
open DFlat.Ram.Probe DFlat.Find DFlat.Structure DFlat.Trace Plane
open GraphMinor.Compute
noncomputable section

variable {P Q : Site → Prop} {x y : Node} {v : Nat → Node} {g : Patch}

theorem Vertex.contains (hx : Vertex P x) (hy : Vertex P y)
    (low : ∀ i, P i → ((row i).incident (x i)).length ≤ 12) :
    Kn P (fun i => (neighborsAt (row i) (x i)).contains (y i)) := by
  have test := hx.any (f:=fun i d => i.G.head d == y i) low
    (fun _ _ sub h => h.head.test (hy.mono sub))
  exact test.congr (by
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp [neighborsAt])

theorem Vertex.diff (hx : Vertex P x) (hy : Vertex P y) :
    Kn P (fun i => x i != y i) := (hx.test hy).not

theorem low_iff {α : Type} (xs : List α) : (xs.take 13).length ≤ 12 ↔ xs.length ≤ 12 := by
  simp only [List.length_take]
  omega

theorem check_one (hv : ∀ j, Vertex P (v j)) (g : Patch) (u : Nat) :
    Kn P (fun i => checkVertex (row i) g (fun j => v j i) u) := by
  have hu := hv u
  apply hu.low.branch
  · let Q := fun i => P i ∧ decide (((row i).incident (v u i)).length ≤ 12) = true
    have read (j) : Vertex Q (v j) := (hv j).mono (fun _ h => h.1)
    have low (i) (h : Q i) := of_decide_eq_true h.2
    have guard : Kn Q (fun i => decide ((((row i).incident (v u i)).take 13).length ≤ 12)) :=
      (Known.fixed model Q true).congr (by intro i h; simp [low i h])
    unfold checkVertex
    dsimp only
    refine Known.and (Known.and (Known.and (Known.and guard ?_) ?_) ?_) ?_
    · apply Known.all
      exact fun j _ => (read u).contains (read j) low
    · apply (read u).all low
      intro B a sub test
      apply Known.any
      exact fun j _ => ((read j).mono sub).test test.head
    · apply Known.all
      intro j _
      apply Known.all
      exact fun k _ => ((read j).diff (read k)).or (Known.fixed model Q (j == k))
    · apply Known.all
      intro j _
      refine Known.and (((read u).diff (read j)).or (Known.fixed model Q (u == j)))
        (Known.or (Known.fixed model Q (!(neighbors g u).contains j)) ?_)
      apply (read u).all low
      intro B d sub test
      refine Known.or (test.head.diff ((read j).mono sub)) ?_
      apply Known.any
      exact fun k _ => Known.and (Known.fixed model B ((neighbors g j).contains k))
        (((read k).mono sub).test test.opposite)
  · refine Plan.leaf false ?_
    intro i h
    have big := h.2
    change checkVertex _ _ _ _ = false
    simp only [checkVertex,low_iff,big,Bool.false_and]

def inducedTest (i : Site) (g : Patch) (v : ℕ → V i) :=
  (vertices g).all fun j => (vertices g).all fun k =>
    !(neighborsAt (row i) (v j)).contains (v k) || (neighbors g j).contains k

def Capped (P : Site → Prop) (v : Nat → Node) (g : Patch) :=
  ∀ j, Internal g j → ∀ i, P i → ((row i).incident (v j i)).length ≤ 12

theorem induced (hv : ∀ j, Vertex P (v j)) (lo : Capped P v g) :
    Kn P (fun i => inducedTest i g (fun j => v j i)) := by
  unfold inducedTest
  apply Known.all
  intro j hj
  apply Known.all
  intro k _
  exact ((hv j).contains (hv k) (lo j (mem_vertices.mp hj))).not.or
    (Known.fixed model P ((neighbors g j).contains k))

theorem spokes (hv : ∀ j, Vertex P (v j)) (lo : Capped P v g)
    (back : Bool) (a : Spoke) (l : List Spoke) (src : joins g a)
    (linked : ∀ b ∈ l, joins g b) :
    Kn P (fun i => turns (row i) back (fun j => v j i) a l) := by
  induction l generalizing a with
  | nil => exact Known.fixed model P true
  | cons b l ih =>
    simp only [turns]
    refine Known.and ?_ (ih b (linked _ List.mem_cons_self) (fun x h => linked _ (.tail _ h)))
    apply (hv a.1).any (lo a.1 src.1)
    intro B d sub test
    let z := if a.2 = b.2 then b.1 else b.2
    refine Known.and (test.head.test ((hv a.2).mono sub)) ?_
    cases back
    · exact test.opposite.test ((hv z).mono sub)
    · exact test.reverse.opposite.test ((hv z).mono sub)

def valid (i : Site) (g : Patch) (a : Spoke) (l : List Spoke) (u : ℕ → V i) :=
  check (row i) g a l u && inducedTest i g u

def validMode (ind : Bool) (i : Site) (g : Patch) (a : Spoke) (l : List Spoke)
    (u : ℕ → V i) : Bool :=
  check (row i) g a l u && (!ind || inducedTest i g u)

theorem recognize_mode (ind : Bool) (hv : ∀ j, Vertex P (v j)) {a l} (belt : Belt g a l) :
    Kn P (fun i => validMode ind i g a l (fun j => v j i)) := by
  let passed := fun i => (vertices g).all fun j => checkVertex (row i) g (fun k => v k i) j
  have seen : Kn P passed := Known.all (vertices g) (fun j _ => check_one hv g j)
  apply seen.branch
  · let Q := fun i => P i ∧ passed i = true
    have read (j) : Vertex Q (v j) := (hv j).mono fun _ h => h.1
    have cap : Capped Q v g := by
      intro j hj i hi
      have test := List.all_eq_true.mp hi.2 j (mem_vertices.mpr hj)
      simp only [checkVertex,Bool.and_eq_true,decide_eq_true_eq] at test
      exact (low_iff _).mp test.1.1.1.1
    have turn (b) := spokes read cap b a (l++[a]) (belt.linked _ (by simp)) belt.linked
    have extra : Kn Q (fun i => !ind || inducedTest i g (fun j => v j i)) := by
      cases ind
      · exact Known.fixed model Q true
      · exact induced read cap
    exact (Known.and (Known.or (turn false) (turn true)) extra).congr (by
      intro i h
      have pass := h.2
      unfold passed at pass
      simp only [validMode,Find.check,pass,Bool.true_and])
  · refine Plan.leaf false ?_
    intro i h
    have pass := h.2
    unfold passed at pass
    simp only [validMode,Find.check,pass,Bool.false_and]

theorem recognize (hv : ∀ j, Vertex P (v j)) {a l} (belt : Belt g a l) :
    Kn P (fun i => valid i g a l (fun j => v j i)) :=
  recognize_mode true hv belt

/-- A single fixed command for the chosen patch and symbolic vertex
expressions. The constant time bound is uniform over all input orders. -/
theorem recognize_ram (hv : ∀ j, Vertex P (v j)) {a l} (belt : Belt g a l) (dst : Reg) :
    Realizes model P (fun i t =>
      t = i.s.setReg dst (valid i g a l (fun j => v j i)).toNat) :=
  (recognize hv belt).store dst

#print axioms recognize_ram
end
end DFlat.Ram.Local
