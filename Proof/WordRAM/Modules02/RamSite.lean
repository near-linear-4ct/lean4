import RamProbe
import RamRows
import RamFirst
import DFlat.Find.Candidates

/-! Uniform probes on a spherical triangulation. A site ranges over
all orders, rotations, word sizes, and RAM states with the required
tables. Expressions are fixed before a site is selected. -/
namespace DFlat.Ram.Local
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane DFlat.Ram.Probe Physical
noncomputable section

structure Site where
  n : ℕ
  m : ℕ
  f : ℕ
  G : Rotation n m f
  t : G.Triangulated
  w : ℕ
  s : State
  tab : Pick.Tables w G s
  big : 13 < 2^w
  rep : Representatives s G

abbrev V (i : Site) := Fin (i.n+1)
abbrev D (i : Site) := Plane.Dart i.m
abbrev Node := ∀ i, V i
abbrev Arc := ∀ i, D i
abbrev row (i : Site) := ramRows i.rep
def model : Model Site := ⟨Site.s, Site.w, fun i => by have := i.big;omega⟩

def Vertex (P : Site → Prop) (x : Node) := Word model P fun i => (x i).val
def DartAt (P : Site → Prop) (a : Arc) := Word model P fun i => idx (a i)
abbrev Kn (P : Site → Prop) (b : Site → Bool) := Known model P b

def atD (i : Site) (x : V i) (j : ℕ) :=
  (Neighbor.next i.G)^[j] (Classical.choose (i.rep x))

theorem row_eq (i : Site) (x : V i) (k)
    (h : ((row i).incident x).length = k) :
    (row i).incident x = (List.range k).map (atD i x) := by
  have len : Plane.Rotation.Sparse.degree i.G x = k := by simpa [row,ramRows] using h
  apply List.ext_getElem?
  intro j
  by_cases ok : j < k
  · rw [List.getElem?_map,List.getElem?_eq_getElem (show j < (List.range k).length by simpa using ok),List.getElem_range]
    exact RowTraversal.get (R:=i.G) (Classical.choose (i.rep x)) (k:=Plane.Rotation.Sparse.degree i.G x)
      (i:=j) (by omega)
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp;omega)]

variable {P Q : Site → Prop} {x y : Node} {a b : Arc}

theorem fits (i : Site) (d : D i) : idx d < 2^(model.w i) := by
  have := i.tab.word
  exact Nat.lt_trans (Add.bound d) (show 2*i.m < 2^i.w by omega)

theorem Vertex.mono (v : Vertex P x) (sub : ∀ i, Q i → P i) : Vertex Q x :=
  Word.mono v sub

theorem DartAt.mono (v : DartAt P a) (sub : ∀ i, Q i → P i) : DartAt Q a :=
  Word.mono v sub

theorem Vertex.test (u : Vertex P x) (v : Vertex P y) :
    Kn P (fun i => x i == y i) :=
  (Word.eq u v).congr (by intro i _;apply Bool.eq_iff_iff.mpr;simp [← Fin.ext_iff])

theorem DartAt.test (u : DartAt P a) (v : DartAt P b) :
    Kn P (fun i => a i == b i) := by
  apply (Word.eq u v).congr
  intro i _
  have k : idx (a i) = idx (b i) ↔ a i = b i := ⟨Add.code_injective,congrArg idx⟩
  apply Bool.eq_iff_iff.mpr;simp [k]

theorem DartAt.head (p : DartAt P a) : Vertex P (fun i => i.G.head (a i)) :=
  Plan.map p Pick.tip fun i _ _ e => Pick.tip_ok i.tab e

theorem DartAt.step (p : DartAt P a) : DartAt P (fun i => i.G.step (a i)) :=
  Plan.map p Pick.go fun i _ _ e => Pick.step i.tab e

theorem DartAt.spin (p : DartAt P a) : DartAt P (fun i => Neighbor.next i.G (a i)) :=
  Word.read p 220 (fun i _ => (i.tab.table _).1) (fun i _ => fits i _)

theorem DartAt.reverse (p : DartAt P a) : DartAt P (fun i => rev (a i)) := by
  have z := p.spin.step.step
  exact Plan.map z id fun i _ _ h => by
    change Has model i _ (idx (i.G.step (i.G.step (i.G.step (rev (a i)))))) at h
    rw [i.t.tri] at h
    exact h

theorem DartAt.tail (p : DartAt P a) : Vertex P (fun i => i.G.tail (a i)) := by
  have h := p.reverse.head
  unfold Rotation.head at h
  simp only [rev_rev] at h
  exact h

theorem DartAt.opposite (p : DartAt P a) : Vertex P (fun i => i.G.opposite (a i)) := p.step.head

theorem Vertex.dart (p : Vertex P x) (j : ℕ) :
    DartAt P (fun i => atD i (x i) j) := by
  induction j with
  | zero =>
    exact Word.read p 224 (fun i _ => (Classical.choose_spec (i.rep (x i))).2)
      (fun i _ => fits i _)
  | succ j ih =>
    have h := ih.spin
    simp only [atD,Function.iterate_succ_apply'] at *
    exact h

theorem Vertex.size (p : Vertex P x) : Word model P (fun i => ((row i).incident (x i)).length) := by
  apply Word.read p 223 (fun i _ => ramRows_length i.rep i.tab.deg _)
  intro i _
  have lim := i.tab.word
  have bound := (ramRows_nodup i.rep (x i)).length_le_card
  simp only [Plane.Dart,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at bound
  change _ < 2^i.w
  omega

end
end DFlat.Ram.Local
