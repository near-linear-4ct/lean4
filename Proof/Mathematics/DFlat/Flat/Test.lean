import DFlat.Flat.Edge

/-! Decision trees separate two sets of interval-valued local signatures.
All branches whose comparison could have either result are verified. -/
namespace DFlat.Flat
open Cartwheel Plane Rules Rules.Rotation

inductive Test where
  | leaf : Bool → Test
  | cut : Nat → Test → Test → Test

namespace Test

def run (w : List Nat) : Test → Bool
  | .leaf v => v
  | .cut op a b =>
    if (w[op/3]?).getD 0 ≤ op%3 + 5 then run w a else run w b

def check (want : Bool) (s : State) (is : List Nat) : Test → Bool
  | .leaf v => v == want
  | .cut op a b =>
    let i := (is[op/3]?).getD (5*s.word.length+1)
    i ≤ 5*s.word.length &&
    ((op%3+5 < s.lo i || check want s is a) &&
      (s.hi i ≤ op%3+5 || check want s is b))

theorem correct {s : State} {is : List Nat} {f : Nat → Nat} (h : s.Matches f)
    {tree : Test} {want} (ok : check want s is tree = true) : run (is.map f) tree = want := by
  induction tree with
  | leaf v => exact beq_iff_eq.mp ok
  | cut op a b ih jh =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rw [run,List.getElem?_map]
    cases e : is[op/3]? with
    | none => simp [e] at ok; omega
    | some i =>
      simp only [e,Option.getD_some] at ok
      have both := h _ ok.1
      simp only [Option.map_some,Option.getD_some]
      split
      · exact ih (ok.2.1.resolve_left (by omega))
      · exact jh (ok.2.2.resolve_left (by omega))

end Test

namespace State

def heavy (s : State) (i : Nat) := decide (7 ≤ (s.word[i-1]?).getD 0)

def accept (t : Test) (s : State) :=
  Edge.soundWord s.word &&
  (Rules.Wheel.rim s.word.length).all fun j =>
    !s.heavy j || t.check false s (Edge.labels s.word j true)

def cutAt (t : Test) (s : State) (i : Nat) :=
  ((Rules.Wheel.rim s.word.length).contains i && s.heavy i) &&
  t.check true s (Edge.labels s.word i false)

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y : Fin (n+1)} {F H : Nat → Fin (n+1)} {s r : State} {i j : Nat}

theorem high_iff (h : s.Realizes t x F) (m : i ∈ Wheel.rim s.word.length) :
    s.heavy i = true ↔ 7 ≤ t.graph.degree (F i) := by
  obtain ⟨u,hp,rfl⟩ := List.mem_range'.mp m
  have a := h.bounds (1+1*u) (by omega)
  simp only [lo,hi,Function.comp_apply,ite_eq_right (by omega : ¬1+1*u=0),
    ite_eq_left (by omega : 1+1*u ≤ s.word.length)] at a
  rw [heavy,decide_eq_true_eq]
  omega

theorem exclude {tree}
    (hs : accept tree s = true) (hr : accept tree r = true)
    (cut : cutAt tree s i = true)
    (h : s.Realizes t x F) (high : 7 ≤ t.graph.degree x)
    (k : r.Realizes t (F i) H) : False := by
  obtain ⟨snd,_⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨rhs,other⟩ := Bool.and_eq_true_iff.mp hr
  simp only [cutAt,Bool.and_eq_true,List.contains_iff_mem] at cut
  obtain ⟨⟨m,heavy⟩,c⟩ := cut
  obtain ⟨_,_,a⟩ := Edge.rim_turn h snd m
  have back : G.H (F i) x := by
    obtain ⟨d,p,q⟩ := a.edge
    exact ⟨rev d,q,by rw [rev_rev]; exact p⟩
  obtain ⟨j,mj,e⟩ := Edge.hits k rhs back
  have large : 7 ≤ t.graph.degree (H j) := e.symm ▸ high
  have b := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp other j mj)).resolve_left
    (by simp [(high_iff k mj).mpr large])
  have same := Edge.aligned h k (Edge.ready h snd m ((high_iff h m).mp heavy))
    (Edge.ready k rhs mj large) rfl e
  have claim := Test.correct h.bounds c
  have no := Test.correct k.bounds b
  rw [← List.map_map,same,List.map_map,no] at claim
  contradiction

end State
end DFlat.Flat
