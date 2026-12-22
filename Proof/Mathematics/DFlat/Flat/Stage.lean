import DFlat.Flat.Test
namespace DFlat.Flat
open Plane Rules Cartwheel

/-- Each old state must pass the reverse test on all of its high
neighbors. A discarded state must also pass the opposite test at one
particular high neighbor. -/
def Stage (t : Test) (xs ys : List State) : Prop :=
  ∀ s ∈ xs, s.accept t = true ∧ (s ∈ ys ∨ ∃ i, s.cutAt t i = true)

def screen (t : Test) : List State → Nat → List State → Bool
  | [], _, ys => ys.isEmpty
  | x::xs, code, ys =>
    x.accept t &&
    (if code%16 = 0 then
      match ys with
      | [] => false
      | y::zs => (x.word == y.word && x.bits == y.bits) && screen t xs (code/16) zs
    else x.cutAt t (code%16) && screen t xs (code/16) ys)

theorem checked {t : Test} {xs ys} (code)
    (ok : screen t xs code ys = true) : Stage t xs ys := by
  induction xs generalizing code ys with
  | nil => intro _ m; contradiction
  | cons x xs ih =>
    rw [screen.eq_def] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := ok
    split at b
    · cases ys with
      | nil => contradiction
      | cons y ys =>
        simp only [Bool.and_eq_true,beq_iff_eq] at b
        have eq : x = y := by cases x; cases y; simp_all only
        intro s m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨a,.inl (List.mem_cons.mpr (.inl eq))⟩
        · exact (ih _ b.2 s m).imp_right (Or.imp_left (List.mem_cons_of_mem _))
    · obtain ⟨cut,tail⟩ := Bool.and_eq_true_iff.mp b
      intro s m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨a,.inr ⟨_,cut⟩⟩
      · exact ih _ tail s m

theorem join {t : Test} {a b c d} (h : Stage t a b) (k : Stage t c d) :
    Stage t (a++c) (b++d) := by
  intro s m
  rcases List.mem_append.mp m with m|m
  · exact (h s m).imp_right (Or.imp_left (List.mem_append_left _))
  · exact (k s m).imp_right (Or.imp_left (List.mem_append_right _))

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}
    {t : G.Triangulated} {xs ys : List State} {k : Nat}

def Admitted (t : G.Triangulated) (xs : List State) (x : Fin (n+1)) :=
  ∃ s ∈ xs, ∃ F, s.Realizes t x F

def Region (t : G.Triangulated) (xs : List State) (x : Fin (n+1)) (k : Nat) :=
  ∀ y, t.graph.Near x k y → 7 ≤ t.graph.degree y → Admitted t xs y

theorem Stage.shrink {tree : Test} (step : Stage tree xs ys) (h : Region t xs x (k+1)) :
    Region t ys x k := by
  intro y p high
  obtain ⟨s,m,F,real⟩ := h y (p.mono (by omega)) high
  obtain ⟨a,ok⟩ := step _ m
  rcases ok with mem|⟨i,cut⟩
  · exact ⟨s,mem,F,real⟩
  · obtain ⟨⟨mi,hi⟩,_⟩ := (show (i ∈ Wheel.rim s.word.length ∧ s.heavy i = true) ∧ _
      from by simpa only [State.cutAt,Bool.and_eq_true,List.contains_iff_mem] using cut)
    obtain ⟨_,_,turn⟩ := Edge.rim_turn real (Bool.and_eq_true_iff.mp a).1 mi
    have next := Charge.Graph.Near.step p ((t.adjacency _ _).mpr turn.edge)
    obtain ⟨r,mr,H,back⟩ := h _ next ((State.high_iff real mi).mp hi)
    exact False.elim (State.exclude a (step _ mr).1 cut real high back)

end DFlat.Flat
