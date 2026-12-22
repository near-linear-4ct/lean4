import DFlat.Cartwheel.Normalize

namespace DFlat.Cartwheel
open Plane Rules Rules.Rotation

def prev (i : Nat) := if i = 1 then 11 else i-1
def valAt (w : List Nat) (i : Nat) := (w[i-1]?).getD 0

def cap (w : List Nat) (i : Nat) : Int :=
  rimBound (valAt w (prev i)) (valAt w i) (valAt w (Index i))

def reduced (w : List Nat) (i : Nat) : Int :=
  if valAt w i = 7 then min 4 (cap w i) else cap w i

def alternating := [5,5,5,5,6,5,6,5,6,5,6]

set_option maxHeartbeats 500000
set_option maxRecDepth 2000
theorem totals : deep11.all (fun w => w == alternating ||
    decide (((Wheel.rim 11).map (reduced w)).sum < 50)) = true := by decide +kernel

private theorem shift : (Wheel.rim 11).all (fun i =>
    (turns (Wheel.rim 11)).contains (prev i,i) &&
    (turns (Wheel.rim 11)).contains (i,Index i)) = true := by decide +kernel

theorem compare {l : List Nat} {f g : Nat → Int}
    (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum ∧
    ((l.map g).sum ≤ (l.map f).sum → ∀ i ∈ l, f i = g i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have b := h x List.mem_cons_self
    have q := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro le i hi
    rcases List.mem_cons.mp hi with rfl|m
    · omega
    · exact q.2 (by omega) i m

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x : Fin (n+1)} {v : Nat → Fin (n+1)} {w : List Nat}

def WordAt (t : G.Triangulated) (v : Nat → Fin (n+1)) :=
  (Wheel.rim 11).map (stamp t ∘ v)

theorem valAt_ok {i} (eq : WordAt t v = w) (m : i ∈ Wheel.rim 11) :
    valAt w i = stamp t (v i) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp m
  rw [← eq,valAt,WordAt,List.getElem?_map]
  simp [Wheel.rim,List.getElem?_range' (step:=1) hj]

theorem cap_at (b : BoundedAt t x) (h : Arranged t x v) (eq : WordAt t v = w)
    (i) (m : i ∈ Wheel.rim 11) : phi t (v i) x ≤ cap w i := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shift _ m)
  have l := List.contains_iff_mem.mp left
  have r := List.contains_iff_mem.mp right
  have pm := (List.of_mem_zip l).1
  have sm := (List.of_mem_zip r).2
  have next : Index i ∈ Wheel.rim 11 :=
    (List.mem_append.mp sm).elim List.mem_of_mem_drop List.mem_of_mem_take
  rw [cap,valAt_ok eq pm,valAt_ok eq m,valAt_ok eq next]
  exact b _ _ _ (h.2.2 _ l) (h.2.2 _ r)

theorem incoming (h : Arranged t x v) (d : t.graph.degree x = 11)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    50 ≤ ((Wheel.rim 11).map (fun i => phi t (v i) x)).sum := by
  rw [cyclic_charge h.2.1] at pos
  have out (l : List Nat) : (l.map (fun i => phi t x (v i))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons,List.sum_cons,no_send t (by omega : 9 ≤ t.graph.degree x),ih]; decide
  rw [out,show (Wheel.rim 11).length = 11 from rfl] at pos
  omega

theorem exact_each (b : BoundedAt t x) (h : Arranged t x v) (d : t.graph.degree x = 11)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) (eq : WordAt t v = alternating) :
    ∀ i ∈ Wheel.rim 11, phi t (v i) x = cap alternating i := by
  have sum : ((Wheel.rim 11).map (cap alternating)).sum = 50 := by decide +kernel
  apply (compare (f:=fun i => phi t (v i) x) (g:=cap alternating) (cap_at b h eq)).2
  rw [sum]
  exact incoming h d pos

theorem seven_sends (b : BoundedAt t x) (h : Arranged t x v) (d : t.graph.degree x = 11)
    (pos : 0 ≤ t.graph.finalCharge (phi t) x) (mem : WordAt t v ∈ deep11)
    (neq : WordAt t v ≠ alternating)
    (five : ∀ y, G.H x y → phi t y x ≤ 5) :
    ∃ i ∈ Wheel.rim 11, t.graph.degree (v i) = 7 ∧ phi t (v i) x = 5 := by
  have lt := of_decide_eq_true ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp totals _
    mem)).resolve_left (fun e => neq (beq_iff_eq.mp e)))
  apply Classical.byContradiction
  intro no
  have upper (i) (m : i ∈ Wheel.rim 11) : phi t (v i) x ≤ reduced (WordAt t v) i := by
    have c := cap_at b h rfl i m
    rw [reduced,valAt_ok rfl m]
    split
    · rename_i e
      have hi := five _ ((t.adjacency _ _).mp (h.2.1.mem_iff.mp (List.mem_map_of_mem m)))
      unfold stamp at e
      have bad : phi t (v i) x ≠ 5 := fun k => no ⟨i,m,by omega,k⟩
      omega
    · exact c
  exact Int.not_le_of_gt lt (Int.le_trans (incoming h d pos) (compare upper).1)

end DFlat.Cartwheel
