import RamSparse
import DFlat.Plane.Scan

/-! Look at two candidates. Check only the cheaper of the two,
and charge the entire search to the edge actually inserted. -/
namespace DFlat.Plane.Rotation.Cheap
open DFlat.Plane.Rotation.Insert Sparse
variable {n e f : ℕ} {G : Rotation n e f} {x a : Dart e}

def testCost (G : Rotation n e f) (a : Dart e) :=
  min (degree G (G.head a)) (degree G (G.head (c G a)))

def first (G : Rotation n e f) (x : Dart e) :=
  if G.head x = G.head (d G x) then G.step x else x

def lower (G : Rotation n e f) (b : Dart e) :=
  if testCost G b ≤ testCost G (G.step b) then b else G.step b

def other (G : Rotation n e f) (b : Dart e) :=
  if testCost G b ≤ testCost G (G.step b) then G.step b else b

noncomputable def pick (G : Rotation n e f) (x : Dart e) :=
  open Classical in
  if Scan.available G (lower G (first G x)) then lower G (first G x) else other G (first G x)

def fee (G : Rotation n e f) (x : Dart e) := testCost G (lower G (first G x))

theorem fee_le : fee G x ≤ testCost G (pick G x) := by
  unfold fee pick
  split
  · exact le_rfl
  unfold lower other
  split <;> omega

theorem two (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) (long : ¬Scan.done G x) :
    G.Diagonal (first G x) ∨ G.Diagonal (G.step (first G x)) := by
  have more := mt (Scan.next_iff x).mp long
  have ne : G.head (first G x) ≠ G.head (d G (first G x)) := by
    unfold first
    split
    next eq =>
      intro bad
      have alt : G.tail (G.step x) = G.tail (G.step (d G x)) := by
        rw [G.follows,G.follows]; exact eq
      exact long (h.unique _ _ alt bad |> G.injective x (d G x) |>.symm)
    next eq => exact eq
  have ok : ¬Scan.done G (first G x) := by unfold first;split <;> assumption
  obtain ⟨l,fa⟩ := h.starts (by omega) ok
  have m := mt (Scan.next_iff _).mp ok
  exact (window h s fa rfl rfl rfl ne).imp
    (Scan.iff_available h ord ok).mpr (Scan.iff_available h ord m).mpr

theorem valid (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) (long : ¬Scan.done G x) :
    G.Diagonal (pick G x) := by
  have cases := two h s ord long
  have alt : G.Diagonal (lower G (first G x)) ∨ G.Diagonal (other G (first G x)) := by
    unfold lower other
    split
    · exact cases
    · exact cases.symm
  unfold pick
  split
  next av =>
    apply (Scan.iff_available h ord _).mpr av
    have ok : ¬Scan.done G (first G x) := by
      have more := mt (Scan.next_iff x).mp long
      unfold first;split <;> assumption
    have more := mt (Scan.next_iff _).mp ok
    unfold lower;split <;> assumption
  next bad => exact alt.resolve_left fun q => bad ⟨q.ne,q.fresh⟩

theorem monotone (p : G.Diagonal a) (x) : degree G x ≤ degree (inserted p) x := by
  apply Finset.card_le_card_of_injOn old
  · intro y m
    obtain ⟨_,hy⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((inserted_updates p).1 y).trans hy⟩
  · intro y _ z _ h
    exact old_inj.mp h

def potential (G : Rotation n e f) := ∑ i, weight G (degree G) i

theorem increase (p : G.Diagonal a) : potential G + testCost G a ≤ potential (inserted p) := by
  unfold potential
  rw [Fin.sum_univ_castSucc]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i _
    unfold weight
    have oldTail := (inserted_updates p).1
    change _ ≤ min (degree (inserted p) ((inserted p).tail (old (i,false))))
      (degree (inserted p) ((inserted p).tail (old (i,true))))
    rw [oldTail,oldTail]
    exact min_le_min (monotone _ _) (monotone _ _)
  · change _ ≤ min (degree (inserted p) ((inserted p).tail (Q e)))
      (degree (inserted p) ((inserted p).tail (P e)))
    rw [(inserted_updates p).2.1,(inserted_updates p).2.2.1,min_comm]
    exact min_le_min (monotone _ _) (monotone _ _)

inductive Run : {e f : Nat} → Rotation n e f → Nat → Nat → Nat →
    {m g : Nat} → Rotation n m g → Prop
  | halt {e f : Nat} (G : Rotation n e f) : Run G (2*e) 0 0 G
  | skip {e f i k q m g : Nat} {G : Rotation n e f} {M : Rotation n m g}
      (x : Dart e) (ix : Scan.index x = i) (ok : Scan.done G x)
      (rest : Run G (i+1) k q M) : Run G i (k+1) q M
  | add {e f i k q m g : Nat} {G : Rotation n e f} {M : Rotation n m g}
      (x : Dart e) (ix : Scan.index x = i) (long : ¬Scan.done G x)
      (p : G.Diagonal (pick G x)) (rest : Run (inserted p) i k q M) :
      Run G i (k+1) (fee G x+q) M

theorem Run.count {m g i k q} {M : Rotation n m g} (p : Run G i k q M) :
    potential G + q ≤ potential M ∧ ∃ j, G.Augments j M ∧ k+i = 2*m+j := by
  induction p with
  | halt => exact ⟨by omega,0,.done _,by omega⟩
  | skip _ _ _ _ ih =>
    obtain ⟨le,j,h,eq⟩ := ih
    exact ⟨le,j,h,by omega⟩
  | @add _ _ _ _ _ _ _ G _ x _ _ d _ ih =>
    obtain ⟨le,j,h,eq⟩ := ih
    have := increase d
    have := fee_le (G:=G) (x:=x)
    exact ⟨by omega,j+1,.add d h,by omega⟩

theorem finish (ord : 4 ≤ n+1) (fuel : Nat) :
    ∀ {e f : Nat} {G : Rotation n e f} {i}, G.Simple → G.Spherical → i ≤ 2*e → Scan.Prefix G i →
      fuel + i + e = 3*(3*(n+1)-6) →
      ∃ m g, ∃ M : Rotation n m g, ∃ q, Run G i fuel q M ∧ M.Triangulated := by
  induction fuel with
  | zero =>
    intro e f G i h s le pre eq
    have sz := h.edge_bound s (by omega)
    have ix : i = 2*e := by omega
    subst i
    exact ⟨_,_,G,0,.halt _,s,ord,h.noLoop,h.unique,fun a => pre a (Scan.bound a)⟩
  | succ k ih =>
    intro e f G i h s le pre eq
    have lt : i < 2*e := by
      apply Classical.byContradiction
      intro bad
      have tr : G.Triangulated :=
        ⟨s,ord,h.noLoop,h.unique,fun a => pre a (by have := Scan.bound a;omega)⟩
      have := tr.size_exact
      omega
    obtain ⟨x,ix⟩ := Scan.exists_at lt
    by_cases ok : Scan.done G x
    · have next : Scan.Prefix G (i+1) := by
        intro y hy
        by_cases q : Scan.index y < i
        · exact pre y q
        rw [Scan.unique (x:=y) (y:=x) (by omega)]
        exact ok
      obtain ⟨m,g,M,q,run,tr⟩ := ih h s lt next (by omega)
      exact ⟨m,g,M,q,.skip x ix ok run,tr⟩
    · have p := valid h s ord ok
      obtain ⟨m,g,M,q,run,tr⟩ :=
        ih (inserted_simple h p) (inserted_spherical s p) (by omega) (Scan.keep p pre le) (by omega)
      exact ⟨m,g,M,fee G x+q,.add x ix ok p run,tr⟩

/-- Total number of neighbor entries inspected while checking for
existing diagonals is at most six times the final number of edges. -/
theorem linear (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) :
    ∃ m g, ∃ M : Rotation n m g, ∃ q, M.Triangulated ∧
      Run G 0 (3*(3*(n+1)-6)-e) q M ∧ q ≤ 6*m ∧ G.Augments (3*(n+1)-6-e) M := by
  have sz := h.edge_bound s (by omega)
  obtain ⟨m,g,M,q,r,t⟩ := finish ord (3*(3*(n+1)-6)-e) (i:=0) h s
    (by omega) (fun _ l => by omega) (by omega)
  obtain ⟨le,j,aug,nj⟩ := r.count
  have mval := t.size_exact
  have upper : potential M ≤ 6*m := min_degree M t
  rw [show j = 3*(n+1)-6-e by omega] at aug
  exact ⟨m,g,M,q,t,r,by omega,aug⟩

#print axioms linear
end DFlat.Plane.Rotation.Cheap
