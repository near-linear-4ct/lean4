import RamVote

/-! The RAM processes the numeric labels 0 through N-1, including
labels with no incidents. A linked incidence list may be in any order. -/
namespace DFlat.Ram.Vote
open Simultaneous
variable {M N : ℕ} (q : Fin M → Request) (part : Fin 3)

def groupAt := group q (List.finRange M) part
def related (j : ℕ) := incident q j (List.finRange M)
def charge (j : ℕ) (p : Picks) (b : Bool) (a : Fin M) :=
  if (q a).partition = part then value (q a) j p b else 0

def tally (j : ℕ) (p : Picks) (b : Bool) (l : List (Fin M)) :=
  (l.map (charge q part j p b)).sum

def vote (j : ℕ) (p : Picks) : Bool :=
  decide (tally q part j p false (related q j) ≤ tally q part j p true (related q j))

def prefixBits : ℕ → Picks
  | 0 => fun _ => false
  | j+1 => setBit (prefixBits j) j (vote q part j (prefixBits j))

structure Valid (N : ℕ) (q : Fin M → Request) : Prop where
  short : ∀ a, (q a).scope.length ≤ 18
  labels : ∀ a, ∀ i ∈ (q a).scope, i < N
  nd : ∀ a, (q a).scope.Nodup

theorem cost_le (h : Valid N q) (j : ℕ) (p : Picks) (b : Bool) (l : List (Fin M)) :
    tally q part j p b l ≤ 2^18*l.length := by
  induction l with
  | nil => simp [tally]
  | cons x l ih =>
    have cap : charge q part j p b x ≤ 2^18 := by
      unfold charge
      split
      · exact bound _ _ _ _ (h.short x)
      · exact Nat.zero_le _
    change charge q part j p b x + tally q part j p b l ≤ _
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem order {l r} (same : List.Perm l r) (j : ℕ) (p : Picks) (b : Bool) :
    tally q part j p b l = tally q part j p b r := (same.map _).sum_eq

theorem local_mass (h : Valid N q) (j k : ℕ) (size : j+1+k = N) (p : Picks) (b : Bool)
    (l : List (Fin M)) :
    tally q part j p b (incident q j l) =
    mass q (List.range' (j+1) k) (setBit p j b) (incident q j (group q l part)) := by
  have score_eq (a : Fin M) : value (q a) j p b =
      Simultaneous.weight (q a) * score (q a).want (List.range' (j+1) k) (setBit p j b) (q a).scope := by
    unfold value
    congr 1
    have eq (ds : List ℕ) (ok : ∀ i ∈ ds, i < N) :
        assignedScore (q a).want (openAfter j) (setBit p j b) ds =
        score (q a).want (List.range' (j+1) k) (setBit p j b) ds := by
      induction ds with
      | nil => rfl
      | cons x xs ih =>
        have iff : x ∈ List.range' (j+1) k ↔ j < x := by
          have := ok _ List.mem_cons_self
          rw [List.mem_range']
          constructor
          · rintro ⟨i,lo,hi⟩;omega
          intro hx; exact ⟨x-(j+1),by omega,by omega⟩
        simp only [assignedScore,score,openAfter,decide_eq_true_eq,iff,
          ih (fun i m => ok i (.tail _ m))]
    exact eq _ (h.labels a)
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tally,incident,group] at ih ⊢
    by_cases hit : (q a).scope.contains j = true <;>
      by_cases color : (q a).partition = part <;>
      simp only [List.filter_cons,hit,color,beq_iff_eq,ite_true,ite_false,
        List.map_cons,List.sum_cons,charge,score_eq,mass,ih,Nat.zero_add] <;> grind

theorem finish_eq (h : Valid N q) (j k : ℕ) (size : j+k = N) :
    chooseBits q (groupAt q part) (List.range' j k) (prefixBits q part j) =
      prefixBits q part N := by
  induction k generalizing j with
  | zero => simp at size;rw [size];rfl
  | succ k ih =>
    have eq : vote q part j (prefixBits q part j) =
        prefer q j (List.range' (j+1) k) (prefixBits q part j) (groupAt q part) := by
      unfold vote related groupAt prefer
      rw [local_mass q part h j k (by omega),local_mass q part h j k (by omega)]
    rw [List.range'_succ,chooseBits,← eq,← prefixBits]
    exact ih (j+1) (by omega)

theorem survivors_bound (h : Valid N q) :
    let t := majority q (List.finRange M)
    let p := prefixBits q t N
    M ≤ Simultaneous.factor * ((groupAt q t).filter fun a => accepts (q a) p).length := by
  let t := majority q (List.finRange M)
  let as := groupAt q t
  have initial := mass_start q as (List.range' 0 N) (prefixBits q t 0)
    (fun a _ i m => by simp [h.labels a i m])
  have steps := chooseBits_mass q as (List.range' 0 N) (prefixBits q t 0)
  rw [show as = groupAt q t from rfl,finish_eq q t h 0 N (by omega)] at steps
  have last := mass_end q as (prefixBits q t N) (fun a _ => h.short a)
  have scaled := Nat.mul_le_mul_left 3 (initial.trans (steps.trans last))
  have maj := majority_size q (List.finRange M)
  rw [List.length_finRange] at maj
  exact maj.trans (by rw [Nat.mul_assoc];exact scaled)

theorem visits (h : Valid N q) :
    ((List.range N).map fun j => (related q j).length).sum ≤ 18*M := by
  have eq (l : List ℕ) :
      (l.map fun j => (related q j).length).sum = traffic (fun j => related q j) l := by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,traffic,ih]
  rw [eq]
  simpa [related] using traffic_le q (List.finRange M) (List.range N) List.nodup_range
    (fun a _ => h.short a)

#print axioms survivors_bound
#print axioms visits
end DFlat.Ram.Vote
