import RamVote
import GraphMinor.Compute.Logic

/-! Read live request lists from their heads, successor words and record
indices. Every nonzero pointer is one more than its slot number. -/

namespace DFlat.Ram.Incidence
open GraphMinor.Compute Simultaneous

inductive Chain (s : State) (bound M : ℕ) : ℕ → List (Fin M) → Prop
  | nil : Chain s bound M 0 []
  | cons {slot next : ℕ} {req : Fin M} {ids : List (Fin M)}
      (fresh : slot < bound)
      (link : (s.arrs 453)[slot]? = some next)
      (record : (s.arrs 454)[slot]? = some req.val)
      (rest : Chain s bound M next ids) :
      Chain s bound M (slot+1) (req::ids)

variable {s t : State} {N M bound bound' pointer : ℕ} {ids : List (Fin M)}

theorem Chain.head_le (h : Chain s bound M pointer ids) : pointer ≤ bound := by
  cases h with
  | nil => exact Nat.zero_le _
  | cons lt _ _ _ => exact lt

theorem Chain.of_arrs_eq (h : Chain s bound M pointer ids)
    (links : t.arrs 453 = s.arrs 453) (records : t.arrs 454 = s.arrs 454) :
    Chain t bound M pointer ids := by
  induction h with
  | nil => exact .nil
  | cons fresh link record _ ih =>
    exact .cons fresh (by simpa [links] using link) (by simpa [records] using record) ih

theorem Chain.mono (h : Chain s bound M pointer ids) (le : bound ≤ bound') :
    Chain s bound' M pointer ids := by
  induction h with
  | nil => exact .nil
  | cons fresh link record _ ih => exact .cons (fresh.trans_le le) link record ih

/-- Intermediate tables with room for all request slots and a bound on live slots. -/
structure Tables (s : State) (N M bound : ℕ) (expected : Fin N → List (Fin M)) : Prop where
  heads : (s.arrs 452).length = N
  links : (s.arrs 453).length = 18*M
  records : (s.arrs 454).length = 18*M
  index : ∀ j, ∃ head ids, (s.arrs 452)[j.val]? = some head ∧
    Chain s bound M head ids ∧ ids.Perm (expected j)

def Index (s : State) (N : ℕ) {M : ℕ} (q : Fin M → Request) : Prop :=
  Tables s N M (18*M) (fun j => Simultaneous.incident q j.val (List.finRange M))

theorem Index.chain {q : Fin M → Request} (h : Index s N q) (j : Fin N) :
    ∃ head ids, (s.arrs 452)[j.val]? = some head ∧ Chain s (18*M) M head ids ∧
      ids.Perm (Simultaneous.incident q j.val (List.finRange M)) :=
  h.index j

variable {expected expected' : Fin N → List (Fin M)}

theorem Tables.of_arrs_eq (h : Tables s N M bound expected)
    (heads : t.arrs 452 = s.arrs 452) (links : t.arrs 453 = s.arrs 453)
    (records : t.arrs 454 = s.arrs 454) : Tables t N M bound expected := by
  refine ⟨(congrArg List.length heads).trans h.heads, (congrArg List.length links).trans h.links,
    (congrArg List.length records).trans h.records, ?_⟩
  intro j
  obtain ⟨ptr, ids, read, chain, perm⟩ := h.index j
  exact ⟨ptr, ids, by simpa [heads] using read, chain.of_arrs_eq links records, perm⟩

theorem Tables.congr (h : Tables s N M bound expected) (le : bound ≤ bound')
    (same : ∀ j, (expected j).Perm (expected' j)) : Tables s N M bound' expected' := by
  refine ⟨h.heads, h.links, h.records, ?_⟩
  intro j
  obtain ⟨head, ids, read, chain, perm⟩ := h.index j
  exact ⟨head, ids, read, chain.mono le, perm.trans (same j)⟩

theorem Tables.empty
    (heads : s.arrs 452 = List.replicate N 0)
    (links : (s.arrs 453).length = 18*M) (records : (s.arrs 454).length = 18*M) :
    Tables s N M 0 (fun _ => []) := by
  refine ⟨by simp [heads], links, records, ?_⟩
  intro j
  exact ⟨0, [], by simp [heads, j.isLt], .nil, List.Perm.nil⟩

/-- The effect of one insertion into a live request chain. -/
def pushState (s : State) (slot label head req : ℕ) : State :=
  ((s.writeArr 453 slot head).writeArr 454 slot req).writeArr 452 label (slot+1)

theorem Tables.push (h : Tables s N M bound expected) (room : bound < 18*M)
    (j : Fin N) (req : Fin M) {head : ℕ} (headWord : (s.arrs 452)[j.val]? = some head) :
    Tables (pushState s bound j.val head req.val) N M (bound+1)
      (fun i => if i = j then req :: expected i else expected i) := by
  let u := pushState s bound j.val head req.val
  have atHead : u.arrs 452 = (s.arrs 452).set j.val (bound+1) := by simp [u, pushState]
  have atLink : u.arrs 453 = (s.arrs 453).set bound head := by simp [u, pushState]
  have atRecord : u.arrs 454 = (s.arrs 454).set bound req.val := by simp [u, pushState]
  have stable {p : ℕ} {as : List (Fin M)} (chain : Chain s bound M p as) :
      Chain u (bound+1) M p as := by
    induction chain with
    | nil => exact .nil
    | cons fresh link record _ ih =>
      refine .cons (fresh.trans_le (Nat.le_succ _)) ?_ ?_ ih
      · rw [atLink, List.getElem?_set_ne (Nat.ne_of_gt fresh)]
        exact link
      · rw [atRecord, List.getElem?_set_ne (Nat.ne_of_gt fresh)]
        exact record
  change Tables u N M (bound+1) (fun i => if i = j then req :: expected i else expected i)
  refine ⟨by simpa [atHead] using h.heads, by simpa [atLink] using h.links,
    by simpa [atRecord] using h.records, ?_⟩
  intro i
  obtain ⟨ptr, ids, read, chain, perm⟩ := h.index i
  by_cases eq : i = j
  · subst i
    have ptrEq := Option.some.inj (read.symm.trans headWord)
    subst ptr
    refine ⟨bound+1, req::ids, ?_, .cons (Nat.lt_succ_self _) ?_ ?_ (stable chain), ?_⟩
    · rw [atHead, List.getElem?_set_self (h.heads.symm ▸ j.isLt)]
    · rw [atLink, List.getElem?_set_self (h.links.symm ▸ room)]
    · rw [atRecord, List.getElem?_set_self (h.records.symm ▸ room)]
    · exact (ite_eq_left rfl).symm ▸ List.Perm.cons _ perm
  · refine ⟨ptr, ids, ?_, stable chain, ?_⟩
    · rw [atHead, List.getElem?_set_ne (fun same => eq (Fin.ext same.symm))]
      exact read
    · simpa [eq] using perm

end DFlat.Ram.Incidence
