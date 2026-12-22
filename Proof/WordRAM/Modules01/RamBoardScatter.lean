import RamProbe

/-! Apply a fixed finite list of indexed writes. Each expression is read
from the input state and only uses storage preserved by all the writes. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

structure Write where
  array : Arr
  index : Expr
  value : Expr

structure Edit where
  array : Arr
  index : Nat
  value : Nat

def Write.cmd (p : Write) : Cmd := .write p.array p.index p.value

def Write.cost (p : Write) : Nat := p.index.cost+p.value.cost+1

def scatter : List Write → Cmd
  | [] => .skip
  | p::ps => .seq p.cmd (scatter ps)

def scatterCost (ps : List Write) : Nat := (ps.map Write.cost).sum+1

def applyEdits (s : State) (xs : List Edit) : State :=
  xs.foldl (fun t x => t.writeArr x.array x.index x.value) s

theorem edits_regs (xs : List Edit) (s : State) : (applyEdits s xs).regs = s.regs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    exact ih (s.writeArr x.array x.index x.value)

theorem edits_length (xs : List Edit) (s : State) (a : Arr) :
    ((applyEdits s xs).arrs a).length = (s.arrs a).length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((applyEdits (s.writeArr x.array x.index x.value) xs).arrs a).length =
      (s.arrs a).length
    rw [ih]
    by_cases h : a = x.array <;> simp [h]

theorem edits_frame (xs : List Edit) (s : State) (a : Arr)
    (notWritten : ∀ x ∈ xs, a ≠ x.array) : (applyEdits s xs).arrs a = s.arrs a := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change (applyEdits (s.writeArr x.array x.index x.value) xs).arrs a = s.arrs a
    rw [ih _ (fun y hy => notWritten y (.tail _ hy))]
    exact State.writeArr_arrs_ne _ _ _ (notWritten x List.mem_cons_self)

theorem edits_cell (xs : List Edit) (s : State) (a : Arr) (i : Nat)
    (unchanged : ∀ x ∈ xs, x.array ≠ a ∨ x.index ≠ i) :
    ((applyEdits s xs).arrs a)[i]? = (s.arrs a)[i]? := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change ((applyEdits (s.writeArr x.array x.index x.value) xs).arrs a)[i]? =
      (s.arrs a)[i]?
    rw [ih _ (fun y hy => unchanged y (.tail _ hy))]
    rcases unchanged x List.mem_cons_self with ne|ne
    · rw [State.writeArr_arrs_ne _ _ _ ne.symm]
    · by_cases same : x.array = a
      · rw [← same,State.writeArr_arrs_self,List.getElem?_set_ne ne]
      · rw [State.writeArr_arrs_ne _ _ _ (fun h => same h.symm)]

theorem edits_written (xs : List Edit) (s : State) (a : Arr) (i z : Nat)
    (bounded : i < (s.arrs a).length)
    (written : ∃ x ∈ xs, x.array = a ∧ x.index = i)
    (agree : ∀ x ∈ xs, x.array = a → x.index = i → x.value = z) :
    ((applyEdits s xs).arrs a)[i]? = some z := by
  induction xs generalizing s with
  | nil => obtain ⟨_,h,_⟩ := written; cases h
  | cons x xs ih =>
    change ((applyEdits (s.writeArr x.array x.index x.value) xs).arrs a)[i]? = some z
    by_cases after : ∃ y ∈ xs, y.array = a ∧ y.index = i
    · apply ih _ ?_ after (fun y hy => agree y (.tail _ hy))
      by_cases h : a = x.array <;> simpa [h] using bounded
    · have ex : x.array = a ∧ x.index = i := by
        obtain ⟨y,hy,r,t⟩ := written
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨r,t⟩
        · exact (after ⟨_,hy,r,t⟩).elim
      rw [edits_cell xs _ a i ?_]
      · obtain ⟨rfl,rfl⟩ := ex
        rw [State.writeArr_arrs_self,List.getElem?_set_self bounded,agree x List.mem_cons_self rfl rfl]
      · intro y hy
        by_cases r : y.array = a
        · exact .inr (fun t => after ⟨_,hy,r,t⟩)
        · exact .inl r

theorem scatter_exec {w : Nat} {s : State} {ps : List Write} {xs : List Edit}
    (stable : Arr → Prop)
    (data : List.Forall₂ (fun p x => p.array = x.array ∧ ¬stable x.array ∧
      x.index < (s.arrs x.array).length ∧
      ∀ t : State, t.regs = s.regs → (∀ a, stable a → t.arrs a = s.arrs a) →
        p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value) ps xs) :
    Exec w (scatter ps) s (applyEdits s xs) (scatterCost ps) := by
  induction ps generalizing s xs with
  | nil =>
    cases data
    exact .skip _
  | cons p ps ih =>
    cases data with
    | @cons _ x _ xs ok rest =>
      obtain ⟨dest,nostable,room,words⟩ := ok
      obtain ⟨i,z⟩ := words s rfl (fun _ _ => rfl)
      let u := s.writeArr x.array x.index x.value
      have stay : ∀ a, stable a → u.arrs a = s.arrs a := by
        intro a h
        exact State.writeArr_arrs_ne _ _ _ (fun eq => nostable (eq ▸ h))
      have h : List.Forall₂ (fun q y => q.array = y.array ∧ ¬stable y.array ∧
          y.index < (u.arrs y.array).length ∧
          ∀ t : State, t.regs = u.regs → (∀ a, stable a → t.arrs a = u.arrs a) →
            q.index.eval w t = some y.index ∧ q.value.eval w t = some y.value) ps xs := by
        apply rest.imp
        intro _ y
        rintro ⟨target,ns,bound,read⟩
        refine ⟨target,ns,?_,?_⟩
        · by_cases eq : y.array = x.array
          · simpa [u,eq] using (eq ▸ bound : y.index < (s.arrs x.array).length)
          · simpa [u,eq] using bound
        · exact fun t regs same => read t regs (fun a hj => (same a hj).trans (stay a hj))
      have one : Exec w p.cmd s u p.cost := by
        unfold Write.cmd
        rw [dest]
        exact Exec.write i z room
      have run := one.seq (ih h)
      simpa [scatter,Write.cmd,scatterCost,Write.cost,applyEdits,Nat.add_assoc] using run

end DFlat.Ram.Board
