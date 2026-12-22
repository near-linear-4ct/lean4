import RamSeekStep
import GraphMinor.Compute.Logic

/-! Build the restricted rotation tables by visiting every new dart in
numeric order. The first-return read bound pays for the full sweep. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Restrict

private def dartCount : Expr := .op .mul (.const 2) (.reg 153)

def seekAll : Cmd :=
  .seq (.alloc 231 dartCount) (.seq (.alloc 232 dartCount)
    (.seq (.assign 160 (.const 0)) (forUp 160 dartCount seekStep)))

def RestrictedArrays {m k l : Nat} (s : State) (H : Rotation m k l) : Prop :=
  ∀ a, (s.arrs 231)[idx a]? = some (idx (H.step (Plane.rev a))) ∧
    (s.arrs 232)[idx a]? = some (idx (H.step a))

private def dartAt (k i : Nat) (lt : i < 2*k) : Plane.Dart k :=
  (⟨i/2,by omega⟩, decide (i%2 = 1))

private theorem dartAt_idx {k i : Nat} (lt : i < 2*k) : idx (dartAt k i lt) = i := by
  by_cases bit : i%2 = 1 <;> simp [idx, dartAt, bit] <;> omega

private def seekFee {k : Nat} (steps : Plane.Dart k → Nat) (i : Nat) : Nat :=
  if lt : i < 2*k then steps (dartAt k i lt) else 0

private theorem seekFee_sum {k : Nat} (steps : Plane.Dart k → Nat) :
    (∑ i ∈ Finset.range (2*k), seekFee steps i) = ((dirs (List.finRange k)).map steps).sum := by
  have codes : (dirs (List.finRange k)).toFinset.image idx = Finset.range (2*k) := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact Add.bound a
    · intro lt
      exact ⟨dartAt k i lt, dirs_mem _, dartAt_idx lt⟩
  rw [← codes, Finset.sum_image]
  · calc
      _ = ∑ a ∈ (dirs (List.finRange k)).toFinset, steps a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [seekFee, dite_eq_left (Add.bound a), Add.code_injective (dartAt_idx (Add.bound a))]
      _ = _ := List.sum_toFinset _ (dirs_nodup (List.nodup_finRange _))
  · exact fun _ _ _ _ h => Add.code_injective h

private theorem seek_filled {k i : Nat} {a : Plane.Dart k} {xs : List Nat}
    {place value : Plane.Dart k → Nat} (atI : idx a = i) (distinct : Function.Injective place)
    (room : place a < xs.length)
    (before : ∀ b, idx b < i → xs[place b]? = some (value b)) :
    ∀ b, idx b < i+1 → (xs.set (place a) (value a))[place b]? = some (value b) := by
  intro b hb
  by_cases now : idx b = i
  · have eq := Add.code_injective (now.trans atI.symm)
    subst b
    exact List.getElem?_set_self room
  · have ne : place a ≠ place b := fun eq => now ((congrArg idx (distinct eq)).symm.trans atI)
    rw [List.getElem?_set_ne ne]
    exact before b (by omega)

theorem ram_seek_all {w n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop} {s : State} (r : G.Restriction H v keep)
    (word : 2*e+2*k+20 < 2^w) (arrays : Arrays s G) (mapped : SeekMap w keep s)
    (direct : ∀ i : Fin k, (s.arrs 226)[(r.edge i).val]? = some (i.val+1))
    (inverse : ∀ i : Fin k, (s.arrs 230)[i.val]? = some (r.edge i).val) (count : s.regs 153 = k) :
    ∃ t time, Exec w seekAll s t time ∧ time ≤ 250*(e+k+1) ∧ RestrictedArrays t H ∧
      (t.arrs 231).length = 2*k ∧ (t.arrs 232).length = 2*k ∧
      (∀ j : Arr, j ≠ 231 → j ≠ 232 → t.arrs j = s.arrs j) ∧
      ∀ j : Reg, j ≠ 150 → j ≠ 160 → j ≠ 161 → j ≠ 162 → t.regs j = s.regs j := by
  obtain ⟨steps,walk,total⟩ := r.skip_cost
  let fee (i : Nat) := 100+10*seekFee steps i
  let Inv (i : Nat) (u : State) : Prop :=
    u.regs 160 = i ∧ (u.arrs 231).length = 2*k ∧ (u.arrs 232).length = 2*k ∧
      (∀ j : Arr, j ≠ 231 → j ≠ 232 → u.arrs j = s.arrs j) ∧
      (∀ j : Reg, j ≠ 150 → j ≠ 160 → j ≠ 161 → j ≠ 162 → u.regs j = s.regs j) ∧
      (∀ a : Plane.Dart k, idx a < i → (u.arrs 231)[idx (Plane.rev a)]? = some (idx (H.step a))) ∧
      (∀ a : Plane.Dart k, idx a < i → (u.arrs 232)[idx a]? = some (idx (H.step a)))
  let spinInit := s.setArr 231 (List.replicate (2*k) 0)
  let stepInit := spinInit.setArr 232 (List.replicate (2*k) 0)
  let initial := stepInit.setReg 160 0
  have start : Inv 0 initial := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [initial, stepInit, spinInit]
    · simp [initial, stepInit]
    · intro j spin step
      simp [initial, stepInit, spinInit, spin, step]
    · intro j _ cursor _ _
      simp [initial, stepInit, spinInit, cursor]
    · intro a lt
      omega
    · intro a lt
      omega
  have limit (u : State) (size : u.regs 153 = k) : dartCount.eval w u = some (2*k) := by
    have read : (Expr.reg 153).eval w u = some k := by simp [size, show k < 2^w by omega]
    exact (eval_op (eval_const (by omega)) read).trans (checkWord_of_lt (by omega))
  have test (i : Nat) (_ : i ≤ 2*k) (u : State) (h : Inv i u) :
      u.regs 160 = i ∧ dartCount.eval w u = some (2*k) := by
    have size := (h.2.2.2.2.1 153 (by decide) (by decide) (by decide) (by decide)).trans count
    exact ⟨h.1,limit u size⟩
  have loopBody : ∀ i < 2*k, ⦃Inv i⦄[w] seekStep
      ⦃fun t => Inv (i+1) (t.setReg 160 (i+1)) ∧ t.regs 160 = i⦄ ≤ fun _ => fee i := by
    rintro i lt u ⟨cursor,spinLen,stepLen,arrFrame,regFrame,spinBefore,stepBefore⟩
    let a := dartAt k i lt
    have atI : idx a = i := dartAt_idx lt
    have oldTables : Arrays u G := by
      intro d
      rw [arrFrame 220 (by decide) (by decide), arrFrame 221 (by decide) (by decide)]
      exact arrays d
    have uMap : SeekMap w keep u := by
      unfold SeekMap
      rw [arrFrame 226 (by decide) (by decide)]
      exact mapped
    have uDirect : ∀ j : Fin k, (u.arrs 226)[(r.edge j).val]? = some (j.val+1) := by
      rw [arrFrame 226 (by decide) (by decide)]
      exact direct
    have uInverse : ∀ j : Fin k, (u.arrs 230)[j.val]? = some (r.edge j).val := by
      rw [arrFrame 230 (by decide) (by decide)]
      exact inverse
    obtain ⟨t,ticks,run,time,write,regs⟩ := ram_seek_step r word oldTables uMap uDirect uInverse
      (cursor.trans atI.symm) spinLen stepLen (walk a)
    have newSpin : t.arrs 231 = (u.arrs 231).set (idx (Plane.rev a)) (idx (H.step a)) := by
      rw [write]
      simp
    have newStep : t.arrs 232 = (u.arrs 232).set (idx a) (idx (H.step a)) := by
      rw [write]
      simp
    have spinRoom : idx (Plane.rev a) < (u.arrs 231).length := by rw [spinLen]; exact Add.bound _
    have stepRoom : idx a < (u.arrs 232).length := by rw [stepLen]; exact Add.bound _
    have spinInj : Function.Injective (fun d : Plane.Dart k => idx (Plane.rev d)) := by
      intro a b eq
      simpa only [rev_rev] using congrArg Plane.rev (Add.code_injective eq)
    have stepInj : Function.Injective (fun d : Plane.Dart k => idx d) := fun _ _ => Add.code_injective
    have nextSpin := seek_filled atI spinInj spinRoom spinBefore
    have nextStep := seek_filled atI stepInj stepRoom stepBefore
    refine ⟨t,ticks,run,?_,⟨rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa [fee, seekFee, lt, a] using time
    · change (t.arrs 231).length = 2*k
      rw [newSpin, List.length_set, spinLen]
    · change (t.arrs 232).length = 2*k
      rw [newStep, List.length_set, stepLen]
    · intro j spin step
      change t.arrs j = s.arrs j
      rw [write, State.writeArr_arrs_ne _ _ _ spin, State.writeArr_arrs_ne _ _ _ step]
      exact arrFrame j spin step
    · intro j h150 h160 h161 h162
      rw [State.setReg_regs_ne _ _ h160, regs j h150 h161 h162]
      exact regFrame j h150 h160 h161 h162
    · intro b hb
      change (t.arrs 231)[idx (Plane.rev b)]? = some (idx (H.step b))
      rw [newSpin]
      exact nextSpin b hb
    · intro b hb
      change (t.arrs 232)[idx b]? = some (idx (H.step b))
      rw [newStep]
      exact nextStep b hb
    · exact (regs 160 (by decide) (by decide) (by decide)).trans cursor
  obtain ⟨t,ticks,loop,time,done⟩ :=
    Triple.forUp_sum Inv (2*k) fee (by omega) (by omega) test loopBody _ start
  have initSpin : Exec w (.alloc 231 dartCount) s spinInit (3+2*k) := .alloc (limit s count)
  have initStep : Exec w (.alloc 232 dartCount) spinInit stepInit (3+2*k) := .alloc (limit spinInit count)
  have initCursor : Exec w (.assign 160 (.const 0)) stepInit initial 2 := exec_setc (by omega)
  obtain ⟨_,spinLen,stepLen,arrFrame,regFrame,spin,step⟩ := done
  refine ⟨t,_,initSpin.seq (initStep.seq (initCursor.seq loop)),?_,?_,spinLen,stepLen,arrFrame,regFrame⟩
  · change ticks ≤ 5 + ∑ j ∈ Finset.range (2*k), (9 + (100 + 10*seekFee steps j)) at time
    simp only [← Nat.add_assoc, show 9 + 100 = 109 from rfl, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, seekFee_sum] at time
    have linear := Nat.mul_le_mul_left 10 total
    omega
  · intro a
    exact ⟨by simpa only [rev_rev] using spin (Plane.rev a) (Add.bound _), step a (Add.bound _)⟩

end DFlat.Ram.Physical
