import RamPeelLoop
import RamPeelInit
import RamPeelStep
import RamPeelTree

/-! Run initialization and the verified peeling loop. The root chosen by
the machine determines the conceptual orientation used in the proof. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

private def allocateOutput : Cmd :=
  .seq (.alloc 613 (.reg 600)) (.seq (.alloc 614 (.reg 600)) (.alloc 615 (.reg 600)))

def peelOrderProgram : Cmd := .seq peelInit (.seq allocateOutput (peelLoop peelStep))

private def ArrayFrame (s t : State) : Prop :=
  ∀ j, j ≠ 610 → j ≠ 611 → j ≠ 612 → j ≠ 613 → j ≠ 614 → j ≠ 615 → t.arrs j = s.arrs j

private def RegFrame (s t : State) : Prop :=
  ∀ j, j < 610 ∨ 619 < j → t.regs j = s.regs j

variable {N m w : ℕ} {s : State}

private theorem incident_all (T : Tree N m) (left right : Fin m → Fin N)
    (orientation : ∀ i, (left i = T.parent i ∧ right i = T.child i) ∨
      (left i = T.child i ∧ right i = T.parent i)) (v : Fin N) :
    incidentPrefix left right m v = incident T Finset.univ v := by
  ext i
  rcases orientation i with ⟨a,b⟩|⟨a,b⟩ <;>
    simp [incidentPrefix, incident, a, b, or_comm]

theorem ram_peel_order (label : Fin N → Fin N) (off : Fin N → Prop)
    (order : s.regs 30 = N) (count : s.regs 600 = m)
    (marks : ∀ x, ∃ b, (s.arrs 602)[x.val]? = some b ∧ b < 2^w ∧ (b = 0 ↔ off x))
    (labels : ∀ x, off x → (s.arrs 603)[x.val]? = some (label x).val)
    (offExists : ∃ x, off x)
    (rooted : ∀ x, off x → ∃ T : Tree N m, T.root = label x ∧ Nonempty (TreeAt T s))
    (fit : N+(m+1)^2+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (root : Fin N) (T : Tree N m) (p : Status N m),
      Exec w peelOrderProgram s t time ∧
      time ≤ 300*(N+m+1) ∧ RootChoice off label root ∧ T.root = root ∧ Nonempty (TreeAt T s) ∧
      Memory T p t ∧ p.output.Perm (List.finRange m) ∧
      (∀ i j : Fin p.output.length,
        T.parent (p.output.get i) = T.child (p.output.get j) → i.val < j.val) ∧
      (∀ j, j ≠ 610 → j ≠ 611 → j ≠ 612 → j ≠ 613 → j ≠ 614 → j ≠ 615 → t.arrs j = s.arrs j) ∧
      ∀ j, j < 610 ∨ 619 < j → t.regs j = s.regs j := by
  obtain ⟨x,hx⟩ := offExists
  obtain ⟨_,_,⟨ends₀⟩⟩ := rooted x hx
  obtain ⟨a,ka,root,init,initTime,rootAt,choice,counts,queue,arrA,regsA⟩ :=
    ram_peel_init (w := w) ends₀.left ends₀.right label off order count ends₀.edgeData
      ends₀.distinct marks labels ⟨x,hx⟩ fit
  obtain ⟨v,offV,rootEq,last⟩ := choice
  obtain ⟨T,rootT,⟨ends⟩⟩ := rooted v offV
  have rootSame : T.root = root := rootT.trans rootEq.symm
  have orientation (i : Fin m) :
      (ends₀.left i = T.parent i ∧ ends₀.right i = T.child i) ∨
        (ends₀.left i = T.child i ∧ ends₀.right i = T.parent i) := by
    have l : ends₀.left i = ends.left i :=
      Fin.ext (Option.some.inj ((ends₀.edgeData i).1.symm.trans (ends.edgeData i).1))
    have r : ends₀.right i = ends.right i :=
      Fin.ext (Option.some.inj ((ends₀.edgeData i).2.symm.trans (ends.edgeData i).2))
    rw [l,r]
    exact ends.orientation i
  have deg (v : Fin N) : degreePrefix ends₀.left ends₀.right m v = degree T Finset.univ v :=
    congrArg Finset.card (incident_all T ends₀.left ends₀.right orientation v)
  have wt (v : Fin N) : weightPrefix ends₀.left ends₀.right m v = weight T Finset.univ v := by
    unfold weightPrefix weight
    rw [incident_all T ends₀.left ends₀.right orientation v]
  have sameQueue : initialLeaves ends₀.left ends₀.right root = initialQueue T := by
    change (List.finRange N).filter (fun v => decide (v ≠ root ∧
      degreePrefix ends₀.left ends₀.right m v = 1)) =
      (List.finRange N).filter (fun v => decide (Leaf T Finset.univ v))
    congr 1
    funext v
    simp only [Leaf,rootSame,deg]
  rw [sameQueue] at queue
  let p := initial T
  have valid : Valid T p := initial_valid T
  let b := a.setArr 613 (List.replicate m 0)
  let c := b.setArr 614 (List.replicate m 0)
  let d := c.setArr 615 (List.replicate m 0)
  have fitM : m < 2^w := by
    have square := (Nat.le_succ m).trans (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (m+1))
    omega
  have readCount : (Expr.reg 600).eval w a = some m := by
    simp [(regsA 600 (by decide)).trans count,fitM]
  have countB : (Expr.reg 600).eval w b = some m := readCount
  have countC : (Expr.reg 600).eval w c = some m := readCount
  have alloc : Exec w allocateOutput a d ((1+m)+((1+m)+(1+m))) :=
    (Exec.alloc (a := 613) readCount).seq
      ((Exec.alloc (a := 614) countB).seq (Exec.alloc (a := 615) countC))
  have unchanged (j : Arr) (h₀ : j ≠ 613) (h₁ : j ≠ 614) (h₂ : j ≠ 615) :
      d.arrs j = a.arrs j := by simp [d,c,b,h₀,h₁,h₂]
  have boot : Memory T p d := by
    refine ⟨rootAt.trans (congrArg Fin.val rootSame.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [d,c,b], by simp [d,c,b], by simp [d],
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    · rw [unchanged 610 (by decide) (by decide) (by decide)]
      exact counts.degreeLength
    · rw [unchanged 611 (by decide) (by decide) (by decide)]
      exact counts.weightLength
    · intro j
      change (d.arrs 610)[j.val]? = some (degree T Finset.univ j)
      rw [unchanged 610 (by decide) (by decide) (by decide),← deg]
      exact counts.degree j
    · intro j
      change (d.arrs 611)[j.val]? = some (weight T Finset.univ j)
      rw [unchanged 611 (by decide) (by decide) (by decide),← wt]
      exact counts.weight j
    · rw [unchanged 612 (by decide) (by decide) (by decide)]
      exact queue.capacity
    · exact queue.head
    · change a.regs 619 = 0+(initialQueue T).length
      simpa only [Nat.zero_add] using queue.tail
    · intro j
      rw [unchanged 612 (by decide) (by decide) (by decide)]
      simpa [p,initial] using queue.read j
  let Rep (q : Status N m) (u : State) := Memory T q u ∧ ArrayFrame s u ∧ RegFrame s u
  have rep : Rep p d := ⟨boot,
    fun j h₀ h₁ h₂ h₃ h₄ h₅ => (unchanged j h₃ h₄ h₅).trans (arrA j h₀ h₁ h₂),regsA⟩
  have advance {q : Status N m} {u : State} {v : Fin N} {rest : List (Fin N)} {i : Fin m}
      (ok : Valid T q) (inv : Rep q u) (front : q.pending = v :: rest) (live : i ∈ q.remaining)
      (leaf : T.child i = v) :
      ∃ t k, Exec w peelStep u t k ∧ k ≤ 120 ∧ Rep (pop T q i rest) t := by
    have data (j : Fin m) : ∃ l r : Fin N,
        (u.arrs 604)[j.val]? = some l.val ∧ (u.arrs 605)[j.val]? = some r.val ∧
          ((l = T.parent j ∧ r = T.child j) ∨ (l = T.child j ∧ r = T.parent j)) := by
      refine ⟨ends.left j,ends.right j,?_,?_,ends.orientation j⟩
      · rw [inv.2.1 604 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (ends.edgeData j).1
      · rw [inv.2.1 605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact (ends.edgeData j).2
    obtain ⟨t,k,run,tm,mem,arr,regs⟩ := ram_peel_step T inv.1 ok front live leaf data fit
    refine ⟨t,k,run,tm,mem,?_ ,?_⟩
    · intro j h₀ h₁ h₂ h₃ h₄ h₅
      exact (arr j h₀ h₁ h₂ h₃ h₄ h₅).trans (inv.2.1 j h₀ h₁ h₂ h₃ h₄ h₅)
    · intro j h
      exact (regs j (h.imp (fun lo => lo.trans (by decide : 610 < 611)) id)).trans (inv.2.2 j h)
  obtain ⟨q,t,k,loop,cost,_,empty,done,mem,arrs,regs⟩ :=
    ram_peel_loop (w := w) T peelStep Rep (by omega) (fun _ _ h => ⟨h.1.head,h.1.tail⟩) advance p valid rep
  have costLoop : k ≤ 3+m*123 := by simpa [p,initial] using cost
  have run : Exec w peelOrderProgram s t _ := init.seq (alloc.seq loop)
  exact ⟨t,_,root,T,q,run,by omega,⟨v,offV,rootEq,last⟩,rootSame,⟨ends⟩,mem,done.output_perm T empty,
    done.child_first T,arrs,regs⟩

end DFlat.Ram.Peel
