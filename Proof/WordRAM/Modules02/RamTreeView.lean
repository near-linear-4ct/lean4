import RamPeelTree

/-! Compute off-ring component labels and, for every cycle, the labels
on its two sides. The arrays are real input to the postorder routine. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Physical Plane Plane.Rotation Plane.Rotation.Laminar
variable {n m f w : ℕ} {G : Rotation n m f} {ds : List (List (Plane.Dart m))} {s u : State}

theorem transport (tab : CycleUnpack.Tables G ds s) (count : u.regs 600 = s.regs 600)
    (lengths : u.arrs 600 = s.arrs 600) (darts : u.arrs 601 = s.arrs 601)
    (mem : u.arrs 602 = s.arrs 602) : CycleUnpack.Tables G ds u := by
  exact ⟨⟨count.trans tab.count,by rw [lengths];exact tab.lengths,by rw [darts];exact tab.darts⟩,
    by rw [mem];exact tab.memberCapacity,by rw [mem];exact tab.member,by rw [mem];exact tab.outside⟩

theorem flags (tab : CycleUnpack.Tables G ds s) (fit : ds.length < 2^w) :
    ∀ x : Fin (n+1), ∃ b, (s.arrs 602)[x.val]? = some b ∧ b < 2^w ∧ (b = 0 ↔ offRings G ds x) := by
  intro x
  by_cases out : offRings G ds x
  · exact ⟨0,tab.outside _ (fun i => out _ (ds.get_mem i)),by omega,iff_of_true rfl out⟩
  have ex : ∃ d ∈ ds, x ∈ d.map G.tail := by
    by_contra h
    exact out (fun d m p => h ⟨d,m,p⟩)
  obtain ⟨d,h,no⟩ := ex
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i+1,(tab.member ⟨i,hi⟩ x).mpr no,by omega,by simp [out]⟩

structure View (G : Rotation n m f) (ds : List (List (Plane.Dart m))) (s : State)
    (obs : ∀ d ∈ ds, G.Obstructing d) where
  rings : CycleUnpack.Tables G ds s
  labels : RingComponents.Labels G ds s
  incidence : TreeEdges.Incidences G ds (TreeEdges.firstPositive obs) labels.root s

variable {obs : ∀ d ∈ ds, G.Obstructing d}

theorem View.rooted (v : View G ds s obs) (tri : G.Triangulated)
    (free : ∀ d ∈ ds, G.Chordless d) (sep : Apart G ds) (x) (off : offRings G ds x) :
    ∃ T : Tree (n+1) ds.length, T.root = v.labels.root x ∧ Nonempty (TreeAt T s) := by
  obtain ⟨T,eq,_,_,model⟩ := tree_of_incidences tri obs free sep v.labels _ v.incidence off
  exact ⟨T,eq,model⟩

def prepare := Cmd.seq RingComponents.componentProgram TreeEdges.treeEdges

theorem ram_prepare (tri : G.Triangulated) (free : ∀ d ∈ ds, G.Chordless d)
    (sep : Apart G ds) (tab : CycleUnpack.Tables G ds s) (order : s.regs 30 = n+1)
    (ends : Endpoints s G) (arr : Arrays s G) (width : wordSize 4 (n+1) ≤ w)
    (fit : 20*(n+1)+2*m+100 < 2^w) :
    ∃ t k, Exec w prepare s t k ∧ k ≤ 5660*(n+1) ∧
      t.regs 30 = n+1 ∧ Endpoints t G ∧ Arrays t G ∧
      (∀ j : ℕ, j ≥ 606+1 → t.arrs j = s.arrs j) ∧ Nonempty (View G ds t obs) := by
  have count := CycleUnpack.cycle_count_le obs sep
  obtain ⟨u,k,first,tm,⟨lab⟩,mem,n',e',c'⟩ := RingComponents.ram_ring_components tri tab order
    ends width (by omega)
  have same (i : ℕ) (valid : i = 36 ∨ i = 37 ∨ i = 220 ∨ i = 221 ∨ 600 ≤ i ∧ i ≠ 603 ∧ i ≠ 606) :
      u.arrs i = s.arrs i := by
    apply mem
    · change i ≠ 603;omega
    · change i ≠ 606;omega
    · change i < 420 ∨ 424 < i;omega
    · rcases valid with rfl|rfl|rfl|rfl|large
      all_goals try decide
      have bound : ∀ j ∈ KempeGraph.scratchArrays, j < 600 := by decide
      exact fun h => Nat.not_lt_of_le large.1 (bound i h)
  have tables := transport tab c' (same 600 (by decide)) (same 601 (by decide)) (same 602 (by decide))
  have start : Endpoints u G := by
    refine ⟨e'.trans ends.1,?_⟩
    intro a;rw [same _ (by split <;> simp)];exact ends.2 a
  have arrays : Arrays u G := by
    intro a;rw [same 220 (by decide),same 221 (by decide)];exact arr _
  obtain ⟨t,j,second,cost,data,ar,reg⟩ := TreeEdges.ram_tree_edges tri obs free sep lab.root
    tables start arrays (fun x _ => lab.atLabel x) fit
  have fix (i : ℕ) (lo : i ≤ 603 ∨ 606 < i) : t.arrs i = u.arrs i :=
    ar i (by omega : i ≠ 604) (by omega : i ≠ 605)
  have low (i : ℕ) (le : i ≤ 600) : t.regs i = u.regs i :=
    reg _ (by omega : i ≠ 606) (by omega : i ≠ 607) (by omega : i ≠ 608) (by omega : i ≠ 609)
  have rings := transport tables (low 600 le_rfl) (fix 600 (by decide)) (fix 601 (by decide)) (fix 602 (by decide))
  let labels : RingComponents.Labels G ds t :=
    ⟨lab.root,fun x => by rw [fix 603 (by decide)];exact lab.atLabel _,lab.component⟩
  refine ⟨_,_,first.seq second,by omega,(low 30 (by decide)).trans (n'.trans order),
    ⟨(low 37 (by decide)).trans start.1,?_⟩,?_,?_,⟨rings,labels,data⟩⟩
  · intro a;rw [fix _ (by split <;> decide)];exact start.2 a
  · intro a;rw [fix 220 (by decide),fix 221 (by decide)];exact arrays _
  · intro i hi;exact (fix i (by omega)).trans (same _ (by omega))

#print axioms ram_prepare
end DFlat.Ram.Peel
