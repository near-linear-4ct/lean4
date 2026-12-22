import Ordered

/-! Linear-time discovery, including the independent-set extraction
and the comparison between the two homogeneous families. -/
namespace DFlat.Ram.Local
open Plane Structure Physical GraphMinor.Compute
noncomputable section
variable {n m f : Nat} {G : Rotation n m f} (r : G.Rows) (t : G.Triangulated)

theorem pack_eq {α : Type} (groups : Fin (n+1) → List α)
    (vs : α → List (Fin (n+1))) (data : α → List ℕ)
    (shared : ∀ x, ∀ a ∈ groups x, x ∈ vs a) :
    (Find.pick t.graph vs ((List.finRange (n+1)).flatMap groups)).map
        (fun a => item r (vs a) (data a)) =
    chooseMany ((List.finRange (n+1)).map (fun x =>
      (groups x).map fun a => item r (vs a) (data a))) (fun _ => false) := by
  let g := (List.finRange (n+1)).map groups
  have eq := chooseMany_eq_greedy t.graph vs (fun a => item r (vs a) (data a)) g (fun _ => false)
    (fun _ _ => rfl) (by
      intro a _ x
      simp only [item,neighbourhood,Find.mark,List.mem_flatMap,List.mem_cons,List.mem_map,t.adjacency]
      have same (y : Fin (n+1)) :
          (∃ d ∈ r.incident y, G.head d = x) ↔ G.H y x := by
        simp only [r.mem,Plane.Rotation.H,Plane.adj,Plane.Rotation.head]
      simp only [same]) (by
      intro l m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact ⟨x,shared x⟩)
  simpa only [g,List.map_map,Function.comp_def,List.flatMap_def,Find.pick] using eq

theorem cycle_order :
    chosen (fun r => cycleGroup r) r = (chosenCycles r t).map (cycleEntry r) := by
  have g := pack_eq r t (fun x => (r.candidates x).filter r.check)
    (fun ds => ds.map G.tail) encodeCycle (fun x _ h => cycle_candidate_seed r x h)
  unfold chosenCycles Plane.Rotation.Rows.search
  rw [List.filter_flatMap]
  exact g.symm

theorem patch_order :
    chosen (fun r => offers book r) r = (chosenPatches r t).map (offer book r) :=
  (pack_eq r t (group book r) (supportOf book) (encodeAt book) (seed_in_group book r)).symm

def Returns (t : G.Triangulated) (r : G.Rows) (s : State) (cycles patches : Arr) : Prop :=
  (∃ ds : List (List (Plane.Dart m)),
    s.regs 146 = 0 ∧ Written s cycles (ds.map (cycleEntry r)) ∧
    s.regs 145 = ds.length ∧ n+1 ≤ factor * ds.length ∧
    CyclePlan G (ds.map Sum.inl) ∧
    ∀ d ∈ ds, ∀ x ∈ d.map G.tail, t.graph.degree x ≤ 12) ∨
  (∃ xs : List (PlacementData n),
    s.regs 146 = 1 ∧ Written s patches (xs.map (offer book r)) ∧
    s.regs 145 = xs.length ∧ n+1 ≤ factor * xs.length ∧
    ConfigurationPlan t (xs.map Sum.inr) ∧
    ∀ a ∈ xs, realized t a ∧ ∀ x, patchSupport a x → t.graph.degree x ≤ 12)

theorem result {s : State} {b d : Arr} (out :
    Winner s b d (chosen (fun r => cycleGroup r) r) (chosen (fun r => offers book r) r)) :
    Returns t r s b d := by
  rw [cycle_order r t,patch_order r t] at out
  unfold Winner at out
  rw [List.length_map,List.length_map] at out
  have many := density r t
  split at out
  next better =>
    have lower := many.elim
      (fun h => Nat.le_trans h (Nat.mul_le_mul_left factor (Nat.le_of_lt better))) id
    have plan := picked_patches r t lower
    refine .inr ⟨_,out.1,out.2,out.2.1.trans (List.length_map _),lower,plan,?_⟩
    have sub := Find.subset t.graph (Discovery.used (G:=G)) ((placements book r).map Sum.inr) (fun _ => false)
    change Find.pick _ _ _ ⊆ _ at sub
    rw [patches_pick] at sub
    intro p m
    obtain ⟨xs,eq,all,_⟩ := plan
    have id : chosenPatches r t = xs := List.map_injective_iff.mpr (fun _ _ e => Sum.inr.inj e) eq
    have ok := all p (id ▸ m)
    have cap := (Discovery.patch_ok r t _ ((permuted r _).mp (sub (List.mem_map_of_mem m)))).2.2.2
    exact ⟨⟨ok,CutVertex.z3 _,fun _ => CutVertex.twoBlocks _,CutVertex.z5 t ok.1,
      (Orientation.z4 t ok.1).2⟩,cap⟩
  next le =>
    have lower := many.elim id
      (fun h => Nat.le_trans h (Nat.mul_le_mul_left factor (Nat.le_of_not_lt le)))
    refine .inl ⟨_,out.1,out.2,out.2.1.trans (List.length_map _),lower,picked_cycles r t lower,?_⟩
    intro a mem
    have h := Find.subset t.graph (fun ds => ds.map G.tail) r.search (fun _ => false) mem
    exact ((r.search_iff t).mp h).2.2

theorem selection_ram :
    ∃ (prog : Cmd) (b d : Arr) (C c : ℕ), 225 < b ∧ b < d ∧ 0 < c ∧
    ∀ {n m f} {G : Rotation n m f} {w : ℕ} {s : State} (t : G.Triangulated),
    wordSize c (n+1) ≤ w → s.regs 30 = n+1 →
    Endpoints s G → Arrays s G → Degrees s G →
    ∃ u k, Exec w prog s u k ∧ k ≤ C*(n+1+1) ∧ u.regs 30 = n+1 ∧
      ∃ r : G.Rows, Frame w G r u ∧ Returns t r u b d := by
  obtain ⟨cmd,b,d,C,c,hb,hd,hc,run⟩ := two_pass (F:=fun r => cycleGroup r) (J:=fun r => offers book r) inspect_cycles (inspect_patches book)
  refine ⟨cmd,b,d,C,c,hb,hd,hc,?_⟩
  intro n m f G w s t wide size ends arr deg
  obtain ⟨u,k,ex,tm,nu,r,frame,out⟩ := run t wide size ends arr deg
  exact ⟨u,k,ex,tm,nu,r,frame,result r t out⟩

#print axioms selection_ram
end
end DFlat.Ram.Local
