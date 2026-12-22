import RamOffer

/-! Offer recognized patch assignments in the same order as their route
enumeration. Every offer uses its seed as an interior vertex. -/

namespace DFlat.Ram.Local
open DFlat.Ram.Probe Plane Trace Structure

variable {n m f : ℕ} {G : Rotation n m f}

def patchEntry (r : G.Rows) (g : Patch) (tag : List ℕ) (u : Find.MapV n) : Entry (n+1) :=
  item r ((vertices g).map u) (tag ++ record g u)

def patchGroup (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (tag : List ℕ) (x : Fin (n+1)) : List (Entry (n+1)) :=
  (((Find.enumerate r [a.1] (fun _ => x) (Find.routes g 5)).filter
    (fun v => Find.check r g a l v && inducedAt r g v)).map (patchEntry r g tag))

def patchGroupMode (ind : Bool) (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (tag : List ℕ) (x : Fin (n+1)) : List (Entry (n+1)) :=
  (((Find.enumerate r [a.1] (fun _ => x) (Find.routes g 5)).filter
    (fun v => Find.check r g a l v && (!ind || inducedAt r g v))).map (patchEntry r g tag))

@[simp] theorem patchGroupMode_true (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (tag : List ℕ) (x : Fin (n+1)) :
    patchGroupMode true r g a l tag x = patchGroup r g a l tag x := rfl

theorem patchGroupMode_false (r : G.Rows) (g : Patch) (a : Spoke) (l : List Spoke)
    (tag : List ℕ) (x : Fin (n+1)) :
    patchGroupMode false r g a l tag x =
      (((Find.enumerate r [a.1] (fun _ => x) (Find.routes g 5)).filter
        (Find.check r g a l)).map (patchEntry r g tag)) := by
  simp [patchGroupMode]

private theorem enumerate_keeps (r : G.Rows) (ps : List Find.Instruction) (seen : List ℕ)
    (v : Find.MapV n) {u : Find.MapV n} {j : ℕ} (hj : j ∈ seen)
    (hu : u ∈ Find.enumerate r seen v ps) : u j = v j := by
  induction ps generalizing seen v with
  | nil =>
    simp only [Find.enumerate, List.mem_singleton] at hu
    subst u
    rfl
  | cons p ps ih =>
    rw [Find.enumerate] at hu
    split at hu
    next visit =>
      obtain ⟨d, _, found⟩ := List.mem_flatMap.mp hu
      have unchanged : j ≠ p.2 := fun eq => visit.2 (eq ▸ hj)
      simpa only [Find.write, ite_eq_right unchanged] using
        ih (p.2 :: seen) (Find.write v p.2 (G.head d)) (List.mem_cons_of_mem _ hj) found
    · exact ih seen v hj hu

theorem patch_seed_mem (r : G.Rows) {g : Patch} {a : Spoke} {l : List Spoke}
    (belt : Belt g a l) (x : Fin (n+1)) {u : Find.MapV n}
    (hu : u ∈ Find.enumerate r [a.1] (fun _ => x) (Find.routes g 5)) :
    x ∈ (vertices g).map u := by
  have root : a.1 ∈ vertices g := mem_vertices.mpr (belt.linked a (by simp)).1
  exact List.mem_map.mpr
    ⟨a.1, root, enumerate_keeps r _ _ _ (List.mem_cons_self : a.1 ∈ [a.1]) hu⟩

variable {P : Site → Prop} {x : Node}

theorem patch_live_mode (ind : Bool) (h : Vertex P x) (ready : ∀ i, P i → Ready i)
    {g : Patch} {a : Spoke} {l : List Spoke} (belt : Belt g a l)
    (tag : List ℕ) (small : ∀ k ∈ tag, k ≤ 12) :
    Live P (fun i => patchGroupMode ind (row i) g a l tag (x i)) := by
  apply Live.bind (enumerateConstPlan (Find.routes g 5) [a.1] x h)
  intro vs
  let Q (i : Site) := P i ∧
    Find.enumerate (row i) [a.1] (fun _ => x i) (Find.routes g 5) =
      vs.map (fun b j => b.1 j i) ∧ ∀ b ∈ vs, Assigned i b
  let value (i : Site) (b : Assignment) := fun j => b.1 j i
  let guard (i : Site) (b : Assignment) := validMode ind i g a l (value i b)
  let offer (i : Site) (b : Assignment) := patchEntry (row i) g tag (value i b)
  have single (b : Assignment) (hb : b ∈ vs) :
      Live Q (fun i => if guard i b then [offer i b] else []) := by
    have known (j : ℕ) : Vertex Q (b.1 j) :=
      Assigned.vertex (fun i hi => hi.2.2 b hb) j
    apply Live.branch (recognize_mode ind known belt)
    · let B (i : Site) := Q i ∧ guard i b = true
      let nodes := (vertices g).map b.1
      have read (j : ℕ) : Vertex B (b.1 j) := (known j).mono fun _ hi => hi.1
      have bounded (i : Site) (hi : B i) (j : ℕ) (hj : j ∈ vertices g) :
          ((row i).incident (b.1 j i)).length ≤ 12 := by
        have checked := hi.2
        simp only [guard, validMode, Find.check, Bool.and_eq_true] at checked
        have atVertex := List.all_eq_true.mp checked.1.1 j hj
        simp only [Find.checkVertex, Bool.and_eq_true, decide_eq_true_eq] at atVertex
        exact (low_iff _).mp atVertex.1.1.1.1
      have tagWords : Block model B (fun _ => tag) := by
        apply sameBlock (symbolic tag (words := fun _ k => k) ?_)
        · intro i _
          simp
        · intro k hk
          exact Word.const k fun i _ =>
            (small k hk).trans_lt ((Nat.lt_succ_self 12).trans i.big)
      have values : Block model B (fun i => record g (value i b)) :=
        symbolic (List.range (g.ring + g.inner)) (fun j _ => read j)
      refine (Live.single nodes (fun y hy => ?_) (fun i hi y hy => ?_)
        (fun i hi => ready i hi.1.1) (tagWords.append values)).congr ?_
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact read j
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact bounded i hi j hj
      · intro i hi
        simp [nodes, offer, patchEntry, value, hi.2, List.map_map, Function.comp_def]
    · exact (Live.nil _).congr (fun i hi => by simp [show guard i b = false from hi.2])
  have offers (bs : List Assignment) (sub : bs ⊆ vs) :
      Live Q (fun i => (bs.filter (guard i)).map (offer i)) := by
    induction bs with
    | nil => exact Live.nil _
    | cons b bs ih =>
      have rest := ih (fun a ha => sub (List.mem_cons_of_mem _ ha))
      refine ((single b (sub List.mem_cons_self)).append rest).congr ?_
      intro i _
      cases bit : guard i b <;> simp [bit]
  refine (offers vs (fun _ hy => hy)).congr ?_
  intro i hi
  simp only [patchGroupMode, hi.2.1, List.filter_map, List.map_map, Function.comp_def,
    offer, guard, validMode, inducedAt_row, value]

theorem patch_live (h : Vertex P x) (ready : ∀ i, P i → Ready i)
    {g : Patch} {a : Spoke} {l : List Spoke} (belt : Belt g a l)
    (tag : List ℕ) (small : ∀ k ∈ tag, k ≤ 12) :
    Live P (fun i => patchGroup (row i) g a l tag (x i)) := by
  simpa only [patchGroupMode_true] using patch_live_mode true h ready belt tag small

end DFlat.Ram.Local
