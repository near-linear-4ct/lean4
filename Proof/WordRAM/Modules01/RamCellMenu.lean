import RamMenuGather
import DFlat.Plane.CellExactDisk
import DFlat.Plane.CellMenuRead

/-! Connect local palette words and the chosen request to the cell-level
reply consumed by the reverse sweep. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Physical Plane Tile Outside DFlat.Cycles
open Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes
variable {n e f m k l pe pf : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Plane.Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {cell : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G cell} {cs : List (Part n L)}

structure MenuAt (s : State) (v : Fin (m+1) → Fin (n+1))
    (q : RingRequest (Fin (n+1))) (xs : List (Palette n)) : Prop where
  count : s.regs 695 = xs.length
  kind : s.regs 696 = q.kind.val
  start : s.regs 697 = q.start.val
  drop : s.regs 698 = q.drop.elim 0 (fun x => x.val+1)
  data : ∀ (j : Fin xs.length) (x : Fin (m+1)),
    (s.arrs 695)[j.val*(m+1)+x.val]? = some ((xs.get j) (v x)).val

variable (t : CellLayout p r cuts) (F : t.board.Filling) (q : Requests p)
  (apart : Apart G L) (j : Fin (l+1))

noncomputable def compactKey (x : Fin (m+1)) : Fin (t.remaining F q-1+1) :=
  t.project F q apart (t.old F x)

theorem read_local (x : Fin (m+1)) :
    t.read F q apart (v x) = compactKey t F q apart x := by
  unfold CellLayout.read compactKey
  simp only [Function.comp_apply]
  have image : ∃ a, v a = v x := ⟨x,rfl⟩
  rw [CellLayout.backIndex,dite_eq_left image,r.vertex_inj _ _ image.choose_spec]

def localRim (length : Nat) (i : Fin 5) : Fin (n+1) := t.original j (i.val%length)

theorem disk_fit {a b w : Nat} (size : 4 ≤ a+1) (sparse : b ≤ 3*(a+1))
    (width : wordSize 4 (a+1) ≤ w) : a+1+2*b+100 < 2^w := by
  have base := (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (a+1)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) width)
  have high : 216 ≤ (a+1+2)^3 :=
    (show 216 ≤ 6^3 by decide).trans (Nat.pow_le_pow_left (show 6 ≤ a+1+2 by omega) _)
  have low := Nat.mul_le_mul_right (a+1+2) high
  rw [show (a+1+2)^4 = (a+1+2)^3*(a+1+2) by rw [Nat.pow_succ]] at base
  omega

noncomputable def context (length : Nat) (S : Rotation (t.remaining F q-1) pe pf)
    (simple : S.Simple) (sparse : pe ≤ 3*(t.remaining F q-1+1))
    (w : Nat) (width : wordSize 4 (t.remaining F q-1+1) ≤ w)
    (fit : t.remaining F q-1+1+2*pe+100 < 2^w) : Context :=
  ⟨_,pe,pf,S,fun x => decide (x ≠ t.project F q apart (F.pole j)),
    fun i => t.read F q apart (localRim t j length i),w,simple,sparse,width,fit⟩

theorem context_graph (faces : CellFaces D cell cuts r) (star : hub (t.board.kind j) = true)
    (length : Nat) (S : Rotation (t.remaining F q-1) pe pf)
    (simple : S.Simple) (sparse : pe ≤ 3*(t.remaining F q-1+1))
    (w : Nat) (width : wordSize 4 (t.remaining F q-1+1) ≤ w)
    (fit : t.remaining F q-1+1+2*pe+100 < 2^w)
    (exact : ∀ a b, S.H a b ↔ imageGraph F.result.H (t.project F q apart) a b) :
    (context t F q apart j length S simple sparse w width fit).graph = t.diskGraph F q apart j := by
  funext a b
  apply propext
  unfold Context.graph context Physical.KempeGraph.activeAdj
  simpa only [decide_eq_true_eq] using (t.exact_disk F q apart j faces star S.H exact a b).symm

theorem ring_transport (length : Nat) (r' : Five.Ring (Fin 5)) :
    ringMap ((t.read F q apart) ∘ (localRim t j length)) r' =
      CellModes.transport (t.read F q apart) (ringMap (localRim t j length) r') := rfl

theorem ring_base :
    ringMap (localRim t j 5) indices = t.indexRing j := rfl

theorem rotate_shift (name : Fin 5 → Fin (n+1)) (off : Fin 5) :
    Five.Shift (ringMap name indices) (ringMap name (rotateTo off)) := by
  fin_cases off
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr rfl)))

theorem five_geometry (faces : CellFaces D cell cuts r) (star : hub (t.board.kind j) = true)
    (rim : rim (t.board.kind j) = 5)
    (S : Rotation (t.remaining F q-1) pe pf) (simple : S.Simple)
    (sparse : pe ≤ 3*(t.remaining F q-1+1)) (w : Nat)
    (width : wordSize 4 (t.remaining F q-1+1) ≤ w) (fit : t.remaining F q-1+1+2*pe+100 < 2^w)
    (exact : ∀ a b, S.H a b ↔ imageGraph F.result.H (t.project F q apart) a b)
    (paint : Fin (t.remaining F q-1+1) → Color) (u : t.Solution F q (paint ∘ t.project F q apart)) :
    let ctx := context t F q apart j 5 S simple sparse w width fit
    (ringMap ctx.ring indices).Disk ctx.graph ∧ Coloring ctx.graph paint ∧
      Five.Three (paint ∘ (ringMap ctx.ring indices).atPos) := by
  let ctx := context t F q apart j 5 S simple sparse w width fit
  have g : ctx.graph = t.diskGraph F q apart j :=
    context_graph t F q apart j faces star 5 S simple sparse w width fit exact
  have bd : ringMap ctx.ring indices = CellModes.transport (t.read F q apart) (t.indexRing j) := rfl
  change (ringMap ctx.ring indices).Disk ctx.graph ∧ Coloring ctx.graph paint ∧
    Five.Three (paint ∘ (ringMap ctx.ring indices).atPos)
  rw [bd,g]
  exact ⟨t.disk_five F q apart j faces star rim,t.initial F q apart j u,
    t.star_three F q apart j star rim u⟩

theorem four_geometry (faces : CellFaces D cell cuts r) (star : hub (t.board.kind j) = true)
    (rim : rim (t.board.kind j) = 4)
    (S : Rotation (t.remaining F q-1) pe pf) (simple : S.Simple)
    (sparse : pe ≤ 3*(t.remaining F q-1+1)) (w : Nat)
    (width : wordSize 4 (t.remaining F q-1+1) ≤ w) (fit : t.remaining F q-1+1+2*pe+100 < 2^w)
    (exact : ∀ a b, S.H a b ↔ imageGraph F.result.H (t.project F q apart) a b)
    (paint : Fin (t.remaining F q-1+1) → Color) (u : t.Solution F q (paint ∘ t.project F q apart)) :
    let ctx := context t F q apart j 4 S simple sparse w width fit
    Edges ctx.graph (squareArcs ctx) ∧ DiskOrder ctx.graph (squareArcs ctx) ∧ Coloring ctx.graph paint := by
  let ctx := context t F q apart j 4 S simple sparse w width fit
  have g : ctx.graph = t.diskGraph F q apart j :=
    context_graph t F q apart j faces star 4 S simple sparse w width fit exact
  change Edges ctx.graph (squareArcs ctx) ∧ DiskOrder ctx.graph (squareArcs ctx) ∧ Coloring ctx.graph paint
  rw [g]
  exact ⟨(t.disk_four F q apart j faces star rim).2,(t.disk_four F q apart j faces star rim).1,
    t.initial F q apart j u⟩

noncomputable def hostPalettes (bank : Nat → Fin (t.remaining F q-1+1) → Color) (count : Nat) :
    List (Palette n) := (List.range count).map fun i => bank i ∘ t.read F q apart

private theorem map_range_get {α : Type} (count : Nat) (f : Nat → α)
    (i : Fin ((List.range count).map f).length) :
    ((List.range count).map f).get i = f i.val := by
  change ((List.range count).map f)[i.val] = f i.val
  rw [List.getElem_map,List.getElem_range]

theorem gather_menu_at {s : State} {plan : RingRequest (Fin (n+1))}
    {bank : Nat → Fin (t.remaining F q-1+1) → Color}
    (data : Gathered s (compactKey t F q apart) bank)
    (base : s.regs 697 = plan.start.val) (kind : s.regs 696 = plan.kind.val)
    (drop : s.regs 698 = plan.drop.elim 0 (fun x => x.val+1)) :
    MenuAt s v plan (hostPalettes t F q apart bank (s.regs 695)) := by
  have len : (hostPalettes t F q apart bank (s.regs 695)).length = s.regs 695 := by
    simp [hostPalettes]
  refine ⟨len.symm,kind,base,drop,?_⟩
  intro slot x
  have h := data.cells (Fin.cast len slot) x
  change (s.arrs 695)[slot.val*(m+1)+x.val]? = _ at h
  have atSlot : (hostPalettes t F q apart bank (s.regs 695)).get slot =
      bank slot.val ∘ t.read F q apart :=
    map_range_get (s.regs 695) (fun i => bank i ∘ t.read F q apart) slot
  rw [atSlot,Function.comp_apply,read_local t F q apart]
  exact h

theorem pentagon_gather_cert {s : State} {i : Label L}
    (d : Decomposition G L root D cs) (hc : cell ∈ cs)
    (faces : CellFaces D cell cuts r)
    (on : BoundaryFace r i.val (pieceSide cell (cuts i)) j)
    (key : cell.key = some i) (star : hub (t.board.kind j) = true) (rimSize : rim (t.board.kind j) = 5)
    (image : ∀ x, x ∈ piece D cell ↔ ∃ j, v j = x)
    (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ cell.kids, ofRequests q i = plans i)
    (bank : Nat → Fin (t.remaining F q-1+1) → Color)
    (data : Gathered s (compactKey t F q apart) bank)
    (legal : ∀ u ∈ (List.range (s.regs 695)).reverse.map bank, Coloring (t.diskGraph F q apart j) u)
    (off : Fin 5) (mode : Five.Mode)
    (cover : Five.Covers (ringMap (t.read F q apart ∘ localRim t j 5) (rotateTo off))
      ((List.range (s.regs 695)).reverse.map bank) mode)
    (kind : s.regs 696 = requestKind mode)
    (base : s.regs 697 = (localRim t j 5 (rotateTo off).a).val)
    (drop : s.regs 698 = (requestDrop off mode).elim 0 (fun x => (localRim t j 5 x).val+1)) :
    let plan := pentagon (ringMap (localRim t j 5) (rotateTo off)) mode
    let xs := hostPalettes t F q apart bank (s.regs 695)
    MenuAt s v plan xs ∧ Reply G D cell plans plan xs := by
  let shifted := ringMap (localRim t j 5) (rotateTo off)
  let plan := pentagon shifted mode
  have shape : s.regs 696 = plan.kind.val ∧ s.regs 697 = plan.start.val ∧
      s.regs 698 = plan.drop.elim 0 (fun x => x.val+1) := by
    cases mode <;> exact ⟨kind,base,drop⟩
  have short : ((List.range (s.regs 695)).reverse.map bank).length ≤ 7 := by
    simpa only [List.length_map,List.length_reverse,List.length_range] using data.size
  have shift : Five.Shift (t.indexRing j) shifted :=
    (ring_base t j) ▸ rotate_shift (localRim t j 5) off
  have cert := t.pentagon_reply_cert F q apart j d hc faces on key star rimSize image adj installed
    short legal shift mode cover
  unfold Reply at cert ⊢
  rw [key] at cert ⊢
  have order : (((List.range (s.regs 695)).reverse.map bank).map (· ∘ t.read F q apart)).Perm
      (hostPalettes t F q apart bank (s.regs 695)) := by
    rw [List.map_map,hostPalettes]
    exact ((List.range (s.regs 695)).reverse_perm).map _
  exact ⟨gather_menu_at t F q apart data shape.2.1 shape.1 shape.2.2,cert.permute order⟩

theorem square_gather_cert {s : State} {i : Label L}
    (d : Decomposition G L root D cs) (hc : cell ∈ cs)
    (faces : CellFaces D cell cuts r)
    (on : BoundaryFace r i.val (pieceSide cell (cuts i)) j)
    (key : cell.key = some i) (star : hub (t.board.kind j) = true) (rimSize : rim (t.board.kind j) = 4)
    (image : ∀ x, x ∈ piece D cell ↔ ∃ j, v j = x)
    (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ cell.kids, ofRequests q i = plans i)
    (bank : Nat → Fin (t.remaining F q-1+1) → Color)
    (data : Gathered s (compactKey t F q apart) bank) (count : s.regs 695 = 2)
    (baseProper : Coloring (t.diskGraph F q apart j) (bank 0))
    (altProper : Coloring (t.diskGraph F q apart j) (bank 1))
    (diag : Four.Diagonal) (mode : Four.Mode)
    (cover : let z := t.read F q apart ∘ localRim t j 4
      Four.covers (z 0) (z 1) (z 2) (z 3) (bank 0) (bank 1) diag mode)
    (kind : s.regs 696 = 1)
    (base : s.regs 697 = (localRim t j 4 (squareStart diag)).val)
    (drop : s.regs 698 = (squareDrop diag mode).elim 0 (fun x => (localRim t j 4 x).val+1)) :
    let plan := square (t.original j 0) (t.original j 1) (t.original j 2) (t.original j 3) diag mode
    let xs := hostPalettes t F q apart bank (s.regs 695)
    MenuAt s v plan xs ∧ Reply G D cell plans plan xs := by
  let plan := square (t.original j 0) (t.original j 1) (t.original j 2) (t.original j 3) diag mode
  have shape : s.regs 696 = plan.kind.val ∧ s.regs 697 = plan.start.val ∧
      s.regs 698 = plan.drop.elim 0 (fun x => x.val+1) := by
    cases diag <;> cases mode <;> exact ⟨kind,base,drop⟩
  refine ⟨gather_menu_at t F q apart data shape.2.1 shape.1 shape.2.2,?_⟩
  rw [hostPalettes,count]
  exact t.square_reply_cert F q apart j d hc faces on key star rimSize image adj installed
    baseProper altProper diag mode cover

theorem trivial_menu_at {s : State} {plan : RingRequest (Fin (n+1))}
    (u : Fin (t.remaining F q-1+1) → Color)
    (count : s.regs 695 = 1)
    (kind : s.regs 696 = plan.kind.val) (base : s.regs 697 = plan.start.val)
    (drop : s.regs 698 = plan.drop.elim 0 (fun x => x.val+1))
    (data : ∀ x : Fin (m+1), (s.arrs 695)[x.val]? = some (u (compactKey t F q apart x)).val) :
    MenuAt s v plan [u ∘ t.read F q apart] := by
  refine ⟨count,kind,base,drop,?_⟩
  intro i x
  have zero : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  subst i
  simp only [show (0 : Fin [u ∘ t.read F q apart].length).val = 0 from rfl,Nat.zero_mul,
    Nat.zero_add,List.get_cons_zero,Function.comp_apply]
  rw [read_local t F q apart]
  exact data x

theorem root_gather_cert {s : State}
    (faces : CellFaces D cell cuts r) (key : cell.key = none)
    (image : ∀ x, x ∈ piece D cell ↔ ∃ j, v j = x)
    (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ cell.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color) (proper : t.Solution F q (u ∘ t.project F q apart))
    (count : s.regs 695 = 1) (kind : s.regs 696 = 0) (base : s.regs 697 = 0) (drop : s.regs 698 = 0)
    (data : ∀ x : Fin (m+1), (s.arrs 695)[x.val]? = some (u (compactKey t F q apart x)).val) :
    let plan : RingRequest (Fin (n+1)) := ⟨0,0,none⟩
    let xs := [u ∘ t.read F q apart]
    MenuAt s v plan xs ∧ Reply G D cell plans plan xs := by
  exact ⟨trivial_menu_at t F q apart u count kind base drop data,
    t.root_reply_cert F q apart faces key image adj installed u proper⟩

theorem triangle_gather_cert {s : State} {i : Label L}
    (d : Decomposition G L root D cs) (faces : CellFaces D cell cuts r) (key : cell.key = some i)
    (size : i.val.length = 3) {start : Fin (n+1)} (boundary : start ∈ i.val.map G.tail)
    (image : ∀ x, x ∈ piece D cell ↔ ∃ j, v j = x)
    (adj : ∀ a b, H.H a b ↔ G.H (v a) (v b))
    {plans : Plans n L} (installed : ∀ i ∈ cell.kids, ofRequests q i = plans i)
    (u : Fin (t.remaining F q-1+1) → Color) (proper : t.Solution F q (u ∘ t.project F q apart))
    (count : s.regs 695 = 1) (kind : s.regs 696 = 0) (base : s.regs 697 = start.val) (drop : s.regs 698 = 0)
    (data : ∀ x : Fin (m+1), (s.arrs 695)[x.val]? = some (u (compactKey t F q apart x)).val) :
    let plan : RingRequest (Fin (n+1)) := ⟨0,start,none⟩
    let xs := [u ∘ t.read F q apart]
    MenuAt s v plan xs ∧ Reply G D cell plans plan xs := by
  exact ⟨trivial_menu_at t F q apart u count kind base drop data,
    t.triangle_reply_cert F q apart d faces key size boundary image adj installed u proper⟩

end DFlat.Ram.Disk
