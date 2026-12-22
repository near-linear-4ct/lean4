import RamReverseSweep
import RamCellCursor
import RamCellBank

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical

def selectReverseCell : Cmd :=
  .seq (.assign 793 (.op .sub (.reg 692) (.reg 792))) selectCell

def reverseCell (out : Arr) (choose : Cmd) : Cmd :=
  .seq selectReverseCell
    (.ite (.op .lt (.reg 689) (.reg 692)) (finishNonrootCell out choose) (finishRootCell out))

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State} {o : Ordered G ds s}

theorem ram_select_reverse_cell (o : Ordered G ds s) (j : Fin o.cellPostorder.reverse.length)
    (fit : n+1+ds.length+20 < 2^w) (cursor : u.regs 792 = j.val)
    (parent : PieceReadFrame s u) (count : u.regs 600 = ds.length)
    (limit : u.regs 692 = ds.length) (root : u.regs 610 = o.tree.root.val) :
    ∃ t time, Exec w selectReverseCell u t time ∧ time ≤ 14 ∧
      t.regs 689 = o.cellSlot (ds.length-j.val) ∧ t.regs 640 = (o.cellLabel (ds.length-j.val)).val ∧
      t.arrs = u.arrs ∧ ∀ k : ℕ, k ≠ 689 → k ≠ 640 → k ≠ 793 → t.regs k = u.regs k := by
  let a := u.setReg 793 (ds.length-j.val)
  have word : j.val < ds.length+1 := by
    exact (Fin.cast (show o.cellPostorder.reverse.length = ds.length+1 by simp [o.cell_postorder_length]) j).isLt
  have start : Exec w (.assign 793 (.op .sub (.reg 692) (.reg 792))) u a 4 :=
    .assign (LookupEval.sub (LookupEval.reg limit (by omega)) (LookupEval.reg cursor (by omega)))
  obtain ⟨t,k,run,tm,atSlot,atLabel,arrs,regs⟩ := ram_select_cell (w:=w) o fit
    (show a.regs 793 = ds.length-j.val by simp [a]) (Nat.sub_le _ _)
    ⟨parent.1 613 (by decide),parent.1 614 (by decide)⟩ count root
  exact ⟨t,4+k,start.seq run,by omega,atSlot,atLabel,arrs,fun r n₁ n₂ n₃ => by simpa [a,n₃] using regs r n₁ n₂⟩

def reverseIndexOf (o : Ordered G ds s) (j : Fin o.cellPostorder.reverse.length) : Fin o.cellPostorder.length :=
  ⟨ds.length-j.val, (Nat.sub_le _ _).trans_lt (o.cell_postorder_length.symm ▸ Nat.lt_succ_self _)⟩

theorem reverse_index_cell (o : Ordered G ds s) (j : Fin o.cellPostorder.reverse.length) :
    o.cellPostorder.get (reverseIndexOf o j) = o.cellPostorder.reverse.get j := by
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_reverse]
  have len := o.cell_postorder_length
  congr 1
  change ds.length-j.val = o.cellPostorder.length-1-j.val
  rw [len,Nat.add_sub_cancel]

structure StoredCell (o : Ordered G ds s) (w : ℕ) (bank : Bank n ds)
    (j : Fin o.cellPostorder.length) (t : State) where
  lookup : PieceLookup o w
  cell : lookup.cell = o.cellPostorder.get j
  component : lookup.component = o.cellLabel j.val
  owned : OwnedColors t lookup (bank lookup.cell.key).saved
  request : RequestWords t (o.cellSlot j.val) (bank lookup.cell.key).plan (bank lookup.cell.key).saved.length
  boundary : ∀ h : o.cellSlot j.val < ds.length, IncomingColors (G:=G) t ⟨o.cellSlot j.val,h⟩ (bank lookup.cell.key).saved
  record : record G o.domains lookup.cell bank (bank lookup.cell.key)

def replyStorage : List Arr := [685,686,687,688,690]

def StoredCell.transport {bank : Bank n ds} {j : Fin o.cellPostorder.length} {t : State}
    (b : StoredCell o w bank j u) (keep : ∀ a ∈ replyStorage, t.arrs a = u.arrs a) :
    StoredCell o w bank j t := by
  refine ⟨b.lookup,b.cell,b.component,⟨?_⟩,⟨?_,?_,?_,?_⟩,?_,b.record⟩
  · intro i j; rw [keep 690 (by decide)]; exact b.owned.exactRead i j
  · rw [keep 685 (by decide)]; exact b.request.kind
  · rw [keep 686 (by decide)]; exact b.request.start
  · rw [keep 687 (by decide)]; exact b.request.drop
  · rw [keep 688 (by decide)]; exact b.request.menu
  · intro h
    exact ⟨fun i j => by rw [keep 690 (by decide)]; exact (b.boundary h).exactRead i j⟩

def ReturnFrame (base : State) (out : Arr) (u : State) : Prop :=
  (∀ a : Arr, a ≠ out → a ≠ 693 → a ≠ 694 → u.arrs a = base.arrs a) ∧
    ∀ j : ℕ, j = 37 ∨ j = 600 ∨ j = 610 ∨ (690 ≤ j ∧ j ≤ 692) → u.regs j = base.regs j

structure ReturnContext (o : Ordered G ds s) (w : ℕ) (bank : Bank n ds) (base : State) where
  parent : PieceReadFrame s base
  rings : base.regs 600 = ds.length
  root : base.regs 610 = o.tree.root.val
  capacity : CellBankCapacity base (n+1) ds.length
  stored : ∀ j : Fin o.cellPostorder.length, StoredCell o w bank j base

private theorem ReturnFrame.parent {base : State} {out : Arr} (h : ReturnFrame base out u)
    (source : PieceReadFrame s base) (large : 700 < out) : PieceReadFrame s u :=
  ⟨fun a ha => by
    have below := read_frame_bound a ha
    exact (h.1 a ((below.trans (by decide : 636 < 700)).trans large).ne
      (below.trans (by decide : 636 < 693)).ne (below.trans (by decide : 636 < 694)).ne).trans (source.1 a ha),
    (h.2 37 (by decide)).trans source.2⟩

private theorem ReturnFrame.capacity {base : State} {out : Arr} (h : ReturnFrame base out u)
    (cap : CellBankCapacity base (n+1) ds.length) (large : 700 < out) :
    CellBankCapacity u (n+1) ds.length := by
  refine ⟨(h.2 691 (by decide)).trans cap.order,(h.2 692 (by decide)).trans cap.ringCount,
    (h.2 690 (by decide)).trans cap.width,?_,?_⟩
  · intro j hj
    have frame : u.arrs j = base.arrs j := by
      simp only [requestSlots,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact h.1 685 (((by decide : (685 : Arr) < 700).trans large).ne) (by decide) (by decide)
      · exact h.1 686 (((by decide : (686 : Arr) < 700).trans large).ne) (by decide) (by decide)
      · exact h.1 687 (((by decide : (687 : Arr) < 700).trans large).ne) (by decide) (by decide)
      · exact h.1 688 (((by decide : (688 : Arr) < 700).trans large).ne) (by decide) (by decide)
    rw [frame]
    exact cap.rows j hj
  · rw [h.1 690 (((by decide : (690 : Arr) < 700).trans large).ne) (by decide) (by decide)]
    exact cap.bank

private theorem ReturnFrame.change {base : State} {out : Arr} {t : State}
    (h : ReturnFrame base out u)
    (arrs : ∀ a : Arr, a ≠ out → a ≠ 693 → a ≠ 694 → t.arrs a = u.arrs a)
    (regs : ∀ j : ℕ, j = 37 ∨ j = 600 ∨ j = 610 ∨ (690 ≤ j ∧ j ≤ 692) → t.regs j = u.regs j) :
    ReturnFrame base out t :=
  ⟨fun a h₁ h₂ h₃ => (arrs a h₁ h₂ h₃).trans (h.1 a h₁ h₂ h₃),
    fun j key => (regs j key).trans (h.2 j key)⟩

private theorem ReturnFrame.setCursor {base : State} {out : Arr} (h : ReturnFrame base out u) (j : ℕ) :
    ReturnFrame base out (u.setReg 792 j) :=
  ⟨h.1,fun k key => (State.setReg_regs_ne _ _ (show k ≠ 792 by omega)).trans (h.2 k key)⟩

private theorem parent_bucket_iff (p : PieceLookup o w) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (x : Fin (n+1)) :
    x ∈ parentVertexBucket p ↔ x ∈ p.cell.own := by
  have ring := ringTable_spec o
  rw [parentVertexBucket,Buckets.bucket,List.mem_filter]
  simp only [List.mem_finRange,true_and,beq_iff_eq]
  exact owner_cell o tri p.obstructing free apart (ringTable o) ring p.cell p.cellMem p.representative
    p.owns p.off x

noncomputable def reverseCost (o : Ordered G ds s) (C cursor : ℕ) : ℕ :=
  C+220+50*((o.cellPostorder.reverse[cursor]?.map fun c => c.own.length).getD 0+1)

theorem reverse_cell_step {bank : Bank n ds} {base : State} (ctx : ReturnContext o w bank base) (tri : G.Triangulated)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (cuts : ∀ i : Label ds, Cut G o.root i.val)
    (out : Arr) (large : 700 < out) (choose : Cmd) {C : ℕ} (chooser : ChoosesPalettes choose C)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ColorStep o w (planOf bank) out (reverseCell out choose) (reverseCost o C) (ReturnFrame base out) := by
  intro j u colors c inv cursor cap parentReady
  let index := reverseIndexOf o j
  let stored := ctx.stored index
  let p := stored.lookup
  have hcell : p.cell = c := stored.cell.trans (reverse_index_cell o j)
  have source := inv.parent ctx.parent large
  have capU := inv.capacity ctx.capacity large
  have width : n+1+ds.length+20 < 2^w := by
    unfold paletteStride at fit
    omega
  obtain ⟨a,time,select,tm,slot,atLabel,arrs,regs⟩ := ram_select_reverse_cell o j width cursor source
    ((inv.2 600 (by decide)).trans ctx.rings) capU.ringCount ((inv.2 610 (by decide)).trans ctx.root)
  have savedArr (k : Arr) (hi : k ≤ 690) : a.arrs k = base.arrs k :=
    (congrFun arrs k).trans (inv.1 k ((hi.trans_lt (by decide : 690 < 700)).trans large).ne
      (hi.trans_lt (by decide : 690 < 693)).ne (hi.trans_lt (by decide : 690 < 694)).ne)
  have sourceA : PieceReadFrame s a := ⟨fun k h => (congrFun arrs k).trans (source.1 k h),
    (regs 37 (by decide) (by decide) (by decide)).trans source.2⟩
  have capA : CellBankCapacity a (n+1) ds.length :=
    ⟨(regs 691 (by decide) (by decide) (by decide)).trans capU.order,
      (regs 692 (by decide) (by decide) (by decide)).trans capU.ringCount,
      (regs 690 (by decide) (by decide) (by decide)).trans capU.width,
      fun k h => (congrArg List.length (congrFun arrs k)).trans (capU.rows k h),
      (congrArg List.length (congrFun arrs 690)).trans capU.bank⟩
  have component : a.regs 640 = p.component.val := atLabel.trans (congrArg Fin.val stored.component.symm)
  have reply : Reply G o.domains p.cell (planOf bank) (bank p.cell.key).plan (bank p.cell.key).saved :=
    stored.record
  have ownedA : OwnedColors a p (bank p.cell.key).saved :=
    ⟨fun j i => by rw [savedArr 690 (by decide)]; exact stored.owned.exactRead j i⟩
  have slotA : a.regs 689 = o.cellSlot index.val := slot
  have countAt : (Expr.reg 692).eval w a = some ds.length := LookupEval.reg capA.ringCount (by omega)
  have branch := (eval_op (bop:=.lt) (LookupEval.reg (w:=w) slotA
    ((o.cell_slot_bound index.val).trans_lt (by omega))) countAt).trans (binop_lt (show 1 < 2^w by omega))
  have bucket : ∀ x, x ∈ parentVertexBucket p ↔ x ∈ c.own := fun x => by
    rw [← hcell]
    exact parent_bucket_iff p tri free apart x
  have ownLen : (parentVertexBucket p).length = c.own.length := by
    have perm := piece_vertices_perm o tri p.obstructing free apart p.cell p.cellMem p.representative p.owns p.off
    have length := perm.length_eq
    rw [pieceVertices,piece,List.length_append,List.length_append] at length
    change (parentVertexBucket p).length+(parentRing o.domains p.cell).length =
      p.cell.own.length+(parentRing o.domains p.cell).length at length
    rw [← hcell]
    omega
  have fee : reverseCost o C j.val = C+220+50*((parentVertexBucket p).length+1) := by
    have here := List.getElem?_eq_getElem j.isLt
    rw [reverseCost,here]
    change C+220+50*(c.own.length+1) = _
    rw [ownLen]
  have outFresh (x : Arr) (lx : x ≤ 700) : out ≠ x := (lx.trans_lt large).ne.symm
  have startMem : (a.arrs out).length = n+1 := (congrArg List.length (congrFun arrs out)).trans cap
  have rest : ∃ t time paint, Exec w (.ite (.op .lt (.reg 689) (.reg 692))
      (finishNonrootCell out choose) (finishRootCell out)) a t time ∧
      time ≤ C+200+50*((parentVertexBucket p).length+1) ∧ (t.arrs out).length = n+1 ∧
      LocalPaint G o.domains c (planOf bank) paint ∧ agreesWithParents o c paint colors ∧
      (∀ j : Fin (parentVertexBucket p).length, (t.arrs out)[((parentVertexBucket p).get j).val]? =
        some (paint ((parentVertexBucket p).get j)).val) ∧
      (∀ x : Fin (n+1), x ∉ parentVertexBucket p → (t.arrs out)[x.val]? = (a.arrs out)[x.val]?) ∧
      (∀ j : Arr, j ≠ out → j ≠ 693 → j ≠ 694 → t.arrs j = a.arrs j) ∧
      ∀ j : ℕ, j < 640 ∨ 700 < j ∨ (690 ≤ j ∧ j ≤ 692) → j ≠ 94 → t.regs j = a.regs j := by
    by_cases early : o.cellSlot index.val < ds.length
    · rw [ite_eq_left early] at branch
      let i : Fin ds.length := ⟨o.cellSlot index.val,early⟩
      let label := ringAt ds i
      have key : p.cell.key = some label := by
        change stored.lookup.cell.key = some label
        rw [stored.cell]
        exact (o.cell_slot_key index).1 early
      obtain ⟨d,hd⟩ := (cuts label).cycle.nonempty
      obtain ⟨inc⟩ := o.decomposition.ring_incidence cuts apart label hd
      have ready := parentReady inc.parent inc.parent_mem label inc.parent_kid (hcell ▸ key)
      have owned (x : Fin (n+1)) (h : x ∈ (ds.get i).map G.tail) : x ∈ inc.parent.own :=
        o.decomposition.parent_owns_ring inc.parent_mem inc.parent_kid (by rw [o.decomposition.boundary]; exact h)
      have proper : ProperOn G ((ds.get i).map G.tail) (colors inc.parent) :=
        fun x hx y hy => ready.1.1 x (own_subset_piece (owned x hx)) y (own_subset_piece (owned y hy))
      have allowed : ((bank p.cell.key).plan.rule ((ds.get i).map G.tail)).allows (colors inc.parent) := by
        rw [key]
        exact ready.1.2 label inc.parent_kid
      have lab (j : Fin (ds.get i).length) :=
        ready.2 (G.tail ((ds.get i).get j)) (owned _ (List.mem_map_of_mem (List.get_mem _ j)))
      have countMenu : (a.arrs 688)[i.val]? = some (bank p.cell.key).saved.length := by
        rw [savedArr 688 (by decide)]
        exact stored.request.menu
      have incomingA : IncomingColors (G:=G) a i (bank p.cell.key).saved :=
        ⟨fun j k => by rw [savedArr 690 (by decide)]; exact (stored.boundary early).exactRead j k⟩
      obtain ⟨t,k,v,run,tm,len,good,agree,words,other,mem,reg⟩ :=
        ram_finish_nonroot_cell p choose chooser i key reply (colors inc.parent) proper allowed
          capA sourceA component slotA countMenu incomingA ownedA
          (fun j => by rw [arrs]; exact lab j)
          ⟨outFresh 622 (by decide),outFresh 690 (by decide),outFresh 694 (by decide),outFresh 693 (by decide)⟩
          startMem fit
      refine ⟨t,3+k,v,.ite_true branch (by decide) run,by omega,len,hcell ▸ good,?_,words,other,mem,reg⟩
      intro a ha j kid eq x hx
      have eqRing : label = j := Option.some.inj ((hcell ▸ key).symm.trans eq)
      subst j
      rw [inc.unique_parent a ha kid]
      exact agree x hx
    · rw [ite_eq_right early] at branch
      have key : p.cell.key = none := by
        change stored.lookup.cell.key = none
        rw [stored.cell]
        exact (o.cell_slot_key index).2 (Nat.le_of_not_gt early)
      obtain ⟨t,k,v,run,tm,len,good,words,other,mem,reg⟩ :=
        ram_finish_root_cell p reply key capA sourceA component ownedA
          ⟨outFresh 622 (by decide),outFresh 690 (by decide),outFresh 694 (by decide)⟩ startMem (by omega)
      refine ⟨t,3+k,v,.ite_false branch run,by omega,len,hcell ▸ good,?_,words,other,
        fun k no _ safe => mem k no safe,reg⟩
      intro _ _ i _ eq
      have impossible : c.key = none := hcell ▸ key
      rw [impossible] at eq
      contradiction
  obtain ⟨t,k,paint,run,tk,len,good,agree,values,other,mem,reg⟩ := rest
  have after : ReturnFrame base out t := inv.change
    (fun a h₁ h₂ h₃ => (mem a h₁ h₂ h₃).trans (congrFun arrs a))
    (fun j h => (reg j (by omega) (by omega)).trans (regs j (by omega) (by omega) (by omega)))
  refine ⟨t,time+k,paint,select.seq run,?_,after.setCursor _,?_,len,good,agree,?_,?_⟩
  · rw [fee]; omega
  · exact (reg 792 (by decide) (by decide)).trans ((regs 792 (by decide) (by decide) (by decide)).trans cursor)
  · intro x hx
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp ((bucket x).mpr hx)
    simpa only [List.get_eq_getElem,eq] using values ⟨j,hj⟩
  · intro x h
    exact (other x (fun m => h ((bucket x).mp m))).trans (by rw [arrs])

end DFlat.Ram.Peel
