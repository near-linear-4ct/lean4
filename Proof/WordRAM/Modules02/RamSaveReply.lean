import RamCellPrepare
import RamCellBank

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar
  Plane.Rotation.Laminar.CellModes Physical

private def originalBucketCount : Expr := .read 620 (.reg 640)
private def bankRingStart : Expr :=
  .op .add (.reg 691) (.op .mul (.const 5) (.op .sub (.read 628 (.reg 640)) (.const 1)))

def seedSaveReply : Cmd :=
  .seq (.assign 680 (.const 0)) (.seq (.assign 681 (.read 621 (.reg 640)))
    (.seq (.assign 682 originalBucketCount) (.seq (.assign 683 bankRingStart)
      (.assign 684 (.op .sub (.reg 650) (.reg 682))))))

def saveReply : Cmd := .seq seedSaveReply (.seq saveCellPalettes saveCellRequest)

variable {n e f m k l w : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {p : PieceLookup o w} {vertex : Fin (m+1) → Fin (n+1)}
    {r : G.Restriction H vertex (G.inducedEdges vertex)}

noncomputable def paletteRingBase (p : PieceLookup o w) : ℕ :=
  n+1+5*((p.view .vertex).parentCode-1)

def ReplyTableFrame (s t : State) : Prop :=
  t.arrs 620 = s.arrs 620 ∧ t.arrs 621 = s.arrs 621 ∧ t.arrs 628 = s.arrs 628

theorem PieceParentFrame.replyTables {s t : State} (h : PieceParentFrame s t) : ReplyTableFrame s t :=
  ⟨h.1 620 (by decide),h.1 621 (by decide),h.1 628 (by decide)⟩

theorem palette_ring_room : paletteRingBase p+(p.view .vertex).boundary.length ≤ paletteStride (n+1) ds.length := by
  have short := (p.view .vertex).short
  unfold paletteRingBase paletteStride
  rw [p.incoming_code]
  cases key : p.incomingRing with
  | none =>
    have empty : (p.view .vertex).boundary.length = 0 := Nat.eq_zero_of_not_pos fun h =>
      (p.view .vertex).boundaryLive h (by rw [p.incoming_code,key]; rfl)
    simp [empty]
  | some i =>
    simp only [Option.elim_some,Nat.add_sub_cancel]
    have := i.isLt
    omega

theorem ram_seed_save_reply (names : PieceNames p r) (parent : ReplyTableFrame s u)
    (component : u.regs 640 = p.component.val) (order : u.regs 650 = m+1) (owner : u.regs 691 = n+1) :
    let v := p.view .vertex
    ∃ t time, Exec w seedSaveReply u t time ∧ time ≤ 25 ∧
      t.regs 680 = 0 ∧ t.regs 681 = v.start ∧ t.regs 682 = v.bucket.length ∧
      t.regs 683 = paletteRingBase p ∧ t.regs 684 = v.boundary.length ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j < 680 ∨ 684 < j → t.regs j = u.regs j := by
  let v := p.view .vertex
  let a := u.setReg 680 0
  let b := a.setReg 681 v.start
  let c := b.setReg 682 v.bucket.length
  let d := c.setReg 683 (paletteRingBase p)
  let t := d.setReg 684 v.boundary.length
  have width := p.fit
  have ext := v.fit
  change n+1+2*e+5*v.parentCode+v.start+v.bucket.length+100 < 2^w at ext
  have small := (piece_sizes r).1
  have itemLen : v.bucket.length+v.boundary.length = m+1 := by
    have len : (p.view .vertex).items.length = m+1 := by rw [p.vertex_items,List.length_map,names.vertices]
    change (p.view .vertex).bucket.length+(p.view .vertex).boundary.length = m+1
    simpa only [LookupView.items,List.length_append,List.length_map] using len
  have init : Exec w (.assign 680 (.const 0)) u a 2 := exec_setc (by omega)
  have atComponent := LookupEval.reg (w:=w) component (p.component.isLt.trans (by omega))
  have start : Exec w (.assign 681 (.read 621 (.reg 640))) a b 3 :=
    .assign (eval_read atComponent (by rw [show a.arrs = u.arrs from rfl,parent.2.1]; exact v.beginAt) (by omega))
  have count : Exec w (.assign 682 originalBucketCount) b c 3 :=
    .assign (eval_read atComponent (by rw [show b.arrs = u.arrs from rfl,parent.1]; exact v.count) (by omega))
  have word : (Expr.read 628 (.reg 640)).eval w c = some v.parentCode :=
    eval_read atComponent (by rw [show c.arrs = u.arrs from rfl,parent.2.2]; exact v.incoming) (by omega)
  have offset : bankRingStart.eval w c = some (paletteRingBase p) := by
    change bankRingStart.eval w c = some (n+1+5*(v.parentCode-1))
    exact LookupEval.add (LookupEval.reg (show c.regs 691 = n+1 from owner) (by omega))
      (LookupEval.mul (eval_const (by omega)) (LookupEval.sub word (eval_const (show 1 < 2^w by omega)))
        (show 5*(v.parentCode-1) < 2^w by have := Nat.sub_le v.parentCode 1; omega))
      (show n+1+5*(v.parentCode-1) < 2^w by have := Nat.sub_le v.parentCode 1; omega)
  have base : Exec w (.assign 683 bankRingStart) c d 9 := .assign offset
  have suffix : Exec w (.assign 684 (.op .sub (.reg 650) (.reg 682))) d t 4 := by
    have result := LookupEval.sub (LookupEval.reg (w:=w) (show d.regs 650 = m+1 from order)
      (by omega)) (LookupEval.reg (show d.regs 682 = v.bucket.length by simp [d,c]) (by omega))
    have eq : m+1-v.bucket.length = v.boundary.length := by omega
    exact .assign (eq ▸ result)
  refine ⟨t,21,init.seq (start.seq (count.seq (base.seq suffix))),by decide,
    by simp [t,d,c,b,a],by simp [t,d,c,b,v],by simp [t,d,c,v],
    by simp [t,d],by simp [t,v],rfl,?_⟩
  intro j h
  have ne (x : ℕ) (lo : 680 ≤ x) (hi : x ≤ 684) : j ≠ x := by omega
  simp [t,d,c,b,a,ne 680 (by decide) (by decide),ne 681 (by decide) (by decide),
    ne 682 (by decide) (by decide),ne 683 (by decide) (by decide),ne 684 (by decide) (by decide)]

theorem ram_save_reply (names : PieceNames p r) (parent : ReplyTableFrame s u)
    (component : u.regs 640 = p.component.val) (order : u.regs 650 = m+1)
    (cap : CellBankCapacity u (n+1) ds.length)
    (request : RingRequest (Fin (n+1))) {slot count : ℕ} (slotBound : slot ≤ ds.length)
    (slotAt : u.regs 689 = slot) (countAt : u.regs 695 = count) (few : count ≤ 7)
    (kindAt : u.regs 696 = request.kind.val) (startAt : u.regs 697 = request.start.val)
    (dropAt : u.regs 698 = requestDrop request.drop)
    (color : Fin count → Fin (m+1) → Fin 4)
    (read : ∀ (j : Fin count) (i : Fin (m+1)), (u.arrs 695)[j.val*(m+1)+i.val]? = some (color j i).val)
    (wide : 10*(m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    let d := p.view .vertex
    let size : d.bucket.length+d.boundary.length = m+1 := by
      have len : d.items.length = m+1 := by rw [p.vertex_items,List.length_map,names.vertices]
      simpa [LookupView.items] using len
    let own (j : Fin count) (i : Fin d.bucket.length) :=
      (color j ⟨i.val,show i.val < m+1 from i.isLt.trans_le (by omega)⟩).val
    let ring (j : Fin count) (i : Fin d.boundary.length) :=
      (color j ⟨d.bucket.length+i.val,by have := i.isLt; omega⟩).val
    ∃ t time, Exec w saveReply u t time ∧ time ≤ 600*(m+1+1) ∧ RequestWords t slot request count ∧
      PaletteWindowAt t count (paletteStride (n+1) ds.length) d.start d.bucket.length own ∧
      PaletteWindowAt t count (paletteStride (n+1) ds.length) (paletteRingBase p) d.boundary.length ring ∧
      CellBankCapacity t (n+1) ds.length ∧ (∀ a : Arr, a < 685 ∨ 690 < a → t.arrs a = u.arrs a) ∧
      (∀ a j, a ≠ 690 → j ≠ slot → (t.arrs a)[j]? = (u.arrs a)[j]?) ∧
      ∀ x : ℕ, (∀ j : Fin count,
          (x < j.val*paletteStride (n+1) ds.length+d.start ∨
            j.val*paletteStride (n+1) ds.length+d.start+d.bucket.length ≤ x) ∧
          (x < j.val*paletteStride (n+1) ds.length+paletteRingBase p ∨
            j.val*paletteStride (n+1) ds.length+paletteRingBase p+d.boundary.length ≤ x)) →
        (t.arrs 690)[x]? = (u.arrs 690)[x]? := by
  dsimp only
  let d := p.view .vertex
  have size : d.bucket.length+d.boundary.length = m+1 := by
    have len : d.items.length = m+1 := by rw [p.vertex_items,List.length_map,names.vertices]
    simpa only [LookupView.items,List.length_append,List.length_map] using len
  let own (j : Fin count) (i : Fin d.bucket.length) :=
    (color j ⟨i.val,show i.val < m+1 from i.isLt.trans_le (by omega)⟩).val
  let ring (j : Fin count) (i : Fin d.boundary.length) :=
    (color j ⟨d.bucket.length+i.val,by have := i.isLt; omega⟩).val
  obtain ⟨a,boot,setup,tmBoot,zero,start,owned,tail,ringLen,arrs,regs⟩ :=
    ram_seed_save_reply names parent component order cap.order
  have reserved : d.start+d.bucket.length ≤ n+1 := by
    simpa [d,PieceLookup.view,PieceLookup.start,PieceLookup.bucket] using Buckets.bucket_room (ownerKey o) p.component
  have separate : d.start+d.bucket.length ≤ paletteRingBase p := reserved.trans (Nat.le_add_right _ _)
  have room : count*paletteStride (n+1) ds.length ≤ (a.arrs 690).length := by
    rw [arrs,cap.bank]
    exact Nat.mul_le_mul_right _ few
  have readOwn (j : Fin count) (i : Fin d.bucket.length) : (a.arrs 695)[j.val*(m+1)+i.val]? = some (own j i) := by
    rw [arrs]; exact read j ⟨i.val,i.isLt.trans_le (by omega)⟩
  have readRing (j : Fin count) (i : Fin d.boundary.length) :
      (a.arrs 695)[j.val*(m+1)+d.bucket.length+i.val]? = some (ring j i) := by
    rw [arrs,Nat.add_assoc]; exact read j ⟨d.bucket.length+i.val,by have := i.isLt; omega⟩
  obtain ⟨b,time,save,tm,ow,rwds,frame,other⟩ :=
    ram_save_cell_palettes zero start owned tail ringLen ((regs 650 (by decide)).trans order)
      ((regs 690 (by decide)).trans cap.width) ((regs 695 (by decide)).trans countAt) few size separate
      palette_ring_room room wide own ring readOwn readRing (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  have regB (j : ℕ) (lo : 688 < j) : b.regs j = u.regs j :=
    (frame.2.2 j (by omega) (by omega) (by omega) (by omega)).trans (regs j (by omega))
  have fit := p.fit
  obtain ⟨t,x,saveReq,tmReq,req,readRegs,sameArr,newCap,untouched⟩ := ram_save_cell_request (w:=w) request
    ((regB 689 (by decide)).trans slotAt)
    ((regB 696 (by decide)).trans kindAt)
    ((regB 697 (by decide)).trans startAt)
    ((regB 698 (by decide)).trans dropAt)
    ((regB 695 (by decide)).trans countAt) (by omega) (fun a h => by
      have ne : a ≠ 690 := by simp [requestSlots] at h; rcases h with rfl|rfl|rfl|rfl <;> decide
      rw [frame.2.1 a ne,arrs,cap.rows a h]
      exact Nat.lt_succ_of_le slotBound)
  refine ⟨t,boot+(time+x),setup.seq (save.seq saveReq),by omega,req,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro j i; rw [sameArr 690 (by decide)]; exact ow j i
  · intro j i; rw [sameArr 690 (by decide)]; exact rwds j i
  · exact (congrFun readRegs 691).trans ((regB 691 (by decide)).trans cap.order)
  · exact (congrFun readRegs 692).trans ((regB 692 (by decide)).trans cap.ringCount)
  · exact (congrFun readRegs 690).trans ((regB 690 (by decide)).trans cap.width)
  · intro a h
    have ne : a ≠ 690 := by simp [requestSlots] at h; rcases h with rfl|rfl|rfl|rfl <;> decide
    rw [newCap,frame.2.1 a ne,arrs,cap.rows a h]
  · rw [newCap,frame.1,arrs,cap.bank]
  · intro a h
    have no : a ≠ 690 := h.elim (fun k => (k.trans (by decide : 685 < 690)).ne) (fun k => k.ne.symm)
    exact (sameArr a (h.imp id (fun k => (by decide : 688 < 690).trans k))).trans
      ((frame.2.1 a no).trans (congrFun arrs a))
  · intro a j ne h
    exact (untouched a j h).trans (by rw [frame.2.1 a ne,arrs])
  · intro j h
    rw [sameArr 690 (by decide),other j h,arrs]

end DFlat.Ram.Peel
