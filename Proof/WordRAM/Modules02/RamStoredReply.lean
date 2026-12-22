import RamSaveReply
import RamReverseCell

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical

variable {n e f m k l w : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {p : PieceLookup o w} {vertex : Fin (m+1) → Fin (n+1)}
    {r : G.Restriction H vertex (G.inducedEdges vertex)}

theorem PieceLookup.bucket_len (p : PieceLookup o w) :
    (p.view .vertex).bucket.length = (parentVertexBucket p).length := by
  simp [PieceLookup.view,PieceLookup.bucket,parentVertexBucket]

private theorem names_owned (names : PieceNames p r) (j : Fin (parentVertexBucket p).length) :
    ∃ a : Fin (m+1), a.val = j.val ∧ vertex a = (parentVertexBucket p).get j := by
  have length : (parentVertexBucket p).length ≤ m+1 := by
    rw [← names.vertices,pieceVertices,List.length_append]
    exact Nat.le_add_right _ _
  let a : Fin (m+1) := ⟨j.val,j.isLt.trans_le length⟩
  refine ⟨a,rfl,?_⟩
  rw [← names.vertexAt a]
  change (parentVertexBucket p ++ parentRing o.domains p.cell)[j.val] = _
  rw [List.getElem_append_left j.isLt]
  rfl

private theorem names_boundary (names : PieceNames p r) (i : Fin ds.length)
    (key : p.cell.key = some (ringAt ds i)) (j : Fin (ds.get i).length) :
    ∃ a : Fin (m+1), a.val = (p.view .vertex).bucket.length+j.val ∧ vertex a = G.tail ((ds.get i).get j) := by
  have border : parentRing o.domains p.cell = (ds.get i).map G.tail := by
    rw [parentRing,key]
    exact o.decomposition.boundary (ringAt ds i)
  have len : (parentVertexBucket p).length + (ds.get i).length = m+1 := by
    rw [← names.vertices,pieceVertices,List.length_append,border,List.length_map]
    rfl
  let a : Fin (m+1) := ⟨(parentVertexBucket p).length+j.val,by have := j.isLt; omega⟩
  refine ⟨a,by rw [p.bucket_len],?_⟩
  rw [← names.vertexAt a]
  have h : (parentVertexBucket p).length+j.val < (parentVertexBucket p ++ parentRing o.domains p.cell).length := by
    rw [List.length_append,border,List.length_map]
    exact Nat.add_lt_add_left j.isLt _
  change (parentVertexBucket p ++ parentRing o.domains p.cell)[(parentVertexBucket p).length+j.val]'h = _
  simp only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,border,List.getElem_map]
  rfl

theorem ram_store_reply (names : PieceNames p r) (j : Fin o.cellPostorder.length)
    (this : p.cell = o.cellPostorder.get j) (component : p.component = o.cellLabel j.val)
    (bank : Bank n ds) (reply : record G o.domains p.cell bank (bank p.cell.key))
    (parent : ReplyTableFrame s u) (componentAt : u.regs 640 = p.component.val)
    (order : u.regs 650 = m+1) (cap : CellBankCapacity u (n+1) ds.length)
    (slotAt : u.regs 689 = o.cellSlot j.val)
    (countAt : u.regs 695 = (bank p.cell.key).saved.length)
    (kindAt : u.regs 696 = (bank p.cell.key).plan.kind.val)
    (startAt : u.regs 697 = (bank p.cell.key).plan.start.val)
    (dropAt : u.regs 698 = requestDrop (bank p.cell.key).plan.drop)
    (read : ∀ (k : Fin (bank p.cell.key).saved.length) (a : Fin (m+1)),
      (u.arrs 695)[k.val*(m+1)+a.val]? = some (((bank p.cell.key).saved.get k) (vertex a)).val)
    (fit : 10*(m+1+paletteStride (n+1) ds.length)+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (_ : StoredCell o w bank j t), Exec w saveReply u t time ∧ time ≤ 600*(m+2) ∧
      CellBankCapacity t (n+1) ds.length ∧
      (∀ a : Arr, a < 685 ∨ 690 < a → t.arrs a = u.arrs a) ∧
      (∀ a x, a ≠ 690 → x ≠ o.cellSlot j.val → (t.arrs a)[x]? = (u.arrs a)[x]?) ∧
      ∀ x : ℕ, (∀ k : Fin (bank p.cell.key).saved.length,
          (x < ownPaletteSlot (n+1) ds.length k.val (p.view .vertex).start ∨
            ownPaletteSlot (n+1) ds.length k.val (p.view .vertex).start+(p.view .vertex).bucket.length ≤ x) ∧
          (x < k.val*paletteStride (n+1) ds.length+paletteRingBase p ∨
            k.val*paletteStride (n+1) ds.length+paletteRingBase p+(p.view .vertex).boundary.length ≤ x)) →
        (t.arrs 690)[x]? = (u.arrs 690)[x]? := by
  let paint := (bank p.cell.key).saved
  let request := (bank p.cell.key).plan
  have few : paint.length ≤ 7 := by
    cases key : p.cell.key
    · have h : ∃ a, (bank none).saved = [a] ∧ LocalPaint G o.domains p.cell (planOf bank) a := by
        simpa [record,Reply,key] using reply
      obtain ⟨a,eq,_⟩ := h
      simp [paint,key,eq]
    · rename_i tag
      have menu : Menu G tag.val (LocalPaint G o.domains p.cell (planOf bank)) request paint := by
        simpa [record,Reply,key,paint,request] using reply
      exact menu.bound
  obtain ⟨t,time,run,tm,req,own,ring,capacity,keep,other,frozen⟩ :=
    ram_save_reply names parent componentAt order cap request (o.cell_slot_bound j.val)
      slotAt countAt few kindAt startAt dropAt (fun j a => paint.get j (vertex a)) read fit
  refine ⟨t,time,⟨p,this,component,⟨?_⟩,?_,?_,reply⟩,run,by omega,capacity,keep,other,frozen⟩
  · intro k i
    let q : Fin (p.view .vertex).bucket.length := Fin.cast p.bucket_len.symm i
    obtain ⟨a,loc,eq⟩ := names_owned names i
    have saved := own k q
    change (t.arrs 690)[ownPaletteSlot (n+1) ds.length k.val ((p.view .vertex).start+i.val)]? =
      some (paint.get k ((parentVertexBucket p).get i)).val
    rw [← eq]
    have aEq : (⟨i.val,by have := a.isLt; omega⟩ : Fin (m+1)) = a := Fin.ext loc.symm
    simpa only [q,Fin.val_cast,aEq,ownPaletteSlot,Nat.add_assoc] using saved
  · simpa [this,paint,request] using req
  · intro h
    let i : Fin ds.length := ⟨o.cellSlot j.val,h⟩
    have key : p.cell.key = some (ringAt ds i) := by rw [this]; exact (o.cell_slot_key j).1 h
    have code := (p.incoming_ring i).mpr key
    have base : paletteRingBase p = n+1+5*i.val := by simp [paletteRingBase,p.incoming_code,code]
    have length : (p.view .vertex).boundary.length = (ds.get i).length := by
      change p.boundary.length = _
      simp [PieceLookup.boundary,key,ringAt]
    refine ⟨?_⟩
    intro k j
    let q : Fin (p.view .vertex).boundary.length := Fin.cast length.symm j
    obtain ⟨a,loc,eq⟩ := names_boundary names i key j
    have saved := ring k q
    change (t.arrs 690)[ringPaletteSlot (n+1) ds.length k.val i.val j.val]? =
      some (paint.get k (G.tail ((ds.get i).get j))).val
    rw [← eq]
    have aEq : (⟨(p.view .vertex).bucket.length+j.val,by have := a.isLt; omega⟩ : Fin (m+1)) = a :=
      Fin.ext loc.symm
    simpa only [q,Fin.val_cast,aEq,ringPaletteSlot,base,Nat.add_assoc] using saved

end DFlat.Ram.Peel
