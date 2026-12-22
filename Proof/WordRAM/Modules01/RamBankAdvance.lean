import RamStoredReply

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u t : State} {o : Ordered G ds s} {p : PieceLookup o w} {bank : Bank n ds}

private theorem within_bucket (p : PieceLookup o w) :
    (p.view .vertex).start+(p.view .vertex).bucket.length ≤ n+1 := by
  simpa [PieceLookup.view,PieceLookup.start,PieceLookup.bucket] using Buckets.bucket_room (ownerKey o) p.component

private theorem ring_base_key (p : PieceLookup o w) (j : Fin o.cellPostorder.length)
    (key : p.cell = o.cellPostorder.get j) :
    (o.cellSlot j.val < ds.length → paletteRingBase p = n+1+5*(o.cellSlot j.val)) ∧
    (ds.length ≤ o.cellSlot j.val → (p.view .vertex).boundary.length = 0) := by
  constructor
  · intro h
    have atKey : p.cell.key = some (ringAt ds ⟨o.cellSlot j.val,h⟩) :=
      (congrArg (fun c => c.key) key).trans ((o.cell_slot_key j).1 h)
    have incoming := (p.incoming_ring _).mpr atKey
    simp [paletteRingBase,p.incoming_code,incoming]
  · intro h
    have atKey : p.cell.key = none := (congrArg (fun c => c.key) key).trans ((o.cell_slot_key j).2 h)
    change p.boundary.length = 0
    simp [PieceLookup.boundary,atKey]

private theorem upper_slot {stride i j a beginAt count : ℕ}
    (ha : a < stride) (hn : beginAt+count ≤ stride) (disjoint : a < beginAt ∨ beginAt+count ≤ a) :
    i*stride+a < j*stride+beginAt ∨ j*stride+beginAt+count ≤ i*stride+a := by
  rcases lt_trichotomy i j with h|rfl|h
  · have sum := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at sum
    omega
  · omega
  · have sum := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at sum
    omega

theorem preserve_stored_cell {a b : Fin o.cellPostorder.length} (old : StoredCell o w bank a u)
    (ne : a ≠ b) (newKey : p.cell = o.cellPostorder.get b) (newComponent : p.component = o.cellLabel b.val)
    (newCount : ℕ)
    (table : ∀ i j, i ≠ 690 → j ≠ o.cellSlot b.val → (t.arrs i)[j]? = (u.arrs i)[j]?)
    (colors : ∀ x : ℕ, (∀ k : Fin newCount,
        (x < ownPaletteSlot (n+1) ds.length k.val (p.view .vertex).start ∨
          ownPaletteSlot (n+1) ds.length k.val (p.view .vertex).start+(p.view .vertex).bucket.length ≤ x) ∧
        (x < k.val*paletteStride (n+1) ds.length+paletteRingBase p ∨
          k.val*paletteStride (n+1) ds.length+paletteRingBase p+(p.view .vertex).boundary.length ≤ x)) →
      (t.arrs 690)[x]? = (u.arrs 690)[x]?) :
    Nonempty (StoredCell o w bank a t) := by
  let q := old.lookup
  let pool := paletteStride (n+1) ds.length
  have neqSlot : o.cellSlot a.val ≠ o.cellSlot b.val := fun eq => ne (o.cell_slot_injective eq)
  have neqComponent : q.component ≠ p.component := fun eq =>
    ne (o.cell_label_injective (old.component.symm.trans (eq.trans newComponent)))
  have ownLastP := within_bucket p
  have ownLastQ := within_bucket q
  have ringAfter : n+1 ≤ paletteRingBase p := Nat.le_add_right _ _
  have ringLast := palette_ring_room (p:=p)
  have bigger : n+1 ≤ pool := Nat.le_add_right _ _
  have ownKeep (i j : ℕ) (hj : j < (parentVertexBucket q).length) :
      (t.arrs 690)[ownPaletteSlot (n+1) ds.length i ((q.view .vertex).start+j)]? =
        (u.arrs 690)[ownPaletteSlot (n+1) ds.length i ((q.view .vertex).start+j)]? := by
    let y := (q.view .vertex).start+j
    have hQ : j < (q.view .vertex).bucket.length := by rw [q.bucket_len]; exact hj
    have yN : y < n+1 := by dsimp [y]; omega
    have outside : y < (p.view .vertex).start ∨ (p.view .vertex).start+(p.view .vertex).bucket.length ≤ y := by
      have before := Buckets.bucket_disjoint (key:=ownerKey o) neqComponent
        (show Buckets.start (ownerKey o) q.component ≤ y by change (q.view .vertex).start ≤ y; dsimp [y]; omega)
        (show y < Buckets.start (ownerKey o) q.component+(Buckets.bucket (ownerKey o) q.component).length by
          change y < (q.view .vertex).start+(parentVertexBucket q).length
          dsimp [y]
          omega)
      change ¬ ( (p.view .vertex).start ≤ y ∧ y < (p.view .vertex).start+(parentVertexBucket p).length) at before
      rw [← p.bucket_len] at before
      omega
    apply colors
    intro k
    exact ⟨upper_slot (yN.trans_le bigger) (ownLastP.trans bigger) outside,
      upper_slot (yN.trans_le bigger) ringLast (.inl (yN.trans_le ringAfter))⟩
  have incomingKeep (h : o.cellSlot a.val < ds.length) (i j : ℕ)
      (hj : j < (ds.get ⟨o.cellSlot a.val,h⟩).length) :
      (t.arrs 690)[ringPaletteSlot (n+1) ds.length i (o.cellSlot a.val) j]? =
        (u.arrs 690)[ringPaletteSlot (n+1) ds.length i (o.cellSlot a.val) j]? := by
    let y := n+1+5*(o.cellSlot a.val)+j
    have short : j < 5 := hj.trans_le (q.obstructing _ (ds.get_mem ⟨o.cellSlot a.val,h⟩)).2.1
    have yRoom : y < pool := by dsimp [y,pool,paletteStride]; omega
    have outside : y < paletteRingBase p ∨ paletteRingBase p+(p.view .vertex).boundary.length ≤ y := by
      have code := ring_base_key p b newKey
      by_cases incoming : o.cellSlot b.val < ds.length
      · rw [code.1 incoming]
        have lim := (p.view .vertex).short
        dsimp [y]
        omega
      · rw [code.2 (Nat.le_of_not_gt incoming),Nat.add_zero]
        omega
    apply colors
    intro k
    have low : (p.view .vertex).start+(p.view .vertex).bucket.length ≤ y :=
      ownLastP.trans (show n+1 ≤ y by dsimp [y]; omega)
    have h₁ := upper_slot (i:=i) (j:=k.val) yRoom (ownLastP.trans bigger) (.inr low)
    have h₂ := upper_slot (i:=i) (j:=k.val) yRoom ringLast outside
    simpa only [ringPaletteSlot,ownPaletteSlot,Nat.add_assoc,y,pool] using And.intro h₁ h₂
  refine ⟨⟨q,old.cell,old.component,⟨?_⟩,⟨?_,?_,?_,?_⟩,?_,old.record⟩⟩
  · intro i j
    exact (ownKeep i.val j.val j.isLt).trans (old.owned.exactRead i j)
  · exact (table 685 _ (by decide) neqSlot).trans old.request.kind
  · exact (table 686 _ (by decide) neqSlot).trans old.request.start
  · exact (table 687 _ (by decide) neqSlot).trans old.request.drop
  · exact (table 688 _ (by decide) neqSlot).trans old.request.menu
  · intro h
    exact ⟨fun i j => (incomingKeep h i.val j.val j.isLt).trans ((old.boundary h).exactRead i j)⟩

theorem reply_replan {c : Part n ds} {plans plans' : Plans n ds}
    {request : RingRequest (Fin (n+1))} {saved : List (Palette n)}
    (h : Reply G o.domains c plans request saved) (same : ∀ i ∈ c.kids, plans i = plans' i) :
    Reply G o.domains c plans' request saved := by
  have localPaint (p : Palette n) (old : LocalPaint G o.domains c plans p) :
      LocalPaint G o.domains c plans' p :=
    ⟨old.1,fun i hi => (same i hi) ▸ old.2 i hi⟩
  unfold Reply at *
  cases key : c.key
  · rw [key] at h
    obtain ⟨p,eq,valid⟩ := h
    exact ⟨p,eq,localPaint p valid⟩
  · rw [key] at h
    exact Menu.mono h localPaint

theorem StoredCell.rebook {j : Fin o.cellPostorder.length} (old : StoredCell o w bank j u)
    (bank' : Bank n ds) (recordEq : bank old.lookup.cell.key = bank' old.lookup.cell.key)
    (plansEq : ∀ i ∈ old.lookup.cell.kids, planOf bank i = planOf bank' i) :
    Nonempty (StoredCell o w bank' j u) := by
  refine ⟨⟨old.lookup,old.cell,old.component,recordEq ▸ old.owned,recordEq ▸ old.request,?_ ,?_⟩⟩
  · intro h
    exact recordEq ▸ old.boundary h
  · exact recordEq ▸ reply_replan old.record plansEq

def CompletedCells (o : Ordered G ds s) (w : ℕ) (bank : Bank n ds) (count : ℕ) (u : State) : Prop :=
  ∀ j : Fin o.cellPostorder.length, j.val < count → Nonempty (StoredCell o w bank j u)

theorem advance_completed_cells (tri : G.Triangulated) (obs : ∀ l ∈ ds, G.Obstructing l)
    (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) (j : Fin o.cellPostorder.length)
    (earlier : CompletedCells o w bank j.val u)
    (entry : Entry n) (bank' : Bank n ds)
    (updated : bank' = Recurrence.Tree.storeAt bank (o.cellPostorder.get j).key entry)
    (stored : StoredCell o w bank' j t) (kept :
      ∀ i : Fin o.cellPostorder.length, i.val < j.val → ∀ _ : StoredCell o w bank i u,
        Nonempty (StoredCell o w bank i t)) :
    CompletedCells o w bank' (j.val+1) t := by
  classical
  intro i h
  by_cases yes : i.val < j.val
  · obtain ⟨old⟩ := earlier i yes
    obtain ⟨now⟩ := kept i yes old
    have pair := List.pairwise_iff_getElem.mp (o.cell_postorder_pairs tri obs free apart)
      i.val j.val i.isLt j.isLt yes
    have nd := ((o.cell_postorder_perm apart).map Recurrence.Tree.Cell.key).nodup_iff.mpr
      (o.decomposition.keys_nodup apart)
    have noKey : now.lookup.cell.key ≠ (o.cellPostorder.get j).key := by
      rw [now.cell]
      intro eq
      have before := nd.getElem_inj.mp (show (o.cellPostorder.map Recurrence.Tree.Cell.key)[i.val]'(by simp [i.isLt]) =
          (o.cellPostorder.map Recurrence.Tree.Cell.key)[j.val]'(by simp [j.isLt]) from by
        simpa only [List.getElem_map,List.get_eq_getElem] using eq)
      exact yes.ne before
    have eq : bank now.lookup.cell.key = bank' now.lookup.cell.key := by
      rw [updated,Recurrence.Tree.storeAt,ite_eq_right noKey]
    have same (k : Label ds) (live : k ∈ now.lookup.cell.kids) : planOf bank k = planOf bank' k := by
      have hit : k ∈ (o.cellPostorder.get i).kids := by rw [← now.cell]; exact live
      have miss : (o.cellPostorder.get j).key ≠ some k := pair k hit
      unfold planOf
      rw [updated,Recurrence.Tree.storeAt,ite_eq_right (Ne.symm miss)]
    exact now.rebook bank' eq same
  · have eq : i = j := Fin.ext (by omega)
    subst i
    exact ⟨stored⟩

end DFlat.Ram.Peel
