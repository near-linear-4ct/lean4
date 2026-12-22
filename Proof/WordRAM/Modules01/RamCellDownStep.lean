import RamBoundaryRead
import RamPaletteMeaning
import RamPasteColors
import RamCellBank

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Physical

def seedPasteCell : Cmd :=
  .seq (.assign 687 (.read 620 (.reg 640))) (.assign 689 (.read 621 (.reg 640)))

def seedBoundarySelect (out : Arr) : Cmd :=
  .seq (.assign 695 (.read 688 (.reg 689)))
    (.seq (.assign 677 (.op .add (.reg 691) (.op .mul (.const 5) (.reg 689))))
      (readBoundaryColors out))

def finishNonrootCell (out : Arr) (choose : Cmd) : Cmd :=
  .seq (seedBoundarySelect out) (.seq choose (.seq seedPasteCell (pasteCellColors out)))

def finishRootCell (out : Arr) : Cmd :=
  .seq (publishPalette (0,id)) (.seq seedPasteCell (pasteCellColors out))

noncomputable def parentVertexBucket {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} {o : Ordered G ds s} (p : PieceLookup o w) : List (Fin (n+1)) :=
  Buckets.bucket (ownerKey o) p.component

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State} {o : Ordered G ds s} {p : PieceLookup o w} {out : Arr}

def readFrameTables : List Arr := [36,37,600,601,613,614,620,621,622]

def PieceReadFrame (s t : State) : Prop :=
  (∀ a ∈ readFrameTables, t.arrs a = s.arrs a) ∧ t.regs 37 = s.regs 37

theorem read_frame_bound (a : Arr) (mem : a ∈ readFrameTables) : a < 636 := by
  simp only [readFrameTables,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem PieceParentFrame.readFrame {s t : State} (h : PieceParentFrame s t) : PieceReadFrame s t :=
  ⟨fun a ha => by
    apply h.1
    simp only [readFrameTables,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide,
    h.2 37 (by decide)⟩

structure OwnedColors (u : State) (p : PieceLookup o w) (paint : List (Palette n)) : Prop where
  exactRead : ∀ (k : Fin paint.length) (j : Fin (parentVertexBucket p).length),
    (u.arrs 690)[ownPaletteSlot (n+1) ds.length k.val ((p.view .vertex).start+j.val)]? =
      some ((paint.get k) ((parentVertexBucket p).get j)).val

structure IncomingColors (u : State) (i : Fin ds.length) (paint : List (Palette n)) : Prop where
  exactRead : ∀ (k : Fin paint.length) (j : Fin (ds.get i).length),
    (u.arrs 690)[ringPaletteSlot (n+1) ds.length k.val i.val j.val]? =
      some ((paint.get k) (G.tail ((ds.get i).get j))).val

theorem ram_seed_paste_cell (p : PieceLookup o w) (parent : PieceReadFrame s u)
    (key : u.regs 640 = p.component.val) :
    ∃ t, Exec w seedPasteCell u t 6 ∧ t.regs 687 = (parentVertexBucket p).length ∧
      t.regs 689 = (p.view .vertex).start ∧ t.arrs = u.arrs ∧
      ∀ j : ℕ, j ≠ 687 → j ≠ 689 → t.regs j = u.regs j := by
  let a := u.setReg 687 (parentVertexBucket p).length
  let t := a.setReg 689 (p.view .vertex).start
  have fit := p.fit
  have room := Buckets.bucket_room (ownerKey o) p.component
  have idx := LookupEval.reg (w:=w) key (p.component.isLt.trans (by omega))
  have count : (u.arrs 620)[p.component.val]? = some (parentVertexBucket p).length := by
    rw [parent.1 620 (by decide)]
    exact p.vertexGroups.count p.component
  have start : (u.arrs 621)[p.component.val]? = some (p.view .vertex).start := by
    rw [parent.1 621 (by decide)]
    exact p.vertexGroups.starts p.component
  have first : Exec w (.assign 687 (.read 620 (.reg 640))) u a 3 :=
    .assign (eval_read idx count (show (Buckets.bucket (ownerKey o) p.component).length < 2^w by omega))
  have second : Exec w (.assign 689 (.read 621 (.reg 640))) a t 3 :=
    .assign (eval_read idx start (show Buckets.start (ownerKey o) p.component < 2^w by omega))
  exact ⟨t,first.seq second,by simp [t,a],by simp [t],rfl,fun j h₁ h₂ => by simp [t,a,h₁,h₂]⟩

theorem ram_paste_saved_cell (p : PieceLookup o w) (parent : PieceReadFrame s u)
    (key : u.regs 640 = p.component.val) (width : u.regs 690 = paletteStride (n+1) ds.length)
    {paint : List (Palette n)} (colors : OwnedColors u p paint)
    (pick : Candidate) (j : Fin paint.length) (index : j.val = pick.1.val)
    (selected : PaletteSelection u (some pick)) (outside : out ≠ 622 ∧ out ≠ 690 ∧ out ≠ 694)
    (capacity : (u.arrs out).length = n+1) (fit : 12*paletteStride (n+1) ds.length+100 < 2^w) :
    ∃ t time, Exec w (.seq seedPasteCell (pasteCellColors out)) u t time ∧
      time ≤ 50*((parentVertexBucket p).length+1) ∧ (t.arrs out).length = n+1 ∧
      (∀ i : Fin (parentVertexBucket p).length, (t.arrs out)[((parentVertexBucket p).get i).val]? =
        some (pick.2 ((paint.get j) ((parentVertexBucket p).get i))).val) ∧
      (∀ x : Fin (n+1), x ∉ parentVertexBucket p → (t.arrs out)[x.val]? = (u.arrs out)[x.val]?) ∧
      (∀ j : Arr, j ≠ out → j ≠ 694 → t.arrs j = u.arrs j) ∧
      ∀ j : ℕ, j ≠ 94 → j ≠ 685 → j ≠ 687 → j ≠ 689 → t.regs j = u.regs j := by
  obtain ⟨a,seed,len,start,arrs,regs⟩ := ram_seed_paste_cell p parent key
  let bucket := parentVertexBucket p
  have pickA : PaletteSelection a (some pick) := ⟨(regs 680 (by decide) (by decide)).trans selected.1,fun c =>
    (regs (681+c.val) (by have := c.isLt; omega) (by have := c.isLt; omega)).trans (selected.2 c)⟩
  have nd : bucket.Nodup := (List.nodup_finRange _).filter _
  have room := Buckets.bucket_room (ownerKey o) p.component
  have arithmetic : n+1+7*paletteStride (n+1) ds.length+(p.view .vertex).start+bucket.length+30 < 2^w := by
    change (p.view .vertex).start+bucket.length ≤ n+1 at room
    have larger : n+1 ≤ paletteStride (n+1) ds.length := Nat.le_add_right _ _
    omega
  obtain ⟨t,time,paste,tm,cap,words,other,keep,reg⟩ := ram_paste_cell_colors out outside pickA len start
    ((regs 690 (by decide) (by decide)).trans width) arithmetic (by rw [arrs]; exact capacity)
    bucket.get (fun _ _ h => nd.get_inj_iff.mp h) (fun i => paint.get j (bucket.get i))
    (fun i => by rw [arrs,parent.1 622 (by decide)]; exact p.vertexGroups.item p.component i)
    (fun i => by
      rw [arrs]
      have data := colors.exactRead j i
      rw [ownPaletteSlot,index] at data
      simpa only [Nat.add_assoc] using data)
  refine ⟨t,6+time,seed.seq paste,by omega,cap,words,?_,?_,?_⟩
  · intro x miss
    exact (other x.val (fun i h => miss ((show bucket.get i = x from Fin.ext h) ▸ List.get_mem _ i))).trans (by rw [arrs])
  · intro j h₁ h₂
    exact (keep j h₁ h₂).trans (congrFun arrs j)
  · intro j h₁ h₂ h₃ h₄
    exact (reg j h₁ h₂).trans (regs j h₃ h₄)

theorem ram_seed_boundary_select (i : Fin ds.length) {paint : List (Palette n)} (right : Palette n)
    (cap : CellBankCapacity u (n+1) ds.length) (few : paint.length ≤ 7)
    (ring : u.regs 689 = i.val) (count : (u.arrs 688)[i.val]? = some paint.length)
    (colors : IncomingColors (G:=G) u i paint) (source : PieceReadFrame s u)
    (ends : Endpoints s G) (tables : CycleUnpack.Tables G ds s)
    (short : (ds.get i).length ≤ 5) (fresh : out ≠ 693)
    (lab : ∀ j : Fin (ds.get i).length,
      (u.arrs out)[(G.tail ((ds.get i).get j)).val]? = some (right (G.tail ((ds.get i).get j))).val)
    (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (mem : BoundaryMemory), Exec w (seedBoundarySelect out) u t time ∧ time ≤ 180 ∧
      mem.words = t ∧ mem.w = w ∧ BoundaryMeaning mem ((ds.get i).map G.tail) paint right ∧
      (∀ a : Arr, a ≠ 693 → t.arrs a = u.arrs a) ∧
      ∀ k : ℕ, k ≠ 662 → k ≠ 665 → k ≠ 673 → k ≠ 676 → k ≠ 677 → k ≠ 695 → t.regs k = u.regs k := by
  let N := n+1
  let stride := paletteStride N ds.length
  let dst := N+5*i.val
  let a := u.setReg 695 paint.length
  let b := a.setReg 677 dst
  have span : stride = N+5*ds.length := rfl
  have fit' : 12*stride+2*e+100 < 2^w := fit
  have iBound := i.isLt
  have idWord := LookupEval.reg (w:=w) ring (by omega)
  have load : Exec w (.assign 695 (.read 688 (.reg 689))) u a 3 :=
    .assign (eval_read idWord count (by omega))
  have base : Exec w (.assign 677 (.op .add (.reg 691) (.op .mul (.const 5) (.reg 689)))) a b 6 :=
    .assign (LookupEval.add (LookupEval.reg cap.order (by omega))
      (LookupEval.mul (eval_const (by omega)) idWord (by omega)) (by dsimp [dst,N]; omega))
  have endsB : Endpoints b G := ⟨source.2.trans ends.1,fun j => by
    rw [show b.arrs = u.arrs from rfl,source.1 _ (by cases j.2 <;> decide)]; exact ends.2 j⟩
  have lengthAt : (b.arrs 600)[i.val]? = some (ds.get i).length := by
    rw [show b.arrs = u.arrs from rfl,source.1 600 (by decide)]
    exact tables.lengths i
  have dartAt (j : Fin (ds.get i).length) : (b.arrs 601)[5*i.val+j.val]? = some (idx ((ds.get i).get j)) := by
    rw [show b.arrs = u.arrs from rfl,source.1 601 (by decide)]
    exact tables.darts i j
  obtain ⟨t,time,read,tm,ringSize,boundary,arrs,regs⟩ :=
    ram_read_boundary_colors (w:=w) (ds.get i) i endsB ring lengthAt dartAt right lab fresh (short)
      (by omega : n+1+2*e+5*ds.length+40 < 2^w)
  let raw (j k : ℕ) : Fin 4 := if hj : j < paint.length then
    if hk : k < (ds.get i).length then paint.get ⟨j,hj⟩ (G.tail ((ds.get i).get ⟨k,hk⟩)) else 0 else 0
  let given (k : ℕ) : Fin 4 := if hk : k < (ds.get i).length then right (G.tail ((ds.get i).get ⟨k,hk⟩)) else 0
  have capMemory : 7*stride+dst+30 < 2^w := by dsimp [dst]; omega
  have readSaved (j k : ℕ) (hj : j < paint.length) (hk : k < (ds.get i).length) :
      (t.arrs 690)[j*stride+dst+k]? = some (raw j k).val := by
    rw [arrs 690 (by decide),show b.arrs = u.arrs from rfl]
    simp only [raw,dite_eq_left hj,dite_eq_left hk]
    have x := colors.exactRead ⟨j,hj⟩ ⟨k,hk⟩
    simpa [ringPaletteSlot,stride,dst,N,Nat.add_assoc] using x
  have readGiven (j : ℕ) (hj : j < (ds.get i).length) :
      (t.arrs 693)[j]? = some (given j).val := by
    rw [show given j = right (G.tail ((ds.get i).get ⟨j,hj⟩)) from dite_eq_left hj]
    exact boundary ⟨j,hj⟩
  let mem : BoundaryMemory :=
    ⟨t,w,paint.length,(ds.get i).length,stride,dst,raw,given,few,short,capMemory,by omega,
      (regs 695 (by decide) (by decide) (by decide) (by decide)).trans (by simp [b,a]),ringSize,
      (regs 690 (by decide) (by decide) (by decide) (by decide)).trans cap.width,
      (regs 677 (by decide) (by decide) (by decide) (by decide)).trans (by simp [b]),readSaved,readGiven⟩
  refine ⟨t,3+(6+time),mem,load.seq (base.seq read),by omega,rfl,rfl,⟨rfl,by simp [mem],?_,?_⟩,arrs,?_⟩
  · intro j k
    have hk : k.val < (ds.get i).length := by simpa using k.isLt
    change raw j.val k.val = (paint.get j) (((ds.get i).map G.tail).get k)
    simp only [raw,dite_eq_left j.isLt,List.get_eq_getElem,List.getElem_map]
    split
    · rfl
    · rename_i no
      exact (no hk).elim
  · intro k
    have hk : k.val < (ds.get i).length := by simpa using k.isLt
    change given k.val = right (((ds.get i).map G.tail).get k)
    simp only [given,List.get_eq_getElem,List.getElem_map]
    split
    · rfl
    · rename_i no
      exact (no hk).elim
  · intro k n662 n665 n673 n676 n677 n695
    simpa [b,a,n677,n695] using regs k n662 n665 n673 n676

def ChoosesPalettes (cmd : Cmd) (C : ℕ) : Prop := ∀ i : BoundaryMemory, ∃ t time,
    Exec i.w cmd i.words t time ∧ time ≤ C ∧ PaletteSelection t (i.pick paletteChoices) ∧ PaletteFrame i.words t

theorem ram_finish_nonroot_cell (p : PieceLookup o w) (choose : Cmd) {C : ℕ}
    (chooser : ChoosesPalettes choose C)
    (i : Fin ds.length) (key : p.cell.key = some (ringAt ds i))
    {paint : List (Palette n)} {plans : Plans n ds} {request : RingRequest (Fin (n+1))}
    (reply : Reply G o.domains p.cell plans request paint)
    (right : Palette n) (proper : ProperOn G ((ds.get i).map G.tail) right)
    (allows : (request.rule ((ds.get i).map G.tail)).allows right)
    (cap : CellBankCapacity u (n+1) ds.length) (source : PieceReadFrame s u)
    (component : u.regs 640 = p.component.val) (ring : u.regs 689 = i.val)
    (count : (u.arrs 688)[i.val]? = some paint.length)
    (incoming : IncomingColors (G:=G) u i paint) (own : OwnedColors u p paint)
    (lab : ∀ j : Fin (ds.get i).length,
      (u.arrs out)[(G.tail ((ds.get i).get j)).val]? = some (right (G.tail ((ds.get i).get j))).val)
    (fresh : out ≠ 622 ∧ out ≠ 690 ∧ out ≠ 694 ∧ out ≠ 693)
    (capacity : (u.arrs out).length = n+1) (fit : 12*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (chosen : Palette n),
      Exec w (finishNonrootCell out choose) u t time ∧
      time ≤ C+180+50*((parentVertexBucket p).length+1) ∧ (t.arrs out).length = n+1 ∧
      LocalPaint G o.domains p.cell plans chosen ∧
      (∀ x ∈ (ds.get i).map G.tail, chosen x = right x) ∧
      (∀ j : Fin (parentVertexBucket p).length, (t.arrs out)[((parentVertexBucket p).get j).val]? =
        some (chosen ((parentVertexBucket p).get j)).val) ∧
      (∀ x : Fin (n+1), x ∉ parentVertexBucket p → (t.arrs out)[x.val]? = (u.arrs out)[x.val]?) ∧
      (∀ a : Arr, a ≠ out → a ≠ 693 → a ≠ 694 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j < 640 ∨ 700 < j ∨ (690 ≤ j ∧ j ≤ 692) → j ≠ 94 → t.regs j = u.regs j := by
  have menu : Menu G (ds.get i) (LocalPaint G o.domains p.cell plans) request paint := by
    rw [Reply,key] at reply
    exact reply
  have short := (p.obstructing _ (ds.get_mem i)).2.1
  obtain ⟨a,x,mem,seed,tmSeed,atMem,atWord,semantic,arrs,regs⟩ :=
    ram_seed_boundary_select i right cap menu.bound ring count incoming source p.endpoints o.rings short fresh.2.2.2 lab fit
  obtain ⟨v,y,find,tmFind,picked,keep⟩ := chooser mem
  rw [atMem,atWord] at find
  have keepsA : v.arrs = a.arrs := keep.1.trans (congrArg State.arrs atMem)
  have regsA (j : ℕ) (h : j < 680 ∨ 684 < j) : v.regs j = a.regs j :=
    (keep.2 j h).trans (congrArg (fun s : State => s.regs j) atMem)
  obtain ⟨palette,chosenIndex,hit,num,localPaint,agree⟩ := semantic.reply reply key proper allows
  rw [hit] at picked
  have old (k : Arr) (h : k ≠ 693) : v.arrs k = u.arrs k := (congrFun keepsA k).trans (arrs k h)
  have stable (k : ℕ) (h : k < 680 ∨ 684 < k) (n662 : k ≠ 662) (n665 : k ≠ 665) (n673 : k ≠ 673)
      (n676 : k ≠ 676) (n677 : k ≠ 677) (n695 : k ≠ 695) : v.regs k = u.regs k :=
    (regsA k h).trans (regs k n662 n665 n673 n676 n677 n695)
  have sourceV : PieceReadFrame s v := ⟨fun k h =>
    (old k (((read_frame_bound k h).trans (by decide : 636 < 693)).ne)).trans (source.1 k h),
    (stable 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans source.2⟩
  have owned : OwnedColors v p paint := ⟨fun k j => by rw [old 690 (by decide)]; exact own.exactRead k j⟩
  obtain ⟨t,z,write,tmWrite,length,data,unchanged,memT,regsT⟩ :=
    ram_paste_saved_cell p sourceV
      ((stable 640 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans component)
      ((stable 690 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cap.width)
      owned palette chosenIndex num picked ⟨fresh.1,fresh.2.1,fresh.2.2.1⟩
      (by rw [old out fresh.2.2.2]; exact capacity) (by omega)
  refine ⟨t,x+(y+z),palette.2 ∘ paint.get chosenIndex,?_,?_,length,localPaint,agree,data,?_,?_,?_⟩
  · exact seed.seq (find.seq write)
  · omega
  · intro j no; exact (unchanged j no).trans (by rw [old out fresh.2.2.2])
  · intro j f₁ f₂ f₃; exact (memT j f₁ f₃).trans (old j f₂)
  · intro j h ne
    exact (regsT j ne (by omega) (by omega) (by omega)).trans (stable j (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

theorem ram_finish_root_cell (p : PieceLookup o w)
    {paint : List (Palette n)} {plans : Plans n ds} {request : RingRequest (Fin (n+1))}
    (reply : Reply G o.domains p.cell plans request paint) (key : p.cell.key = none)
    (cap : CellBankCapacity u (n+1) ds.length) (source : PieceReadFrame s u)
    (component : u.regs 640 = p.component.val) (own : OwnedColors u p paint)
    (fresh : out ≠ 622 ∧ out ≠ 690 ∧ out ≠ 694) (capacity : (u.arrs out).length = n+1)
    (fit : 12*paletteStride (n+1) ds.length+100 < 2^w) :
    ∃ (t : State) (time : ℕ) (chosen : Palette n), Exec w (finishRootCell out) u t time ∧
      time ≤ 10+50*((parentVertexBucket p).length+1) ∧ (t.arrs out).length = n+1 ∧
      LocalPaint G o.domains p.cell plans chosen ∧
      (∀ j : Fin (parentVertexBucket p).length, (t.arrs out)[((parentVertexBucket p).get j).val]? =
        some (chosen ((parentVertexBucket p).get j)).val) ∧
      (∀ x : Fin (n+1), x ∉ parentVertexBucket p → (t.arrs out)[x.val]? = (u.arrs out)[x.val]?) ∧
      (∀ a : Arr, a ≠ out → a ≠ 694 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j < 640 ∨ 700 < j ∨ (690 ≤ j ∧ j ≤ 692) → j ≠ 94 → t.regs j = u.regs j := by
  have top : ∃ u, paint = [u] ∧ LocalPaint G o.domains p.cell plans u := by simpa [Reply,key] using reply
  obtain ⟨chosen,rfl,good⟩ := top
  obtain ⟨a,init,picked,frame⟩ := ram_publish_palette_words (s:=u) (by omega : 10 < 2^w) (0,id)
  have keep : PieceReadFrame s a :=
    ⟨fun j h => (congrFun frame.1 j).trans (source.1 j h),(frame.2 37 (by decide)).trans source.2⟩
  have colors : OwnedColors a p [chosen] :=
    ⟨fun j k => by rw [frame.1]; exact own.exactRead j k⟩
  obtain ⟨t,time,run,tm,length,data,unchanged,arrs,regs⟩ :=
    ram_paste_saved_cell p keep ((frame.2 640 (by decide)).trans component)
      ((frame.2 690 (by decide)).trans cap.width) colors (0,id) ⟨0,by simp⟩ rfl picked fresh
      (by rw [frame.1]; exact capacity) fit
  exact ⟨t,10+time,chosen,init.seq run,by omega,length,good,fun j => by simpa using data j,
    fun x h => (unchanged x h).trans (by rw [frame.1]),
    fun j a b => (arrs j a b).trans (congrFun frame.1 j),
    fun j h ne => (regs j ne (by omega) (by omega) (by omega)).trans (frame.2 j (by omega))⟩

end DFlat.Ram.Peel
