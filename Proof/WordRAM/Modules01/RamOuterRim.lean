import RamCellPrepare
import RamPieceNumber
import RamQuotientRim

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation Plane.Rotation.Laminar
  Plane.Tile Physical

private def rimWord : Cmd :=
  .seq (readTailAt 636 637 662 641) (.seq (lookupForward .vertex)
    (.seq (.write 709 (.reg 671) (.reg 641))
      (.seq (.write 710 (.reg 671) (.reg 642)) (.assign 662 (.read 639 (.reg 662))))))

private def gatherOuterRim : Cmd :=
  .seq (.assign 711 (.read 600 (.reg 689))) (.seq (.assign 712 (.read 700 (.const 0)))
    (.seq (.assign 662 (.read 700 (.const 1))) (.seq (.alloc 709 (.reg 711))
      (.seq (.alloc 710 (.reg 711)) (.seq (.assign 671 (.const 0)) (forUp 671 (.reg 711) rimWord))))))

private def noOuterRim : Cmd :=
  .seq (.assign 711 (.const 0)) (.seq (.assign 712 (.const 0))
    (.seq (.alloc 709 (.const 0)) (.alloc 710 (.const 0))))

def snapshotOuterRim : Cmd :=
  .ite (.op .lt (.reg 689) (.reg 600)) gatherOuterRim noOuterRim

variable {n e f m k l w : ℕ} {G : Rotation n e f} {H : Rotation m k l}
    {ds : List (List (Plane.Dart e))} {s u : State} {o : Ordered G ds s}
    {v : Fin (m+1) → Fin (n+1)} {p : PieceLookup o w}
    {r : G.Restriction H v (G.inducedEdges v)}

structure RimSnapshot (v : Fin (m+1) → Fin (n+1)) (s : State)
    {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind) : Prop where
  length : s.regs 711 = rim kind
  code : s.regs 712 = kind.val
  localCount : (s.arrs 709).length = rim kind
  nameCount : (s.arrs 710).length = rim kind
  original : ∀ i : Fin (rim kind), (s.arrs 709)[i.val]? = some (H.tail (b.dart i.val)).val
  names : ∀ i : Fin (rim kind), (s.arrs 710)[i.val]? = some (v (H.tail (b.dart i.val))).val

private theorem ram_rim_word (names : PieceNames p r) (parent : PieceParentFrame s u)
    (packed : Board.PiecePacked u H) (key : u.regs 640 = p.component.val)
    {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind) (i : Fin (rim kind))
    (cursor : u.regs 671 = i.val) (dart : u.regs 662 = idx (b.dart i.val))
    (localRoom : (u.arrs 709).length = rim kind) (nameRoom : (u.arrs 710).length = rim kind) :
    ∃ t time, Exec w rimWord u t time ∧ time ≤ 60 ∧ t.regs 662 = idx (b.dart (successor kind i.val)) ∧
      t.arrs 709 = (u.arrs 709).set i.val (H.tail (b.dart i.val)).val ∧
      t.arrs 710 = (u.arrs 710).set i.val (v (H.tail (b.dart i.val))).val ∧
      (∀ a : Arr, a ≠ 709 → a ≠ 710 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j < 641 ∨ (649 < j ∧ j ≠ 662) → t.regs j = u.regs j := by
  let a := b.dart i.val
  let z := u.setReg 641 (H.tail a).val
  have wide := p.fit
  have sizes := piece_sizes r
  have short : rim kind ≤ 5 := by fin_cases kind <;> decide
  have tail := read_tail_at (G:=H) (w:=w) (src:=662) (dst:=641) (low:=636) (high:=637)
    (by omega) dart (packed.ends a)
  let view := (p.view .vertex).rebase z (parent.lookup .vertex) (parent.2 37 (by decide))
  obtain ⟨pos,eq,found⟩ := names.vertex_forward (H.tail a)
  obtain ⟨t,tm,lookup,limit,global,arrs,reg⟩ := lookup_forward view pos
    (show z.regs 640 = p.component.val from key) (by change z.regs 641 = pos.val; simp [z,eq])
  have saved : t.regs 642 = (v (H.tail a)).val := global.trans found
  have localKeep : t.regs 641 = (H.tail a).val := by
    have h : t.regs 641 = z.regs 641 := reg 641 (by decide)
    simpa [z] using h
  have sameArr : t.arrs = u.arrs := arrs
  let t₁ := t.writeArr 709 i.val (H.tail a).val
  let t₂ := t₁.writeArr 710 i.val (v (H.tail a)).val
  let result := t₂.setReg 662 (idx (b.dart (successor kind i.val)))
  have loca : t.regs 671 = i.val := (reg 671 (by decide)).trans cursor
  have word := LookupEval.reg (w:=w) loca (i.isLt.trans (by omega))
  have put : Exec w (.write 709 (.reg 671) (.reg 641)) t t₁ 3 :=
    .write word (LookupEval.reg localKeep ((H.tail a).isLt.trans (by omega))) (by rw [sameArr,localRoom]; exact i.isLt)
  have putName : Exec w (.write 710 (.reg 671) (.reg 642)) t₁ t₂ 3 :=
    .write word (LookupEval.reg saved ((v (H.tail a)).isLt.trans (by omega)))
      (by rw [show t₁.arrs 710 = t.arrs 710 from State.writeArr_arrs_ne _ _ _ (by decide),sameArr,nameRoom]; exact i.isLt)
  have atD : t₂.regs 662 = idx a := (reg 662 (by decide)).trans dart
  have stepData : (t₂.arrs 639)[idx a]? = some (idx (b.dart (successor kind i.val))) := by
    have h : t₂.arrs 639 = u.arrs 639 := by simp [t₂,t₁,sameArr]
    rw [h,← b.next i.val i.isLt]
    exact packed.steps a
  have step : Exec w (.assign 662 (.read 639 (.reg 662))) t₂ result 3 :=
    .assign (eval_read (LookupEval.reg atD ((Add.bound a).trans (by omega))) stepData
      ((Add.bound _).trans (by omega)))
  refine ⟨result,8+(tm+(3+(3+3))),tail.seq (lookup.seq (put.seq (putName.seq step))),by omega,by simp [result],
    by simp [result,t₂,t₁,sameArr,a],by simp [result,t₂,t₁,sameArr,a],?_,?_⟩
  · intro j h₁ h₂; simp [result,t₂,t₁,sameArr,h₁,h₂]
  · intro j h
    have n₁ : j ≠ 641 := by omega
    have n₂ : j ≠ 662 := by omega
    have old : t.regs j = z.regs j := reg j (show j < 642 ∨ 649 < j by omega)
    simpa [result,t₂,t₁,z,n₁,n₂] using old

theorem ram_snapshot_rim (names : PieceNames p r) (parent : PieceParentFrame s u)
    (packed : Board.PiecePacked u H) (key : u.regs 640 = p.component.val)
    {j : Fin (l+1)} {kind : Kind} (b : Polygon H j kind) (ring : Fin ds.length)
    (slot : u.regs 689 = ring.val) (count : u.regs 600 = ds.length)
    (length : (u.arrs 600)[ring.val]? = some (rim kind))
    (kindAt : (u.arrs 700)[0]? = some kind.val) (first : (u.arrs 700)[1]? = some (idx (b.dart 0))) :
    ∃ t time, Exec w snapshotOuterRim u t time ∧ time ≤ 370 ∧ RimSnapshot v t b ∧
      (∀ a : Arr, a ≠ 709 → a ≠ 710 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j < 641 ∨ (649 < j ∧ j ≠ 662 ∧ j ≠ 671 ∧ j ≠ 711 ∧ j ≠ 712) → t.regs j = u.regs j := by
  let N := rim kind
  let a := u.setReg 711 N
  let z := a.setReg 712 kind.val
  let d := z.setReg 662 (idx (b.dart 0))
  let e := d.setArr 709 (List.replicate N 0)
  let f := e.setArr 710 (List.replicate N 0)
  let start := f.setReg 671 0
  have width := p.fit
  have size := (piece_sizes r).2
  have short : N ≤ 5 := by fin_cases kind <;> decide
  have pos : 0 < N := by fin_cases kind <;> decide
  have fitN : N < 2^w := by omega
  let frameRegs (t : State) := ∀ j : ℕ, j < 641 ∨
    (649 < j ∧ j ≠ 662 ∧ j ≠ 671 ∧ j ≠ 711 ∧ j ≠ 712) → t.regs j = u.regs j
  let I (j : ℕ) (t : State) :=
    t.regs 671 = j ∧ t.regs 711 = N ∧ t.regs 712 = kind.val ∧
    (t.arrs 709).length = N ∧ (t.arrs 710).length = N ∧
    (∀ a : Arr, a ≠ 709 → a ≠ 710 → t.arrs a = u.arrs a) ∧ frameRegs t ∧
    (j < N → t.regs 662 = idx (b.dart j)) ∧
    ∀ i : Fin N, i.val < j → (t.arrs 709)[i.val]? = some (H.tail (b.dart i.val)).val ∧
      (t.arrs 710)[i.val]? = some (v (H.tail (b.dart i.val))).val
  have initial : I 0 start := by
    refine ⟨by simp [start],by simp [start,f,e,d,z,a],by simp [start,f,e,d,z],
      by simp [start,f,e,d],by simp [start,f,e,d],?_,?_,by simp [start,f,e,d],?_⟩
    · intro k h₁ h₂; simp [start,f,e,d,z,a,h₁,h₂]
    · unfold frameRegs
      intro k h
      have n₁ : k ≠ 671 := by omega
      have n₂ : k ≠ 662 := by omega
      have n₃ : k ≠ 711 := by omega
      have n₄ : k ≠ 712 := by omega
      simp [start,f,e,d,z,a,n₁,n₂,n₃,n₄]
    · intro i h; omega
  have check (j : ℕ) (_ : j ≤ N) (t : State) (h : I j t) :
      t.regs 671 = j ∧ (Expr.reg 711).eval w t = some N :=
    ⟨h.1,LookupEval.reg h.2.1 fitN⟩
  have body : ∀ j < N, ⦃I j⦄[w] rimWord ⦃fun t => I (j+1) (t.setReg 671 (j+1)) ∧ t.regs 671 = j⦄ ≤ fun _ => 60 := by
    rintro j hj t ⟨cur,len,shape,cap1,cap2,keep,regs,atD,done⟩
    let i : Fin N := ⟨j,hj⟩
    have old : PieceParentFrame s t :=
      ⟨fun k h => by
        have below := piece_parent_bound k h
        exact (keep k ((below.trans (by decide : 636 < 709)).ne) ((below.trans (by decide : 636 < 710)).ne)).trans (parent.1 k h),
        fun k h => (regs k (.inl ((piece_register_bound k h).trans (by decide : 640 < 641)))).trans (parent.2 k h)⟩
    have ready : Board.PiecePacked t H := ⟨(regs 650 (by decide)).trans packed.order,
      (regs 651 (by decide)).trans packed.edges,fun a => by rw [keep _ (by cases a.2 <;> decide) (by cases a.2 <;> decide)]; exact packed.ends a,
      fun a => by rw [keep 639 (by decide) (by decide)]; exact packed.steps a⟩
    obtain ⟨v,tm,run,cost,next,p1,p2,arrs,regsV⟩ := ram_rim_word names old ready
      ((regs 640 (by decide)).trans key) b i cur (atD hj) cap1 cap2
    refine ⟨v,tm,run,cost,⟨by simp,?_,?_,?_,?_,?_,?_,?_,?_⟩,(regsV 671 (by decide)).trans cur⟩
    · simpa using (regsV 711 (by decide)).trans len
    · simpa using (regsV 712 (by decide)).trans shape
    · rw [State.setReg_arrs,p1,List.length_set,cap1]
    · rw [State.setReg_arrs,p2,List.length_set,cap2]
    · intro k no1 no2
      exact (arrs k no1 no2).trans (keep k no1 no2)
    · unfold frameRegs
      intro k out
      exact (State.setReg_regs_ne _ _ (show k ≠ 671 by omega)).trans ((regsV k (by omega)).trans (regs k out))
    · intro h
      have eq : successor kind i.val = j+1 := Nat.mod_eq_of_lt h
      exact next.trans (congrArg (fun k => idx (b.dart k)) eq)
    · intro k hk
      rw [State.setReg_arrs,p1,p2]
      by_cases earlier : k.val < j
      · rw [List.getElem?_set_ne (Nat.ne_of_gt earlier),List.getElem?_set_ne (Nat.ne_of_gt earlier)]
        exact done k earlier
      · have eq : k = i := Fin.ext (by dsimp [i]; omega)
        subst k
        exact ⟨List.getElem?_set_self (cap1.symm ▸ hj),List.getElem?_set_self (cap2.symm ▸ hj)⟩
  obtain ⟨t,time,loop,tm,_,len,shape,cap1,cap2,keep,regs,_,done⟩ := Triple.forUp_const I N 60 (by omega) fitN check body _ initial
  have idx := LookupEval.reg (w:=w) slot (ring.isLt.trans (by omega))
  have load : Exec w (.assign 711 (.read 600 (.reg 689))) u a 3 := .assign (eval_read idx length fitN)
  have kindRead : Exec w (.assign 712 (.read 700 (.const 0))) a z 3 :=
    .assign (eval_read (eval_const (by omega)) kindAt (kind.isLt.trans (by omega)))
  have firstRead : Exec w (.assign 662 (.read 700 (.const 1))) z d 3 :=
    .assign (eval_read (eval_const (by omega)) first ((Add.bound _).trans (by omega)))
  have alloc1 : Exec w (.alloc 709 (.reg 711)) d e (1+N) := .alloc (LookupEval.reg (by simp [d,z,a]) fitN)
  have alloc2 : Exec w (.alloc 710 (.reg 711)) e f (1+N) := .alloc (LookupEval.reg (by simp [e,d,z,a]) fitN)
  have seed : Exec w (.assign 671 (.const 0)) f start 2 := exec_setc (by omega)
  have run : Exec w gatherOuterRim u t (3+(3+(3+((1+N)+((1+N)+(2+time)))))) :=
    load.seq (kindRead.seq (firstRead.seq (alloc1.seq (alloc2.seq (seed.seq loop)))))
  have test := (eval_op (bop:=.lt) idx (LookupEval.reg count (by omega))).trans (binop_lt (show 1 < 2^w by omega))
  rw [ite_eq_left ring.isLt] at test
  change time ≤ 3+N*67 at tm
  exact ⟨t,3+(3+(3+(3+((1+N)+((1+N)+(2+time)))))),.ite_true test (by decide) run,by omega,
    ⟨len,shape,cap1,cap2,fun i => (done i i.isLt).1,fun i => (done i i.isLt).2⟩,keep,fun j h => regs j h⟩

theorem ram_snapshot_no_rim (slot : u.regs 689 = ds.length) (count : u.regs 600 = ds.length)
    (fit : ds.length+5 < 2^w) :
    ∃ t, Exec w snapshotOuterRim u t 9 ∧ t.regs 711 = 0 ∧ t.regs 712 = 0 ∧
      t.arrs 709 = [] ∧ t.arrs 710 = [] ∧
      (∀ a : Arr, a ≠ 709 → a ≠ 710 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j ≠ 711 → j ≠ 712 → t.regs j = u.regs j := by
  let a := u.setReg 711 0
  let b := a.setReg 712 0
  let c := b.setArr 709 []
  let t := c.setArr 710 []
  have test := (eval_op (bop:=.lt) (LookupEval.reg slot (by omega : ds.length < 2^w))
    (LookupEval.reg count (by omega))).trans (binop_lt (show 1 < 2^w by omega))
  have branch : (Expr.op .lt (.reg 689) (.reg 600)).eval w u = some 0 := by simpa using test
  have set1 : Exec w (.assign 711 (.const 0)) u a 2 := exec_setc (by omega)
  have set2 : Exec w (.assign 712 (.const 0)) a b 2 := exec_setc (by omega)
  have put1 : Exec w (.alloc 709 (.const 0)) b c 1 := .alloc (eval_const (by omega))
  have put2 : Exec w (.alloc 710 (.const 0)) c t 1 := .alloc (eval_const (by omega))
  exact ⟨t,.ite_false branch (set1.seq (set2.seq (put1.seq put2))),by simp [t,c,b,a],by simp [t,c,b],
    by simp [t,c],by simp [t],fun j h₁ h₂ => by simp [t,c,b,a,h₁,h₂],fun j h₁ h₂ => by simp [t,c,b,a,h₁,h₂]⟩

theorem ram_snapshot_prepared {q : Prepared G ds s} {j : Fin q.ordered.cellPostorder.length}
    {plans : Plans n ds} {cuts : ∀ i : Label ds, Cut G q.ordered.root i.val}
    (cell : PreparedCell q w cuts plans j u) (parent : PieceParentFrame s u)
    (component : u.regs 640 = cell.lookup.component.val) (slot : u.regs 689 = q.ordered.cellSlot j.val) :
    ∃ t time, Exec w snapshotOuterRim u t time ∧ time ≤ 370 ∧
      (∀ h : q.ordered.cellSlot j.val < ds.length,
        let label := ringAt ds ⟨q.ordered.cellSlot j.val,h⟩
        ∃ idx : Fin cell.rows.ordering.rings.length, idx.val = 0 ∧
          BoundaryFace cell.restriction label.val (pieceSide cell.lookup.cell (cuts label))
            (cell.rows.ordering.rings.get idx) ∧
          RimSnapshot cell.vertex t (cell.layout.board.poly (cell.rows.ordering.rings.get idx))) ∧
      (ds.length ≤ q.ordered.cellSlot j.val → t.regs 711 = 0 ∧ t.regs 712 = 0 ∧
        t.arrs 709 = [] ∧ t.arrs 710 = []) ∧
      (∀ a : Arr, a ≠ 709 → a ≠ 710 → t.arrs a = u.arrs a) ∧
      ∀ j : ℕ, j < 641 ∨ (649 < j ∧ j ≠ 662 ∧ j ≠ 671 ∧ j ≠ 711 ∧ j ≠ 712) → t.regs j = u.regs j := by
  let p := cell.lookup
  have width := p.fit
  have count : u.regs 600 = ds.length := (parent.2 600 (by decide)).trans q.ordered.rings.count
  by_cases nonroot : q.ordered.cellSlot j.val < ds.length
  · let i : Fin ds.length := ⟨q.ordered.cellSlot j.val,nonroot⟩
    let label := ringAt ds i
    have hkey : p.cell.key = some label := by
      change cell.lookup.cell.key = some label
      rw [cell.cell]
      exact (q.ordered.cell_slot_key j).1 nonroot
    have h := (p.incoming_ring i).mpr hkey
    have positive : 0 < p.incidentIDs.length := by rw [PieceLookup.incidentIDs,List.length_append,h]; simp
    let j₀ : Fin p.incidentIDs.length := ⟨0,positive⟩
    let idx := Fin.cast cell.rows.length.symm j₀
    have ids : p.incidentIDs.get j₀ = i := by
      have head : p.incidentIDs[0]? = some i := by simp [PieceLookup.incidentIDs,h]
      rw [List.getElem?_eq_getElem positive] at head
      exact Option.some.inj head
    let face := cell.rows.ordering.rings.get idx
    have on : BoundaryFace cell.restriction label.val (pieceSide p.cell (cuts label)) face := by
      have exactAt := cell.rows.onFace j₀
      change BoundaryFace cell.restriction (ringAt ds (p.incidentIDs.get j₀)).val
        (pieceSide p.cell (cuts (ringAt ds (p.incidentIDs.get j₀)))) face at exactAt
      rwa [ids] at exactAt
    have size : rim (cell.layout.board.kind face) = (ds.get i).length :=
      (congrArg rim (cell.layout.atRing cell.faces on).1).trans (cell.placement.size label (.inl hkey))
    have length : (u.arrs 600)[i.val]? = some (rim (cell.layout.board.kind face)) := by
      rw [size,parent.1 600 (by decide)]
      exact q.ordered.rings.lengths i
    obtain ⟨t,time,run,tm,snapshot,keep,regs⟩ :=
      ram_snapshot_rim cell.names parent cell.packed component (cell.layout.board.poly face) i slot count length
        (by simpa only [show idx.val = 0 from rfl,Nat.mul_zero] using cell.input.kind idx)
        (by simpa only [show idx.val = 0 from rfl,Nat.mul_zero,zero_add] using cell.input.first idx)
    exact ⟨t,time,run,tm,fun _ => ⟨idx,rfl,on,snapshot⟩,fun impossible => (nonroot.not_ge impossible).elim,keep,regs⟩
  · have top : u.regs 689 = ds.length := slot.trans (Nat.le_antisymm (q.ordered.cell_slot_bound _) (Nat.le_of_not_gt nonroot))
    obtain ⟨t,run,z₁,z₂,a₁,a₂,keep,regs⟩ := ram_snapshot_no_rim (w:=w) top count (by omega)
    exact ⟨t,9,run,by decide,fun h => (nonroot h).elim,fun _ => ⟨z₁,z₂,a₁,a₂⟩,keep,
      fun j h => regs j (by omega) (by omega)⟩

end DFlat.Ram.Peel
