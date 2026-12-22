import RamBoard
import RamBoardMatch
import RamContractChild

/-! Create a recursive triangulation of a filled cell and retain its
exact simple quotient and original-to-compact vertex map. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Tile
open Physical Physical.BulkRam Rotation.Bulk
set_option maxRecDepth 2400

def captureQuotient : Cmd :=
  writeArray 708 708 (.op .sub (.read 228 (.read 642 (.reg 94))) (.const 1))

theorem ram_capture_quotient {N M w : Nat} {s : State}
    (repr : Fin N → Fin N) (key : Fin N → Fin M) (size : s.regs 708 = N)
    (reps : ∀ x, (s.arrs 642)[x.val]? = some (repr x).val)
    (keys : ∀ x, (s.arrs 228)[(repr x).val]? = some ((key x).val+1))
    (fit : N+M+20 < 2^w) :
    ∃ t k, Exec w captureQuotient s t k ∧ k ≤ 30*(N+1) ∧
      (t.arrs 708).length = N ∧ (∀ x, (t.arrs 708)[x.val]? = some (key x).val) := by
  obtain ⟨t,k,run,fee,len,cells,_,_⟩ := ram_write_array (w := w) (dst := 708)
    (value := .op .sub (.read 228 (.read 642 (.reg 94))) (.const 1))
    (fun x => (key x).val) (by decide : (708 : Reg) ≠ 94) size (by omega) (by omega) (by decide) (by
      intro x u atX mem _
      have cursor : (Expr.reg 94).eval w u = some x.val :=
        by simp [atX,show x.val < 2^w from x.isLt.trans (by omega)]
      have lookup := eval_read (a := 642) cursor (by rw [mem 642 (by decide)]; exact reps x)
        ((repr x).isLt.trans (by omega))
      have code := eval_read (a := 228) lookup (by rw [mem 228 (by decide)]; exact keys x)
        (show (key x).val+1 < 2^w by have := (key x).isLt; omega)
      exact (eval_op (bop := .sub) code (eval_const (by omega : 1 < 2^w))).trans
        (by simp [BinOp.eval,BinOp.raw,show (key x).val < 2^w from (key x).isLt.trans (by omega)]))
  exact ⟨t,k,run,fee,len,cells⟩

def boardChild : Cmd :=
  .seq program (.seq (.assign 708 (.reg 30)) (.seq contractChild captureQuotient))

theorem ram_board_child_with {n e f w : Nat} {R : Rotation n e f} {B : Tile.Board R} {o : B.Ordering}
    {drop : J f → Nat} {s : State} {killed : Fin B.edges.length → Bool} (F : B.OrderedFilling o)
    (matching : Rotation.Bulk.Matching F.result killed)
  (maskEq : ∀ i, kill (drop := drop) F i = killed i)
    (large : 4 ≤ (vertices F.result killed).length)
    (packed : PiecePacked s R) (rows : FaceRows s o drop)
    (width : wordSize 2 (n+1+o.rings.length) ≤ w)
    (fit : 2*(n+1)+24*(e+o.rings.length)+200 < 2^w) :
    let m := (vertices F.result killed).length-1
    let phi := fun x => matching.vertexIndex.key (rep F.result killed x)
    ∃ t time, Exec w boardChild s t time ∧ time ≤ (linearConstant+150000)*(n+1+e+o.rings.length+1) ∧
      t.regs 30 = m+1 ∧ t.regs 650 = n+1 ∧ t.regs 708 = B.vertices.length-1+1 ∧
      (t.arrs 708).length = B.vertices.length-1+1 ∧
      (∀ x, (t.arrs 708)[x.val]? = some (phi x).val) ∧
      (∀ a, 657 < a → a ≠ 708 → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ S : Rotation m k l, Child.Packed t S ∧ S.Simple ∧ S.Spherical ∧
        (∀ i j, S.H i j ↔ ∃ x y, F.result.H x y ∧ i ≠ j ∧ phi x = i ∧ phi y = j) ∧
        ∃ p q, ∃ H : Rotation m p q, H.Triangulated ∧ (∀ i j, S.H i j → H.H i j) ∧
          Endpoints t H ∧ Arrays t H ∧ Degrees t H := by
  have edgeCap : B.edges.length ≤ e+5*o.rings.length := by
    rw [← B.edgeBase_end (o := o)]; exact B.edge_size _
  have vertexCap : B.vertices.length-1+1 ≤ n+1+o.rings.length := by
    rw [← B.vertexBase_end (o := o)]; exact B.vertex_size _
  let N := B.vertices.length-1+1
  let m := (vertices F.result killed).length-1
  have count := matching.counts.1
  have capM : m+1 ≤ N := by
    have pos := matching.counts.2.2.1
    change (vertices F.result killed).length + _ = N at count
    unfold m
    omega
  obtain ⟨a,ka,ra,ta,orderA,endsA,arraysA,maskA,memA,regsA⟩ :=
    ram_board (w := w) F packed rows (by unfold WordFit; omega)
  let b := a.setReg 708 N
  have readN : (Expr.reg 30).eval w a = some N := by
    simp [show a.regs 30 = N from orderA,show N < 2^w by unfold N; omega]
  have rb : Exec w (.assign 708 (.reg 30)) a b 2 := .assign readN
  have orderB : b.regs 30 = N := orderA
  have endsB : Endpoints b F.result := ⟨endsA.1,endsA.2⟩
  obtain ⟨c,kc,rc,tc,ordC,mapC,memC,i,j,S,base,simple,sph,adj,p,q,H,tri,inc,endsC,arraysC,degreesC⟩ :=
    ram_contract_child_packed (w := w) matching large orderB endsB arraysA (fun i => by rw [← maskEq i]; exact maskA i)
      ((wordSize_mono_right 2 vertexCap).trans width) (by omega)
  have countC : c.regs 708 = N := (rc.regs_eq_of_not_mem_writtenRegs (r := 708) (by decide)).trans (by simp [b])
  obtain ⟨t,kt,rt,tt,len,mapping⟩ := ram_capture_quotient (w := w) (rep F.result killed)
    (fun x => matching.vertexIndex.key (rep F.result killed x)) countC
    (fun x => (mapC x).1) (fun x => (mapC x).2) (by omega)
  have exec : Exec w boardChild s t (ka+(2+(kc+kt))) := ra.seq (rb.seq (rc.seq rt))
  have stableReg (r : Reg) (ne : r ≠ 94) : t.regs r = c.regs r :=
    rt.regs_eq_of_not_mem_writtenRegs (by simpa [captureQuotient,writeArray,Parts.transfer,forUp,Cmd.writtenRegs] using ne)
  have stableArr (a : Arr) (ne : a ≠ 708) : t.arrs a = c.arrs a :=
    rt.arrs_eq_of_not_mem_writtenArrs (by simpa [captureQuotient,writeArray,Parts.transfer,forUp,Cmd.writtenArrs] using ne)
  have simpleT : Child.Packed t S := by
    refine ⟨(stableReg 151 (by decide)).trans base.order,(stableReg 153 (by decide)).trans base.edges,
      ?_,?_,?_⟩
    · intro d; rw [stableArr _ (by split <;> decide)]; exact base.tail d
    · intro d; rw [stableArr 231 (by decide)]; exact base.around d
    · intro d; rw [stableArr 232 (by decide)]; exact base.step d
  have endsT : Endpoints t H := by
    refine ⟨(stableReg 37 (by decide)).trans endsC.1,?_⟩
    intro d; rw [stableArr _ (by split <;> decide)]; exact endsC.2 d
  have arraysT : Arrays t H := by
    intro d; rw [stableArr 220 (by decide),stableArr 221 (by decide)]; exact arraysC d
  have degreesT : Degrees t H := by intro x; rw [stableArr 223 (by decide)]; exact degreesC x
  have fee : ka+(2+(kc+kt)) ≤ (linearConstant+150000)*(n+1+e+o.rings.length+1) := by
    change kc ≤ 20000*(N+B.edges.length+1) at tc
    change kt ≤ 30*(N+1) at tt
    have le := Nat.mul_le_mul_left linearConstant
      (show e+o.rings.length+1 ≤ n+1+e+o.rings.length+1 by omega)
    rw [Nat.add_mul]
    omega
  refine ⟨t,_,exec,fee,(stableReg 30 (by decide)).trans ordC,?_,(stableReg 708 (by decide)).trans countC,
    len,mapping,?_,i,j,S,simpleT,simple,sph,adj,p,q,H,tri,inc,endsT,arraysT,degreesT⟩
  · exact (exec.regs_eq_of_not_mem_writtenRegs (r := 650) (by decide)).trans packed.order
  · intro a hi ne
    have aNe (j : Arr) (bound : j ≤ 657) : a ≠ j := (bound.trans_lt hi).ne.symm
    exact (stableArr a ne).trans ((memC a hi).trans
      (memA a (aNe 36 (by decide)) (aNe 37 (by decide)) (aNe 220 (by decide))
        (aNe 221 (by decide)) (aNe 640 (by decide))))

theorem ram_board_child {n e f w : Nat} {R : Rotation n e f} {B : Tile.Board R} {o : B.Ordering}
    {drop : J f → Nat} {s : State} (F : B.OrderedFilling o)
    (matching : Rotation.Bulk.Matching F.result (kill (drop := drop) F))
    (large : 4 ≤ (vertices F.result (kill (drop := drop) F)).length)
    (packed : PiecePacked s R) (rows : FaceRows s o drop)
    (width : wordSize 2 (n+1+o.rings.length) ≤ w)
    (fit : 2*(n+1)+24*(e+o.rings.length)+200 < 2^w) :
    let m := (vertices F.result (kill (drop := drop) F)).length-1
    let phi := fun x => matching.vertexIndex.key (rep F.result (kill (drop := drop) F) x)
    ∃ t time, Exec w boardChild s t time ∧ time ≤ (linearConstant+150000)*(n+1+e+o.rings.length+1) ∧
      t.regs 30 = m+1 ∧ t.regs 650 = n+1 ∧ t.regs 708 = B.vertices.length-1+1 ∧
      (t.arrs 708).length = B.vertices.length-1+1 ∧
      (∀ x, (t.arrs 708)[x.val]? = some (phi x).val) ∧
      (∀ a, 657 < a → a ≠ 708 → t.arrs a = s.arrs a) ∧
      ∃ k l, ∃ S : Rotation m k l, Child.Packed t S ∧ S.Simple ∧ S.Spherical ∧
        (∀ i j, S.H i j ↔ ∃ x y, F.result.H x y ∧ i ≠ j ∧ phi x = i ∧ phi y = j) ∧
        ∃ p q, ∃ H : Rotation m p q, H.Triangulated ∧ (∀ i j, S.H i j → H.H i j) ∧
          Endpoints t H ∧ Arrays t H ∧ Degrees t H :=
  ram_board_child_with F matching (fun _ => rfl) large packed rows width fit

abbrev boardSmall : Cmd := boardChild

theorem ram_board_small {n e f w : Nat} {R : Rotation n e f} {B : Tile.Board R} {o : B.Ordering}
    {drop : J f → Nat} {s : State} {killed : Fin B.edges.length → Bool} (F : B.OrderedFilling o)
    (matching : Rotation.Bulk.Matching F.result killed)
    (maskEq : ∀ i, kill (drop := drop) F i = killed i)
    (small : (vertices F.result killed).length ≤ 3)
    (packed : PiecePacked s R) (rows : FaceRows s o drop)
    (fit : 2*(n+1)+24*(e+o.rings.length)+200 < 2^w) :
    let m := (vertices F.result killed).length-1
    let phi := matching.minorMap
    ∃ t time, Exec w boardSmall s t time ∧ time ≤ (linearConstant+4000)*(n+1+e+o.rings.length+1) ∧
      t.regs 30 = m+1 ∧ t.regs 650 = n+1 ∧ t.regs 708 = B.vertices.length-1+1 ∧
      (t.arrs 708).length = B.vertices.length-1+1 ∧
      (∀ x, (t.arrs 708)[x.val]? = some (phi x).val) ∧
      (∀ a, 650 < a → a ≠ 708 → t.arrs a = s.arrs a) ∧ Child.Packed t matching.numbered := by
  have edgeCap : B.edges.length ≤ e+5*o.rings.length := by
    rw [← B.edgeBase_end (o := o)]; exact B.edge_size _
  have vertexCap : B.vertices.length-1+1 ≤ n+1+o.rings.length := by
    rw [← B.vertexBase_end (o := o)]; exact B.vertex_size _
  let N := B.vertices.length-1+1
  let m := (vertices F.result killed).length-1
  have capM : m+1 ≤ N := by
    have pos := matching.counts.2.2.1
    have count : (vertices F.result killed).length + (removed killed).length = N := matching.counts.1
    unfold m
    omega
  obtain ⟨a,ka,ra,ta,orderA,endsA,arraysA,maskA,memA,_⟩ :=
    ram_board (w := w) F packed rows (by unfold WordFit; omega)
  let b := a.setReg 708 N
  have rb : Exec w (.assign 708 (.reg 30)) a b 2 := .assign
    (by simp [show a.regs 30 = N from orderA,show N < 2^w by unfold N; omega])
  have endsB : Endpoints b F.result := ⟨endsA.1,endsA.2⟩
  obtain ⟨c,kc,rc,tc,base,mapC,_,memC,_,_⟩ :=
    ram_contract (w := w) matching (s := b) orderA endsB arraysA
      (fun i => by rw [← maskEq i]; exact maskA i) (by omega)
  let u := c.setReg 30 (m+1)
  have sizeU : Exec w (.assign 30 (.reg 151)) c u 2 :=
    .assign (by simp [show c.regs 151 = m+1 from base.order,show m+1 < 2^w by omega])
  have short : m+1 ≤ 3 := by unfold m; omega
  have low : quotientBig.eval w c = some 0 := by
    have h := quotient_big_eval (w := w) (show c.regs 151 = m+1 from base.order) (by omega)
    simpa only [ite_eq_right (Nat.not_lt_of_ge short)] using h
  have contractRun : Exec w contractChild b u (kc+5) := rc.seq (.ite_false low sizeU)
  have countC : c.regs 708 = N :=
    (rc.regs_eq_of_not_mem_writtenRegs (r := 708) (by decide)).trans (by simp [b])
  obtain ⟨t,kt,rt,tt,len,mapping⟩ := ram_capture_quotient (w := w) (s := u)
    (rep F.result killed) matching.minorMap countC
    (fun x => (mapC x).1) (fun x => (mapC x).2) (by omega)
  have run : Exec w boardSmall s t (ka+(2+((kc+5)+kt))) := ra.seq (rb.seq (contractRun.seq rt))
  have fee : ka+(2+((kc+5)+kt)) ≤ (linearConstant+4000)*(n+1+e+o.rings.length+1) := by
    change kc ≤ 500*(N+B.edges.length+1) at tc
    change kt ≤ 30*(N+1) at tt
    have le := Nat.mul_le_mul_left linearConstant
      (show e+o.rings.length+1 ≤ n+1+e+o.rings.length+1 by omega)
    rw [Nat.add_mul]
    omega
  refine ⟨t,_,run,fee,(rt.regs_eq_of_not_mem_writtenRegs (r := 30) (by decide)).trans rfl,
    (run.regs_eq_of_not_mem_writtenRegs (r := 650) (by decide)).trans packed.order,
    (rt.regs_eq_of_not_mem_writtenRegs (r := 708) (by decide)).trans countC,len,mapping,?_,?_⟩
  · intro j high ne
    have away (a : Arr) (bound : a ≤ 650) : j ≠ a := (bound.trans_lt high).ne.symm
    have keepRT : t.arrs j = u.arrs j := rt.arrs_eq_of_not_mem_writtenArrs (by
      rwa [show captureQuotient.writtenArrs = {708} by decide,Finset.mem_singleton])
    have keepC : c.arrs j = b.arrs j := memC j (by
      simp [away 226 (by decide),away 228 (by decide),away 229 (by decide),away 230 (by decide),
        away 231 (by decide),away 232 (by decide),away 233 (by decide),away 234 (by decide),
        away 641 (by decide),away 642 (by decide),away 650 le_rfl])
    exact keepRT.trans (keepC.trans (memA j (away 36 (by decide)) (away 37 (by decide))
      (away 220 (by decide)) (away 221 (by decide)) (away 640 (by decide))))
  · refine ⟨(rt.regs_eq_of_not_mem_writtenRegs (r := 151) (by decide)).trans base.order,
      (rt.regs_eq_of_not_mem_writtenRegs (r := 153) (by decide)).trans base.edges,?_,?_,?_⟩
    · intro d
      rw [rt.arrs_eq_of_not_mem_writtenArrs (a := if d.2 then 234 else 233) (by split <;> decide)]
      exact base.tail d
    · intro d; rw [rt.arrs_eq_of_not_mem_writtenArrs (a := 231) (by decide)]; exact base.around d
    · intro d; rw [rt.arrs_eq_of_not_mem_writtenArrs (a := 232) (by decide)]; exact base.step d

end DFlat.Ram.Board
