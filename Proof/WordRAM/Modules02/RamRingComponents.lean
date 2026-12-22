import RamCycleUnpack
import RamKempeCsr
import DFlat.Plane.CutDetour

/-! Remove all ring vertices from the edge relation and label the remaining
components in the original vertex numbering. Ring vertices are isolated. -/

namespace DFlat.Ram.RingComponents
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Outside Plane Plane.Rotation
open Physical Physical.KempeGraph

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State}

private def offGraph (G : Rotation n e f) (tri : G.Triangulated)
    (ds : List (List (Plane.Dart e))) : SimpleGraph (Fin (n+1)) where
  Adj x y := G.H x y ∧ Laminar.offRings G ds x ∧ Laminar.offRings G ds y
  symm := ⟨fun _ _ ⟨⟨a,hx,hy⟩,px,py⟩ =>
    ⟨⟨Plane.rev a,hy,by simpa only [Rotation.head,Plane.rev_rev] using hx⟩,py,px⟩⟩
  loopless := ⟨fun _ ⟨⟨a,hx,hy⟩,_,_⟩ => tri.noLoop a (hx.trans hy.symm)⟩

private theorem reachable_off (tri : G.Triangulated) (x y : Fin (n+1))
    (hx : Laminar.offRings G ds x) :
    (offGraph G tri ds).Reachable x y ↔ Inside G.H (Laminar.offRings G ds) x y := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | nil => exact .stay hx
    | cons a _ ih => exact (Inside.edge a.1 a.2.1 a.2.2).trans (ih a.2.2)
  · clear hx
    intro path
    induction path with
    | stay => exact SimpleGraph.Reachable.refl _
    | edge adj hu hv => exact (show (offGraph G tri ds).Adj _ _ from ⟨adj,hu,hv⟩).reachable
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh

/-- Every label is a vertex number. The connectivity specification applies
to vertices that are off all the rings. -/
structure Labels (G : Rotation n e f) (ds : List (List (Plane.Dart e))) (s : State) where
  root : Fin (n+1) → Fin (n+1)
  atLabel : ∀ x, (s.arrs 603)[x.val]? = some (root x).val
  component : ∀ x y, Laminar.offRings G ds x → Laminar.offRings G ds y →
    (root x = root y ↔ Inside G.H (Laminar.offRings G ds) x y)

theorem Labels.sides (h : Labels G ds s) {base x y : Fin (n+1)}
    (cuts : ∀ i : Laminar.Label ds, Laminar.Cut G base i.val) (apart : Laminar.Apart G ds)
    (hx : Laminar.offRings G ds x) (hy : Laminar.offRings G ds y) :
    h.root x = h.root y ↔ ∀ i : Laminar.Label ds, (cuts i).sides.side x = (cuts i).sides.side y :=
  (h.component x y hx hy).trans (Laminar.erase_rings_iff cuts apart hx hy)

open Classical in
private noncomputable def offFlags (G : Rotation n e f) (ds : List (List (Plane.Dart e)))
    (i : Fin e) : Bool :=
  decide (Laminar.offRings G ds (G.tail (i,false)) ∧ Laminar.offRings G ds (G.tail (i,true)))

private def offTest (r : Reg) : Expr := .op .eq (.read 602 (.reg r)) (.const 0)
private def edgeTest : Expr := .op .mul (offTest 427) (offTest 428)

private theorem membership_word (tables : CycleUnpack.Tables G ds s) (x : Fin (n+1)) :
    ∃ word ≤ ds.length, (s.arrs 602)[x.val]? = some word ∧
      (word = 0 ↔ Laminar.offRings G ds x) := by
  by_cases boundary : ∃ i : Fin ds.length, x ∈ (ds.get i).map G.tail
  · obtain ⟨i,on⟩ := boundary
    refine ⟨i.val+1, i.isLt, (tables.member i x).mpr on, ?_⟩
    have off : ¬ Laminar.offRings G ds x := fun h => h _ (ds.get_mem i) on
    simp [off]
  · have off : Laminar.offRings G ds x := by
      intro l hl hit
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hl
      apply boundary
      refine ⟨⟨i,hi⟩,?_⟩
      change x ∈ ds[i].map G.tail
      rwa [eq]
    exact ⟨0,Nat.zero_le _,tables.outside x (fun i h => boundary ⟨i,h⟩),by simp [off]⟩

open Classical in
private theorem guard_eval (tables : CycleUnpack.Tables G ds s) (i : Fin e)
    {u : State} (source : u.arrs 602 = s.arrs 602) (fitN : n+1 < 2^w)
    (fitRings : ds.length < 2^w) (wide : 1 < 2^w)
    (left : u.regs 427 = (G.tail (i,false)).val) (right : u.regs 428 = (G.tail (i,true)).val) :
    edgeTest.eval w u = some (offFlags G ds i).toNat := by
  have test (r : Reg) (x : Fin (n+1)) (reg : u.regs r = x.val) :
      (offTest r).eval w u = some (decide (Laminar.offRings G ds x)).toNat := by
    obtain ⟨v,lim,read,off⟩ := membership_word tables x
    have loc : (Expr.reg r).eval w u = some x.val := by simp [reg, x.isLt.trans fitN]
    have rd := eval_read loc (show (u.arrs 602)[x.val]? = some v by rw [source]; exact read)
      (lim.trans_lt fitRings)
    have eq := (eval_op (bop := .eq) rd (eval_const (show 0 < 2^w by omega))).trans (binop_eq wide)
    by_cases active : Laminar.offRings G ds x <;> simpa [offTest,off,active] using eq
  have a := test 427 _ left
  have b := test 428 _ right
  unfold edgeTest offFlags
  by_cases hx : Laminar.offRings G ds (G.tail (i,false)) <;>
    by_cases hy : Laminar.offRings G ds (G.tail (i,true)) <;>
    simp only [hx, hy, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false,
      and_true, and_false] at a b ⊢ <;>
    rw [eval_op a b] <;> simp [BinOp.eval, BinOp.raw, wide, show 0 < 2^w by omega]

private def offCSRProgram : Cmd :=
  .seq (filterEdgesBy edgeTest) (.seq kempeParse (packCSR 422 423 424 606))

open Classical in
private theorem off_csr (tri : G.Triangulated) (tables : CycleUnpack.Tables G ds s)
    (ends : Endpoints s G) (order : s.regs 30 = n+1)
    (fit : n+1+2*e+10 < 2^w) (fitRings : ds.length < 2^w) :
    ∃ t time, Exec w offCSRProgram s t time ∧ time ≤ 1000*(n+1) ∧
      CSR (offGraph G tri ds) (t.arrs 606) ∧ Nat.card (offGraph G tri ds).edgeSet ≤ e ∧
      (∀ j, j ≠ 606 → (j < 420 ∨ 424 < j) → t.arrs j = s.arrs j) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧ t.regs 600 = s.regs 600 := by
  let flags := offFlags G ds
  let edges := selectedEdges G flags
  have small : edges.length ≤ e := selectedEdges_le G flags
  have sparse : e ≤ 3*(n+1) := by rw [tri.size_exact]; exact Nat.sub_le _ _
  have simple : IsSimpleEdgeList (offGraph G tri ds) edges := by
    refine selectedEdges_valid tri _ flags (fun _ _ h => h.1) fun i => ?_
    have adj : G.H (G.tail (i,false)) (G.tail (i,true)) := ⟨(i,false),rfl,rfl⟩
    simp [flags, offFlags,offGraph,adj]
  have actual : Nat.card (offGraph G tri ds).edgeSet ≤ e := by
    have left := entries_length (isAdjListFamily_edgeNeighbors (G := offGraph G tri ds) simple)
    rw [packed_entries_length simple] at left
    omega
  obtain ⟨u,ka,scan,scanTime,⟨extra,input⟩,scanArr,scanOrder,scanEdges⟩ :=
    filter_edges_by edgeTest flags fit order ends (by decide)
      (fun i u same => guard_eval tables i (same 602 (by decide)) (by omega) fitRings (by omega))
  have packedFit : n+1+2*edges.length+10 < 2^w := by omega
  obtain ⟨v,kb,parse,parseTime,nv,mv,adj,physical,parseArr,parseOrder,parseEdges⟩ :=
    kempe_parse simple packedFit input
  obtain ⟨t,kc,pack,packTime,_,csr,packArr,packRegs⟩ :=
    ram_pack_csr (out := 606) (by decide) (by decide) (by decide) nv mv adj physical
      (packed_entries_length simple) packedFit
  have p : kb ≤ 23*(n+1)+88*edges.length+27 := parseTime
  have q : kc ≤ 30*(n+1)+40*edges.length+40 := packTime
  have scanCount : u.regs 600 = s.regs 600 := scan.regs_eq_of_not_mem_writtenRegs (by decide)
  have parseCount : v.regs 600 = u.regs 600 := parse.regs_eq_of_not_mem_writtenRegs (by decide)
  refine ⟨t,_,scan.seq (parse.seq pack),by omega,csr,actual,?_ ,
    (packRegs 30 (by decide)).trans (parseOrder.trans scanOrder),
    (packRegs 37 (by decide)).trans (parseEdges.trans scanEdges),
    (packRegs 600 (by decide)).trans (parseCount.trans scanCount)⟩
  intro j out scratch
  have ne (k : Arr) (lo : 420 ≤ k) (hi : k ≤ 424) : j ≠ k := by
    rcases scratch with h | h
    · exact (h.trans_le lo).ne
    · exact (hi.trans_lt h).ne.symm
  exact (packArr j out).trans ((parseArr j (ne 421 (by decide) (by decide))
    (ne 422 (by decide) (by decide)) (ne 423 (by decide) (by decide)) (ne 424 (by decide) (by decide))).trans
      (scanArr j (ne 420 le_rfl (by decide))))

private def labelRegs : ℕ ≃ ℕ where
  toFun r := r ^^^ 1024
  invFun r := r ^^^ 1024
  left_inv r := by change r ^^^ 1024 ^^^ 1024 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  right_inv r := by change r ^^^ 1024 ^^^ 1024 = r; rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

private def labelArrays : Arr ≃ Arr :=
  (Equiv.swap 36 301).trans
    ((Equiv.swap 37 302).trans ((Equiv.swap inArr 606).trans (Equiv.swap 300 603)))

private def labelProgram : Cmd := relocateCmd labelRegs labelArrays Parts.labelComponents

private theorem label_components (tri : G.Triangulated)
    (csr : CSR (offGraph G tri ds) (s.arrs 606))
    (width : wordSize 4 (n+1) ≤ w) (few : Nat.card (offGraph G tri ds).edgeSet ≤ e) :
    ∃ t time, Exec w labelProgram s t time ∧ time ≤ 4500*(n+1) ∧
      Nonempty (Labels G ds t) ∧
      (∀ j, j ≠ 603 → j ∉ scratchArrays → t.arrs j = s.arrs j) ∧
      ∀ j < 1024, t.regs j = s.regs j := by
  let base := relocateState labelRegs.symm labelArrays.symm s
  have input : base.arrs inArr = s.arrs 606 := rfl
  obtain ⟨u,time,run,cost,_,root,labels⟩ := Parts.label_components csr width input
  let t := relocateState labelRegs labelArrays u
  have restored : relocateState labelRegs labelArrays base = s := by
    apply State.ext
    · funext j
      exact congrArg s.regs (labelRegs.apply_symm_apply j)
    · funext j
      exact congrArg s.arrs (labelArrays.apply_symm_apply j)
  have ex := relocate_exec labelRegs labelArrays run
  rw [restored] at ex
  have sparse : e ≤ 3*(n+1) := by rw [tri.size_exact]; exact Nat.sub_le _ _
  refine ⟨t,time,ex,by omega,⟨⟨root,fun x => labels.atLabel x,?_⟩⟩,?_,?_⟩
  · intro x y hx _
    exact (labels.component x y).trans (reachable_off tri x y hx)
  · intro j no scratch
    apply ex.arrs_eq_of_not_mem_writtenArrs
    have writes : labelProgram.writtenArrs ⊆ insert 603 scratchArrays := by decide
    intro h
    exact (Finset.mem_insert.mp (writes h)).elim no scratch
  · intro j low
    apply ex.regs_eq_of_not_mem_writtenRegs
    have writes : ∀ j ∈ labelProgram.writtenRegs, 1024 ≤ j := by decide
    exact fun h => (Nat.not_le_of_lt low) (writes j h)

def componentProgram : Cmd := .seq offCSRProgram labelProgram

theorem ram_ring_components (tri : G.Triangulated) (tables : CycleUnpack.Tables G ds s)
    (order : s.regs 30 = n+1) (ends : Endpoints s G) (width : wordSize 4 (n+1) ≤ w)
    (fitRings : ds.length < 2^w) :
    ∃ t time, Exec w componentProgram s t time ∧ time ≤ 5500*(n+1) ∧
      Nonempty (Labels G ds t) ∧
      (∀ j, j ≠ 603 → j ≠ 606 → (j < 420 ∨ 424 < j) → j ∉ scratchArrays → t.arrs j = s.arrs j) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 ∧ t.regs 600 = s.regs 600 := by
  have sparse : e ≤ 3*(n+1) := by rw [tri.size_exact]; exact Nat.sub_le _ _
  have fit : n+1+2*e+10 < 2^w := by
    have pow : (n+1+2)^4 < 2^w := (pow_lt_two_pow_wordSize (by decide) (n+1)).trans_le
      (Nat.pow_le_pow_right (by decide) width)
    have cube : 9 ≤ (n+1+2)^3 := (show 9 ≤ 3^3 by decide).trans
      (Nat.pow_le_pow_left (show 3 ≤ n+1+2 by omega) 3)
    have grow := Nat.mul_le_mul_right (n+1+2) cube
    rw [show (n+1+2)^4 = (n+1+2)^3*(n+1+2) by rw [Nat.pow_succ]] at pow
    omega
  obtain ⟨u,a,first,ta,csr,few,arrU,oU,eU,cU⟩ := off_csr tri tables ends order fit fitRings
  obtain ⟨t,b,second,tb,labels,arrT,regs⟩ := label_components tri csr width few
  exact ⟨t,_,first.seq second,by omega,labels,
    fun j h₀ h₁ h₂ h₃ => (arrT j h₀ h₃).trans (arrU j h₁ h₂),
    (regs 30 (by decide)).trans oU,(regs 37 (by decide)).trans eU,(regs 600 (by decide)).trans cU⟩

end DFlat.Ram.RingComponents
