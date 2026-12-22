import RamKempeCsr
import DFlat.Cycles.FiveProbe

/-! A simple quotient of a filled cell, with its outer apex inactive.
The edge list used for a component search is taken from this quotient. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute Plane Plane.Rotation Physical Physical.KempeGraph Outside
variable {n e f w : Nat} {R : Rotation n e f} {s : State}

def graph (R : Rotation n e f) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Color) (t : Fin 3) : SimpleGraph (Fin (n+1)) where
  Adj x y := activeAdj R active x y ∧ Simultaneous.swap t (paint x) = paint y
  symm := ⟨fun x y ⟨⟨⟨a,hx,hy⟩,h₀,h₁⟩,sw⟩ =>
    ⟨⟨⟨rev a,hy,by rwa [rev_rev]⟩,h₁,h₀⟩,
      by rw [← sw,Simultaneous.involution]⟩⟩
  loopless := ⟨fun x h => Simultaneous.fixed_free t (paint x) h.2⟩

private def ends (i : Fin e) := (R.tail (i,false), R.tail (i,true))

private def selected (active : Fin (n+1) → Bool) (paint : Fin (n+1) → Color)
    (p : Fin 3) (i : Fin e) : Bool :=
  let xy := ends (R:=R) i
  active xy.1 && active xy.2 && decide (Simultaneous.swap p (paint xy.1) = paint xy.2)

theorem edges_valid (simple : R.Simple) (active : Fin (n+1) → Bool)
    (paint : Fin (n+1) → Color) (p : Fin 3) :
    IsSimpleEdgeList (graph R active paint p) (kempeEdges R active paint p) := by
  let keep := selected (R:=R) active paint p
  let L := survivors keep
  have eq : kempeEdges R active paint p = L.map (ends (R:=R)) := rfl
  have allowed i : keep i = true ↔ (graph R active paint p).Adj (ends (R:=R) i).1 (ends (R:=R) i).2 := by
    have h : R.H (ends (R:=R) i).1 (ends (R:=R) i).2 := ⟨(i,false),rfl,rfl⟩
    simp [keep,selected,graph,activeAdj,h,and_assoc]
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [List.getElem_map]
    exact simple.noLoop (L[a]'(by simpa using ha),false)
  · intro a b ab hb
    rw [List.getElem_map,List.getElem_map]
    let i := L[a]'(by simp at hb; omega)
    let j := L[b]'(by simpa using hb)
    intro same
    have ij : i = j := by
      rcases same with ⟨x,y⟩|⟨x,y⟩
      · exact congrArg Prod.fst (simple.unique (i,false) (j,false) x y)
      · exact congrArg Prod.fst (simple.unique (i,false) (j,true) x y)
    have nd : L.Nodup := (List.nodup_finRange _).filter _
    exact ab.ne (nd.getElem_inj_iff.mp ij)
  · intro x y
    constructor
    · intro adj
      obtain ⟨⟨i,b⟩,hx,hy⟩ := adj.1.1
      have keepI : keep i = true := (allowed i).mpr (by
        cases b
        · change R.tail (i,true) = y at hy
          change (graph R active paint p).Adj (R.tail (i,false)) (R.tail (i,true))
          rwa [hx,hy]
        · change R.tail (i,false) = y at hy
          change (graph R active paint p).Adj (R.tail (i,false)) (R.tail (i,true))
          rw [hy,hx]
          exact adj.symm)
      have mem : ends (R:=R) i ∈ L.map (ends (R:=R)) :=
        List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,keepI⟩,rfl⟩
      obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp mem
      refine ⟨j,hj,?_⟩
      rw [atJ]
      cases b
      · exact .inl ⟨hx,hy⟩
      · exact .inr ⟨hy,hx⟩
    · rintro ⟨j,hj,order⟩
      let i := L[j]'(by simpa using hj)
      have mem : i ∈ L := List.getElem_mem _
      have adj := (allowed i).mp (List.mem_filter.mp mem).2
      rw [List.getElem_map] at order
      rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact adj
      · exact adj.symm

def csr (p : Fin 3) : Cmd :=
  .seq (filterEdges p) (.seq kempeParse (packCSR 422 423 424 410))

theorem ram_csr (simple : R.Simple) (p : Fin 3) (sparse : e ≤ 3*(n+1))
    (fit : n+1+2*e+10 < 2^w) (size : s.regs 30 = n+1) (ends : Endpoints s R)
    {active : Fin (n+1) → Bool} {paint : Fin (n+1) → Color} (stored : PaintAt s active paint) :
    ∃ t time, Exec w (csr p) s t time ∧ time ≤ 1000*(n+1) ∧
      CSR (graph R active paint p) (t.arrs 410) ∧
      (∀ a : Arr, a ≠ 410 → (a < 420 ∨ 424 < a) → t.arrs a = s.arrs a) ∧
      t.regs 30 = s.regs 30 ∧ t.regs 37 = s.regs 37 := by
  let edges := kempeEdges R active paint p
  have small : edges.length ≤ e := kempeEdges_le R active paint p
  have data := edges_valid simple active paint p
  obtain ⟨u,first,scan,scanTime,⟨extra,input⟩,scanFrame,sizeU,edgesU⟩ := filter_edges p fit size ends stored
  have packedFit : n+1+2*edges.length+10 < 2^w := by omega
  obtain ⟨v,second,parse,parseTime,nv,mv,adj,physical,parseFrame,sizeV,edgesV⟩ :=
    kempe_parse data packedFit input
  obtain ⟨t,third,pack,packTime,_,packed,packFrame,packRegs⟩ :=
    ram_pack_csr (by decide : 422 ≠ 410) (by decide : 423 ≠ 410) (by decide : 424 ≠ 410)
      nv mv adj physical (packed_entries_length data) packedFit
  refine ⟨t,_,scan.seq (parse.seq pack),?_,packed,?_,?_,?_⟩
  · have p : second ≤ 23*(n+1)+88*edges.length+27 := parseTime
    have q : third ≤ 30*(n+1)+40*edges.length+40 := packTime
    omega
  · intro a other scratch
    have ne (j : Arr) (lo : 420 ≤ j) (hi : j ≤ 424) : a ≠ j :=
      scratch.elim (fun h => (h.trans_le lo).ne) (fun h => (hi.trans_lt h).ne.symm)
    exact (packFrame a other).trans ((parseFrame a (ne 421 (by decide) (by decide))
       (ne 422 (by decide) (by decide)) (ne 423 (by decide) (by decide))
       (ne 424 (by decide) (by decide))).trans (scanFrame a (ne 420 (by decide) (by decide))))
  · exact (packRegs 30 (.inl (by decide))).trans (sizeV.trans sizeU)
  · exact (packRegs 37 (.inl (by decide))).trans (edgesV.trans edgesU)

end DFlat.Ram.Disk
