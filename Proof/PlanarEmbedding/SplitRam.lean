module

public import PackRows

/-! Word RAM program for splitting an arbitrary valid CSR graph.
All components share one contiguous buffer. No step loops over all
vertices once per component. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {w : ℕ} {a : State}

theorem pack_spec (room : Room w r) (adj : IsAdjListFamily G r)
    (s : RowsState G r R n a) (catalog : Catalog R r n a) :
    ∃ z k, Exec w packProgram a z k ∧ k ≤ 110*n+81*(entries r).length+10 ∧
      Layout G r R z ∧ ∀ v, Written R r v z := by
  have hw := room.large
  let I := fun i (z : State) => Layout G r R z ∧ z.regs 90 = i ∧
    ∀ v : Fin n, v.val < i → Written R r v z
  let fee := fun j => if h : j < n then 80*(r ⟨j,h⟩).length+90 else 0
  have loop := Triple.forUp_sum I n fee (hi := header) (r_i := 90) (body := writeVertex)
    (show 1 < 2^w by omega) (by omega) (fun _ _ _ h => ⟨h.2.1,readN room h.1.state.input⟩)
  have step : ∀ j < n,
      ⦃I j⦄[w] writeVertex ⦃fun u => I (j+1) (u.setReg 90 (j+1)) ∧ u.regs 90 = j⦄ ≤
        fun _ => fee j := by
    rintro j hj u ⟨s,reg,ok⟩
    obtain ⟨v,k,run,tm,next,atJ,p,q,cell⟩ := vertex_spec room s adj (v := ⟨j,hj⟩) reg
    refine ⟨_,_,run,by simpa [fee,hj] using tm,⟨next.set (by decide),rfl,?_⟩,atJ⟩
    intro b hb
    by_cases e : b.val = j
    · have eq : b = ⟨j,hj⟩ := Fin.ext e
      subst b
      exact ⟨cell.inverseWord,cell.csr⟩
    have old := ok b (by omega)
    exact ⟨p _ old.inverseWord,q.placed old.csr⟩
  let y := a.setArr 310 (List.replicate n 0)
  let z := y.setArr 311 (List.replicate (start R r n) 0)
  have alloc1 := Exec.alloc (a := 310) (readN room s.input)
  have bound := start_bound R r (Nat.le_refl _)
  have alloc2 := Exec.alloc (a := 311) (show (Expr.reg 93).eval w y = some (start R r n) by
    simp [y,catalog.dest,show start R r n < 2^w by omega])
  have init : Layout G r R z := by
    have keep (i : ℕ) (h : i < 310) : z.arrs i = a.arrs i :=
      (State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_trans h (by decide : 310 < 311)))).trans
        (State.setArr_arrs_ne _ _ (Nat.ne_of_lt h))
    refine ⟨s.equal (fun _ h => keep _ (by omega)),
      ⟨catalog.num,catalog.pos,catalog.dest,?_,?_⟩,by simp [z,y,inverse_size],by simp [z,packed_size]⟩
    · intro i lo hi;rw [keep i (by omega)];exact catalog.sizes i lo hi
    · rw [keep 305 (by decide),keep 306 (by decide),keep 307 (by decide),keep 308 (by decide),
        keep 309 (by decide)]
      exact catalog.atKey
  obtain ⟨t,cost,go,tm,out,_,all⟩ := loop step (z.setReg 90 0)
    ⟨init.set (by decide),rfl,by simp⟩
  refine ⟨_,_,alloc1.seq (alloc2.seq ((exec_setc (by omega)).seq go)),?_,out,fun v => all v v.isLt⟩
  have total : ∑ j ∈ Finset.range n, fee j = 80*(entries r).length + 90*n := by
    rw [Finset.sum_range,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn]
    simp [fee,Finset.sum_add_distrib,Nat.mul_comm]
    rw [← Finset.sum_mul,Nat.mul_comm]
  simp only [header,Expr.cost_read,Expr.cost_reg,Expr.cost_const,Finset.sum_add_distrib,
    total,Finset.sum_const,Finset.card_range,smul_eq_mul] at tm ⊢
  omega

def splitProgram := Cmd.seq labelComponents (.seq countProgram (.seq catalogProgram packProgram))

theorem split_spec {x : List ℕ} (h : CSR G x) (width : wordSize 6 n ≤ w)
    (input : a.arrs inArr = x) :
    ∃ z k, Exec w splitProgram a z k ∧ k ≤ 1200 * (Nat.card G.edgeSet+n+1) ∧
      ∃ R r, IsAdjListFamily G r ∧ encode r = x ∧
        Layout G r R z ∧ ∀ v, Written R r v z := by
  obtain ⟨t,k,cc,tm,keep,R,lab⟩ :=
    label_components h (Nat.le_trans (wordSize_mono_left (by decide : 4 ≤ 6) n) width) input
  obtain ⟨r,valid,rfl⟩ := h
  have room : Room w r := by
    have big := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 6) n)
      (Nat.pow_le_pow_right (by decide) width)
    have sq := entries_bound valid
    have atLeast : 16 ≤ (n+2)^4 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 4
    have lim : 16*((n+2)*(n+2)) ≤ (n+2)^6 := by
      rw [← Nat.pow_two,show 6 = 4+2 from rfl,Nat.pow_add]
      exact Nat.mul_le_mul_right _ atLeast
    rw [Nat.add_mul n 2,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2] at lim
    exact ⟨by omega⟩
  obtain ⟨u,j,cnt,limit,rs⟩ := count_spec room lab keep
  obtain ⟨y,l,cat,sz,rt,maps⟩ := catalog_spec room rs
  obtain ⟨z,time,pack,cost,layout,stored⟩ := pack_spec room valid rt maps
  rw [entries_length valid] at cost
  exact ⟨_,_,cc.seq (cnt.seq (cat.seq pack)),by omega,R,r,valid,rfl,layout,stored⟩

end DFlat.Ram.Parts
