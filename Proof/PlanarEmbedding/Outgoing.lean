module

public import SignedRow
import GraphMinor.Compute.PlanarityRamWord

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)}

def sizeN : Expr := .len Field.depth.array
def sizeM : Expr := .len Field.tail.array

def buildAll : Cmd :=
  .seq (.alloc 210 sizeM) (.seq (.alloc 211 sizeM) (.seq (.alloc 212 sizeN)
    (.seq (.assign 84 (.const 0)) (forUp 84 sizeN buildRow))))

def Done (s : Search) (sign : Arc n → Color) (v : ℕ) (u : State) : Prop :=
  (u.arrs 212)[v]? = some (ptr (orderedIds n s sign v)) ∧
    Chain (orderedIds n s sign v) (u.arrs 211)

structure SignedRows (M : ℕ) (s : Search) (sign : Arc n → Color) (m u : State) : Prop where
  mem : lowMem u m
  buffers : Buffers n M u
  ready : ∀ v < n, Done s sign v u
  keepRegs : ∀ j : ℕ, j < 80 → u.regs j = m.regs j

theorem Prepared.N (h : Prepared M s sign m) : (m.arrs Field.depth.array).length = n :=
  h.search.2.2.2.2.2.1.1

theorem Prepared.Msize (h : Prepared M s sign m) : (m.arrs Field.tail.array).length = M :=
  h.search.2.2.2.2.2.2.2.2.1.1

theorem Prepared.bound (h : Prepared M s sign m) : s.edges.size ≤ M := by
  simpa using h.search.2.2.2.2.2.2.2.2.1.2.1

theorem total_ids (n : ℕ) (s : Search) :
    ∑ v ∈ Finset.range n, (ids n s v).length ≤ s.edges.size := by
  obtain ⟨sz,le,_⟩ := bucketOrder_facts n s.edges
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  apply Nat.le_trans _ le
  exact sum_le_arraySum _ _ _ List.nodup_range (fun v h => sz.symm ▸ List.mem_range.mp h)

theorem separate (bk : Buckets (s.forest n) G (outgoingRows n s))
    {v z : ℕ} (hv : v < n) (hz : z < n) (i : ℕ) (a : i ∈ ids n s v) (b : i ∈ ids n s z) :
    v = z := by
  have x := ((bk ⟨v,hv⟩).2.1 (arcOfIdx n s i)).mp (List.mem_map_of_mem a)
  have y := ((bk ⟨z,hz⟩).2.1 (arcOfIdx n s i)).mp (List.mem_map_of_mem b)
  exact congrArg Fin.val (x.1.symm.trans y.1)

theorem buildAll_spec (h : Prepared M s sign m) (hw : n+M+1 < 2^w)
    (bk : Buckets (s.forest n) G (outgoingRows n s)) :
    ∃ u t, Exec w buildAll m u t ∧ t ≤ 65*M+28*n+8 ∧ SignedRows M s sign m u := by
  let I (i : ℕ) (u : State) := lowMem u m ∧ Buffers n M u ∧ u.regs 84 = i ∧
    ∀ v < i, Done s sign v u
  let time := fun v => 63*(ids n s v).length+20
  have count (u : State) (mem : lowMem u m) : sizeN.eval w u = some n := by
    rw [sizeN,Expr.eval,mem _ (by decide),h.N]
    exact checkWord_of_lt (by omega)
  have len (u : State) (mem : lowMem u m) : sizeM.eval w u = some M := by
    rw [sizeM,Expr.eval,mem _ (by decide),h.Msize]
    exact checkWord_of_lt (by omega)
  have loop := Triple.forUp_sum I n time (r_i := 84) (hi := sizeN) (body := buildRow)
    (show 1 < 2^w by omega) (show n < 2^w by omega)
    (fun _ _ u p => ⟨p.2.2.1,count u p.1⟩)
  have step : ∀ i < n,
      ⦃I i⦄[w] buildRow ⦃fun u => I (i+1) (u.setReg 84 (i+1)) ∧ u.regs 84 = i⦄ ≤ fun _ => time i := by
    intro i hi u p
    obtain ⟨mem,cap,hreg,doneUpTo⟩ := p
    have nd : (ids n s i).Nodup := List.Nodup.of_map _ (bk ⟨i,hi⟩).1
    obtain ⟨v,k,run,tm,mem',reg',cap',head,chain,keep⟩ :=
      buildRow_spec h hw i hi nd u mem hreg cap
    refine ⟨_,_,run,tm,⟨mem',⟨cap'.temp,cap'.table,cap'.head⟩,rfl,?_⟩,reg'⟩
    intro j hj
    by_cases eq : j=i
    · subst j
      exact ⟨by simp only [State.setReg_arrs,head,List.getElem?_set_self (show i < (u.arrs 212).length
              by rw [cap.head];exact hi)],chain⟩
    · obtain ⟨hv,old⟩ := doneUpTo j (by omega)
      refine ⟨?_,old.copy ?_⟩
      · rw [State.setReg_arrs,head,List.getElem?_set_ne (Ne.symm eq)]
        exact hv
      · intro x mx
        exact keep x (fun t => eq (separate bk (by omega : j < n) hi x
          ((row_perm n s sign j).mem_iff.mp mx) t))
  let a := m.setArr 210 (List.replicate M 0)
  let b := a.setArr 211 (List.replicate M 0)
  let c := b.setArr 212 (List.replicate n 0)
  have ma : lowMem a m := by
    intro i hi
    exact State.setArr_arrs_ne _ _ (Nat.ne_of_lt hi)
  have mb : lowMem b m := by
    intro i hi
    exact (State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hi (by decide : 210 < 211)))).trans (ma i hi)
  have mc : lowMem c m := by
    intro i hi
    exact (State.setArr_arrs_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hi (by decide : 210 < 212)))).trans (mb i hi)
  have aa := Exec.alloc (a := 210) (len m (fun _ _ => rfl))
  have ab := Exec.alloc (a := 211) (len a ma)
  have ac := Exec.alloc (a := 212) (count b mb)
  have zero := exec_setc (s := c) (dst := 84) (show 0 < 2^w by omega)
  have init : I 0 (c.setReg 84 0) :=
    ⟨mc,by constructor <;> simp [a,b,c],rfl,by simp⟩
  obtain ⟨u,t,run,tm,q⟩ := loop step _ init
  have alloc := aa.seq (ab.seq (ac.seq (zero.seq run)))
  have keep (j : ℕ) (hj : j < 80) : u.regs j = m.regs j := by
    apply alloc.regs_eq_of_not_mem_writtenRegs
    have sub : buildAll.writtenRegs ⊆ {80,81,82,83,84} := by decide +kernel
    intro h
    have t := sub h
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl|rfl|rfl|rfl <;> contradiction
  refine ⟨_,_,alloc,?_,q.1,q.2.1,q.2.2.2,keep⟩
  have := Nat.le_trans (total_ids n s) h.bound
  simp only [sizeM,sizeN,Expr.cost_len,time,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,smul_eq_mul,← Finset.mul_sum] at tm ⊢
  omega

def orderedProgram : Cmd := .seq recoverProgram buildAll

theorem orderedProgram_spec {x : List ℕ} (h : CSR G x) (plane : Planar G)
    (w : ℕ) (hw : wordSize 42 n ≤ w) (a : State) (input : a.arrs inArr = x) :
    ∃ t steps, Exec w orderedProgram a t steps ∧ steps ≤ 14500*(n+1) ∧
      ∃ (search : Search) (color sign : Coloring n) (base : State) (cfg : Routing n),
        depthFirstSearch (List.ofFn (rowView n x)).toArray = some search ∧
        Signed G (search.forest n) color ∧ MaxSigns (search.forest n) G color sign ∧
        Prepared (2*Nat.card G.edgeSet) search sign base ∧
        SignedRows (2*Nat.card G.edgeSet) search sign base t ∧
        (∀ v : Fin n, cfg.selected (search.forest n) G color v =
          (orderedIds n search sign v.val).map (arcOfIdx n search)) ∧
        let T := search.forest n
        let order := @traceOrder n cfg T G color
        ValidContourOrder T G order ∧ IsPortWord T G (contourWord T order) ∧
        Nonalternating (contourWord T order) := by
  obtain ⟨t,k,ex,tm,search,color,sigma,eq,good,high,prep,bk⟩ := prepared h plane w hw a input
  have sparse := planar_sparse plane
  have small : n+2*Nat.card G.edgeSet+1 < 2^w := by
    have := Nat.le_trans (wordSize_mono_left (by decide : 10 ≤ 42) n) hw
    have := linear_word_bound 8 n w this
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  obtain ⟨u,dt,run,time,rs⟩ := buildAll_spec prep small bk
  obtain ⟨cfg,p,valid,word,na⟩ := valid_bySide high bk good.1 good.2.1 good.2.2.1
  exact ⟨u,_,ex.seq run,by omega,search,color,sigma,t,cfg,eq,good,high,prep,rs,
    fun v => by rw [p,row_decode],valid,word,na⟩

end DFlat.Ram.Flex
