module

public import RamEmbedding

/-! Fixed program splitting an unembedded CSR input into the buffers of
the LR algorithm. All allocations, bounds and reads are charged through
GraphMinor.Compute.Exec. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor.Compute

def slice (dst : Arr) (start len : Expr) : Cmd :=
  .seq (.alloc dst len) (.seq (.assign 29 (.const 0))
    (forUp 29 len (.write dst (.reg 29) (.read inArr (.op .add (.reg 29) start)))))

theorem slice_spec {w : ℕ} {input out : List ℕ} {dst : Arr}
    {start len : Expr} {base : ℕ}
    (different : dst ≠ inArr)
    (fits : input.length < 2^w) (large : 1 < 2^w)
    (words : ∀ a ∈ input, a < 2^w)
    (startBound : start.cost ≤ 6) (lenBound : len.cost ≤ 6)
    (hs : ∀ s : State, s.arrs inArr = input → start.eval w s = some base)
    (hn : ∀ s : State, s.arrs inArr = input → len.eval w s = some out.length)
    (room : out.length ≤ input.length)
    (read : ∀ i (hi : i < out.length), input[i+base]? = some out[i]) :
    ⦃fun s => s.arrs inArr = input⦄[w] slice dst start len
    ⦃fun s => s.arrs inArr = input ∧ s.arrs dst = out⦄ ≤ fun _ => 30*out.length+20 := by
  let I (i : ℕ) (s : State) :=
    s.regs 29 = i ∧ s.arrs inArr = input ∧ (s.arrs dst).length = out.length ∧
    ∀ j < i, ∀ (hj : j < (s.arrs dst).length), ∀ (hk : j < out.length), (s.arrs dst)[j] = out[j]
  have alloc : ⦃fun s => s.arrs inArr = input⦄[w] .alloc dst len
      ⦃fun s => s.arrs inArr = input ∧ (s.arrs dst).length = out.length⦄ ≤
      fun _ => 6 + out.length := by
    apply Triple.alloc
    intro s h
    exact ⟨_,hn s h,⟨by simp [h,different.symm],by simp⟩,by omega⟩
  have init : ⦃fun s => s.arrs inArr = input ∧ (s.arrs dst).length = out.length⦄[w]
      .assign 29 (.const 0) ⦃I 0⦄ ≤ fun _ => 2 := by
    apply Triple.assign
    intro s h
    exact ⟨0,checkWord_of_lt (by omega),⟨rfl,h.1,h.2,by simp⟩,by simp⟩
  have body : ∀ i < out.length, ⦃I i⦄[w]
      .write dst (.reg 29) (.read inArr (.op .add (.reg 29) start))
      ⦃fun s => I (i+1) (s.setReg 29 (i+1)) ∧ s.regs 29 = i⦄ ≤ fun _ => 11 := by
    intro i hi
    apply Triple.write
    intro s h
    obtain ⟨reg,hx,sz,prev⟩ := h
    have read_eq := read i hi
    have ix : i+base < input.length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at read_eq
      contradiction
    have val : input[i+base] = out[i] := Option.some.inj
      ((List.getElem?_eq_getElem ix).symm.trans read_eq)
    have wi := words _ (List.getElem_mem ix)
    have hr : (Expr.reg 29).eval w s = some i := by simp [checkWord,reg,show i < 2^w by omega]
    have atIndex : (Expr.op .add (.reg 29) start).eval w s = some (i+base) := by
      rw [Expr.eval,hr,hs s hx]
      exact checkWord_of_lt (by omega)
    have source : (Expr.read inArr (.op .add (.reg 29) start)).eval w s = some out[i] := by
      rw [Expr.eval,atIndex]
      simp only [hx,dite_eq_left ix,val]
      exact checkWord_of_lt (val ▸ wi)
    refine ⟨i,out[i],hr,source,by omega,?_,by simp; omega⟩
    refine ⟨⟨by simp,by simp [hx,different.symm],by simp [sz],?_⟩,by simp [reg]⟩
    intro j hj hj₁ hj₂
    simp only [State.setReg_arrs,State.writeArr_arrs_self] at hj₁ ⊢
    by_cases h : j=i
    · subst j
      exact List.getElem_set_self hj₁
    · rw [List.getElem_set_ne (by omega)]
      exact prev j (by omega) (by omega) hj₂
  have loop := Triple.forUp_const I out.length 11 (hi := len) large (by omega)
    (fun _ _ s h => ⟨h.1,hn s h.2.1⟩) body
  refine (alloc.seq_const₂ (init.seq_const₂ loop)).conseq (fun _ h => h) ?_ ?_
  · intro s h
    exact ⟨h.2.1,List.ext_getElem h.2.2.1 (fun j hj hk => h.2.2.2 j hk hj hk)⟩
  · intro _ _
    have := Nat.mul_le_mul_left out.length (show len.cost + 6 + 11 ≤ 23 by omega)
    omega

def header : Expr := .read inArr (.const 0)
def baseIndex : Expr := .op .add header (.const 3)
def tailCount : Expr := .op .sub (.len inArr) baseIndex

def unpack : Cmd :=
  .seq (slice 30 (.const 2) header)
    (.seq (slice 31 (.const 3) header)
      (.seq (slice 32 baseIndex tailCount) (.assign 30 header)))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Rows n} {w : ℕ}

theorem unpack_spec (h : IsAdjListFamily G r) (hw : wordSize 2 n ≤ w)
    (s : State) (hs : s.arrs inArr = encode r) :
    ∃ s' t, Exec w unpack s s' t ∧ t ≤ 30 * (n+n+(entries r).length) + 63 ∧
      s'.arrs inArr = encode r ∧
      s'.arrs 30 = List.ofFn (fun i : Fin n => offset r i.val) ∧
      s'.arrs 31 = List.ofFn (fun i : Fin n => offset r (i.val+1)) ∧
      s'.arrs 32 = entries r ∧ s'.regs 30 = n := by
  have valid : CSR G (encode r) := ⟨r,h,rfl⟩
  obtain ⟨fits,words⟩ := valid.fits hw
  have size : (encode r).length = n+3+(entries r).length := by
    rw [valid.length,entries_length h]
  have large : 1 < 2^w := by omega
  have first (s : State) (e : s.arrs inArr = encode r) : header.eval w s = some n := by
    simp [header,Expr.eval,checkWord,e,encode,show 0 < 2^w by omega,show n < 2^w by omega]
  have third (s : State) (e : s.arrs inArr = encode r) : baseIndex.eval w s = some (n+3) := by
    rw [baseIndex,Expr.eval,first s e,Expr.eval,checkWord_of_lt (show 3 < 2^w by omega)]
    exact checkWord_of_lt (by omega)
  have last (s : State) (e : s.arrs inArr = encode r) :
      tailCount.eval w s = some (entries r).length := by
    rw [tailCount,Expr.eval,third s e,Expr.eval,e,checkWord_of_lt fits]
    change checkWord w ((encode r).length - (n+3)) = _
    rw [size,Nat.add_sub_cancel_left]
    exact checkWord_of_lt (by omega)
  let starts := List.ofFn (fun i : Fin n => offset r i.val)
  let stops := List.ofFn (fun i : Fin n => offset r (i.val+1))
  have la : starts.length = n := List.length_ofFn
  have lb : stops.length = n := List.length_ofFn
  have a := slice_spec (dst := 30) (out := starts) (start := .const 2) (len := header)
    (base := 2) (by decide) fits large words (by decide) (by decide)
    (fun _ _ => checkWord_of_lt (by omega)) (fun u h => by rw [la]; exact first u h)
    (by omega) (by
      intro i hi
      rw [offset_read _ _ (by omega)]
      exact (congrArg some (List.getElem_ofFn (f := fun i : Fin n => offset r i.val) hi)).symm)
  have b := slice_spec (dst := 31) (out := stops) (start := .const 3) (len := header)
    (base := 3) (by decide) fits large words (by decide) (by decide)
    (fun _ _ => checkWord_of_lt (by omega)) (fun u h => by rw [lb]; exact first u h)
    (by omega) (by
      intro i hi
      rw [show i+3 = i+1+2 from rfl,offset_read _ _ (by omega)]
      exact (congrArg some (List.getElem_ofFn (f := fun i : Fin n => offset r (i.val+1)) hi)).symm)
  have d := slice_spec (dst := 32) (out := entries r) (by decide) fits large words
    (by decide) (by decide) third last (by omega) (by
      intro i hi
      have e := congrArg (fun l => l[i]?) (entries_read r)
      simpa only [List.getElem?_drop,Nat.add_comm (n+3) i,List.getElem?_eq_getElem hi] using e)
  obtain ⟨s₁,t₁,ex₁,tm₁,inp₁,arr₁⟩ := a s hs
  obtain ⟨s₂,t₂,ex₂,tm₂,inp₂,arr₂⟩ := b s₁ inp₁
  obtain ⟨s₃,t₃,ex₃,tm₃,inp₃,arr₃⟩ := d s₂ inp₂
  have eq₁ := ex₂.arrs_eq_of_not_mem_writtenArrs (a := 30) (by decide)
  have eq₂ := ex₃.arrs_eq_of_not_mem_writtenArrs (a := 30) (by decide)
  have eq₃ := ex₃.arrs_eq_of_not_mem_writtenArrs (a := 31) (by decide)
  refine ⟨_,_,ex₁.seq (ex₂.seq (ex₃.seq (Exec.assign (r := 30) (first s₃ inp₃)))),?_,
    inp₃,eq₂.trans (eq₁.trans arr₁),eq₃.trans arr₂,arr₃,by simp⟩
  have : header.cost = 2 := rfl
  change t₁ ≤ 30*starts.length+20 at tm₁
  change t₂ ≤ 30*stops.length+20 at tm₂
  change t₃ ≤ 30*(entries r).length+20 at tm₃
  omega

/-- LR accepts every plane graph starting with just the single CSR input
array in an otherwise arbitrary initial machine state. -/
theorem csr_lr_ram :
    ∃ (P : Cmd) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : List ℕ), Planar G → CSR G x →
        ∀ w, wordSize k n ≤ w → ∀ s : State, s.arrs inArr = x →
          ∃ s' t, Exec w P s s' t ∧ t ≤ C * (n+1) ∧ s'.arrs inArr = x ∧ s'.regs 35 = 1 := by
  obtain ⟨P,C,k,hC,hk,run⟩ := planar_lr_ram
  refine ⟨.seq unpack P,240+C,2+k,by omega,by omega,?_⟩
  rintro n G x p ⟨r,h,rfl⟩ w hw s hs
  rw [wordSize,Nat.add_mul] at hw
  have w₂ : wordSize 2 n ≤ w := by unfold wordSize; omega
  have wk : wordSize k n ≤ w := by unfold wordSize; omega
  obtain ⟨s₁,t₁,ex₁,tm₁,e,a,b,d,count⟩ := unpack_spec h w₂ s hs
  obtain ⟨s₂,t₂,ex₂,tm₂,keep,res⟩ := run n G r h p w wk s₁ a b d count
  refine ⟨_,_,ex₁.seq ex₂,?_,(keep inArr (by decide)).trans e,res⟩
  have := planar_sparse p
  rw [entries_length h] at tm₁
  rw [Nat.add_mul]
  omega

/-- Uniform decision version, also covering nonplanar inputs. All the
vertices and both copies of every edge are charged in the time bound.
The word width still depends on n only. -/
theorem decide_planarity :
    ∃ (P : Cmd) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : List ℕ), CSR G x →
        ∀ w, wordSize k n ≤ w → ∀ s : State, s.arrs inArr = x →
          ∃ s' t, Exec w P s s' t ∧ t ≤ C * (Nat.card G.edgeSet+n+1) ∧
            s'.arrs inArr = x ∧ (s'.regs 35 = 1 ↔ Planar G) ∧
            (s'.regs 35 = 0 ↔ ¬Planar G) := by
  classical
  obtain ⟨P,C,k,hC,hk,run⟩ := lrPlanarityRamStatement_proved
  refine ⟨.seq unpack P,63+C,2+2*k,by omega,by omega,?_⟩
  rintro n G x ⟨r,h,rfl⟩ w hw s hs
  rw [wordSize,Nat.add_mul] at hw
  have w₂ : wordSize 2 n ≤ w := by unfold wordSize; omega
  obtain ⟨s₁,t₁,ex₁,tm₁,e,a,b,d,count⟩ := unpack_spec h w₂ s hs
  have size := entries_bound h
  have m : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [G.edgeFinset_card,Nat.card_eq_fintype_card]
  have wk : wordSize k (G.edgeFinset.card+n+1) ≤ w := by
    have q := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n+2)
    have bound : G.edgeFinset.card+n+1+2 < (n+2)^2 := by
      rw [entries_length h] at size
      rw [m,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2]
      omega
    have log : Nat.log 2 (G.edgeFinset.card+n+1+2) < (Nat.log 2 (n+2)+1)*2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [pow_mul]
      exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_left q.le _)
    have lim := Nat.mul_le_mul_left k (show Nat.log 2 (G.edgeFinset.card+n+1+2)+1 ≤
        2*(Nat.log 2 (n+2)+1) by omega)
    rw [Nat.mul_comm 2 k,Nat.mul_assoc k] at hw
    unfold wordSize
    omega
  have len : (s₁.arrs 32).length < 2^w := by
    rw [d]
    have wide := sq_lt_two_pow_wordSize (n := n) (c := 2) (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_trans size (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.lt_of_lt_of_le wide (Nat.pow_le_pow_right (by decide) w₂))
  obtain ⟨s₂,t₂,ex₂,tm₂,_,keep,res⟩ := run n G r w wk s₁ (split_arrays h a b d) len count
  refine ⟨_,_,ex₁.seq ex₂,?_,(keep inArr (by decide)).trans e,?_⟩
  · rw [entries_length h] at tm₁
    rw [m] at tm₂
    rw [Nat.add_mul]
    omega
  · rw [res,← lr_iff h]
    cases GraphMinor.LRPlanarity.lrTest r <;> simp

end DFlat.Ram
