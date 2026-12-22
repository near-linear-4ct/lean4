module

public import SideRead

/-! Rotate the unsigned outgoing edge lists in the LR result into signed
order by three linear scans. Linked lists use pointer 0 as the null
pointer, and i+1 as the address of edge record i. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo

def ptr (l : List ℕ) := (l.head?.map (·+1)).getD 0

def Chain (l : List ℕ) (a : List ℕ) : Prop :=
  ∀ i tail, (i::tail).IsSuffix l → a[i]? = some (ptr tail)

private theorem suffix_empty {i : ℕ} {l : List ℕ} (h : (i::l).IsSuffix []) : False := by
  have := h.length_le
  simp at this

@[simp] theorem emptyChain (a) : Chain [] a :=
  fun _ _ h => False.elim (suffix_empty h)

theorem Chain.cons {i : ℕ} {l a : List ℕ} (h : Chain l a) (lt : i < a.length)
    (fresh : i ∉ l) : Chain (i::l) (a.set i (ptr l)) := by
  intro j tail p
  obtain ⟨b,eq⟩ := p
  cases b with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    rw [List.getElem?_set_self lt]
  | cons x xs =>
    obtain ⟨rfl,sub⟩ := List.cons.inj eq
    have q : (j::tail).IsSuffix l := ⟨xs,sub⟩
    have ne : x ≠ j := fun e => fresh (e.symm ▸ q.subset (.head _))
    rw [List.getElem?_set_ne ne]
    exact h _ _ q

theorem Chain.tail {i : ℕ} {l a : List ℕ} (h : Chain (i::l) a) : Chain l a :=
  fun _ _ p => h _ _ (p.trans ⟨[i],rfl⟩)

theorem Chain.copy {l a b : List ℕ} (h : Chain l a) (eq : ∀ i ∈ l, b[i]? = a[i]?) :
    Chain l b := by
  intro i tail m
  rw [eq i (m.subset (.head _))]
  exact h _ _ m

theorem ptr_bound {l : List ℕ} {k : ℕ} (h : ∀ i ∈ l, i < k) : ptr l ≤ k := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons i l => exact h _ (.head _)

theorem fromOutgoing {s : State} {i : ℕ} {l : List ℕ} (h : OutgoingChain s i l) :
    i = ptr l ∧ Chain l (s.arrs Field.outgoingNext.array) := by
  induction h with
  | nil => exact ⟨rfl,emptyChain _⟩
  | cons next _ ih =>
    refine ⟨rfl,?_⟩
    intro j tail p
    obtain ⟨b,eq⟩ := p
    cases b with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ih.1 ▸ next
    | cons x xs => exact ih.2 _ _ ⟨xs,(List.cons.inj eq).2⟩

inductive Mode where
  | all
  | left
  | right

def Mode.keep (mode : Mode) (c : Color) : Bool :=
  match mode with
  | .all => true
  | .left => decide (c = .left)
  | .right => !decide (c = .left)

def prepend (dst : ℕ) : Cmd :=
  .seq (.write dst (.reg 81) (.reg 83)) (.assign 83 (.reg 82))

def accept (mode : Mode) (dst : ℕ) : Cmd :=
  match mode with
  | .all => prepend dst
  | .left => .seq readSide (.ite (.reg 80) .skip (prepend dst))
  | .right => .seq readSide (.ite (.reg 80) (prepend dst) .skip)

def passBody (mode : Mode) (src dst : ℕ) : Cmd :=
  .seq (.assign 81 (.op .sub (.reg 82) (.const 1)))
    (.seq (accept mode dst) (.assign 82 (.read src (.reg 81))))

def pass (mode : Mode) (src dst : ℕ) := Cmd.while (.reg 82) (passBody mode src dst)

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m : State} {sign : Arc n → Color}

def permits (n : ℕ) [NeZero n] (s : Search) (sign : Arc n → Color) (mode : Mode)
    (i : ℕ) := mode.keep (sign (arcOfIdx n s i))

def Frame (a b : State) (dst : ℕ) (l : List ℕ) :=
  (∀ i, i ≠ dst → b.arrs i = a.arrs i) ∧ (b.arrs dst).length = (a.arrs dst).length ∧
  (∀ j ∉ l, (b.arrs dst)[j]? = (a.arrs dst)[j]?) ∧
  ∀ j : ℕ, j < 80 ∨ 83 < j → b.regs j = a.regs j

theorem Frame.trans {a b c : State} {dst i : ℕ} {l : List ℕ}
    (f : Frame a b dst [i]) (g : Frame b c dst l) : Frame a c dst (i::l) := by
  refine ⟨fun x h => (g.1 x h).trans (f.1 x h),g.2.1.trans f.2.1,?_,
    fun x h => (g.2.2.2 x h).trans (f.2.2.2 x h)⟩
  intro j h
  simp only [List.mem_cons,not_or] at h
  exact (g.2.2.1 _ h.2).trans (f.2.2.1 _ (by simpa using h.1))

theorem Frame.same {a b : State} {dst : ℕ} {l : List ℕ}
    (f : Frame a b dst l) (large : 210 ≤ dst) (mem : lowMem a m) : lowMem b m :=
  fun x h => (f.1 x (Nat.ne_of_lt (Nat.lt_of_lt_of_le h large))).trans (mem x h)

theorem accept_spec (data : Prepared M s sign m) (hw : n+M+1 < 2^w)
    (mode : Mode) (dst : ℕ) (u : State) (mem : lowMem u m)
    {i : ℕ} (hi : i < s.edges.size) (atId : u.regs 81 = i)
    (address : u.regs 82 = i+1) (capacity : (u.arrs dst).length = M)
    {acc : List ℕ} (root : u.regs 83 = ptr acc)
    (small : ∀ j ∈ acc, j < s.edges.size) (fresh : permits n s sign mode i → i ∉ acc) (chain : Chain acc (u.arrs dst)) :
    let next := if permits n s sign mode i then i::acc else acc
    ∃ v t, Exec w (accept mode dst) u v t ∧ t ≤ 13 ∧ Frame u v dst [i] ∧
      v.regs 81 = i ∧ v.regs 83 = ptr next ∧ Chain next (v.arrs dst) := by
  have count : s.edges.size ≤ M := by simpa using data.search.2.2.2.2.2.2.2.2.1.2.1
  have pc := ptr_bound small
  have put (a : State) (ar : a.arrs = u.arrs)
      (new : i ∉ acc) (same : ∀ j : ℕ, j ≠ 80 → a.regs j = u.regs j) :
      ∃ v, Exec w (prepend dst) a v 5 ∧ Frame u v dst [i] ∧
        v.regs 81 = i ∧ v.regs 83 = ptr (i::acc) ∧ Chain (i::acc) (v.arrs dst) := by
    have write := Exec.write (a := dst)
      (show (Expr.reg 81).eval w a = some i by simp [same 81 (by decide),atId,show i < 2^w by omega])
      (show (Expr.reg 83).eval w a = some (ptr acc) by simp [same 83 (by decide),root,show ptr acc < 2^w by omega])
      (by rw [ar,capacity];omega)
    have store := Exec.assign (r := 83)
      (show (Expr.reg 82).eval w (a.writeArr dst i (ptr acc)) = some (i+1) by
        simp [same 82 (by decide),address,show i+1 < 2^w by omega])
    refine ⟨_,write.seq store,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
    · intro j h; simp [h,ar]
    · simp [ar]
    · intro j h; simp [ar,List.getElem?_set_ne (Ne.symm (show j ≠ i by simpa using h))]
    · intro j h
      simp [show j ≠ 83 by omega,same j (by omega)]
    · simp [same 81 (by decide),atId]
    · simp [ptr]
    · simp only [State.setReg_arrs,State.writeArr_arrs_self,ar]
      exact chain.cons (by omega) new
  have keep (x : ℕ) : Frame u (u.setReg 80 x) dst [i] := by
    refine ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,?_⟩
    intro j h; simp [show j ≠ 80 by omega]
  obtain ⟨time,read,limit⟩ := readSide_spec data hw hi u mem atId
  let b := bit (sign (arcOfIdx n s i))
  have skip : Exec w .skip (u.setReg 80 b) (u.setReg 80 b) 1 := .skip _
  have test : (Expr.reg 80).eval w (u.setReg 80 b) = some b := by
    have le : b ≤ 1 := bit_le _
    simp [show b < 2^w by omega]
  have z : (Expr.reg 80).eval w (u.setReg 80 b) = some 0 ↔ sign (arcOfIdx n s i) = .left := by
    rw [test]; unfold b; cases sign (arcOfIdx n s i) <;> simp [bit]
  dsimp only
  cases mode with
  | all =>
    obtain ⟨v,run,f,idx,head,c⟩ := put u rfl (fresh rfl) (fun _ _ => rfl)
    exact ⟨_,_,run,by decide,f,idx,head,c⟩
  | left =>
    by_cases h : sign (arcOfIdx n s i) = .left
    · obtain ⟨v,run,f,idx,head,c⟩ := put (u.setReg 80 b) rfl
        (fresh (by simp [permits,Mode.keep,h])) (fun j x => by simp [x])
      simp only [permits,Mode.keep,h,decide_true,↓reduceIte]
      exact ⟨_,_,read.seq (Exec.ite_false (z.mpr h) run),by simp;omega,f,idx,head,c⟩
    · have ne : b ≠ 0 := fun e => h (z.mp (by rw [test,e]))
      simp only [permits,Mode.keep,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
      exact ⟨_,_,read.seq (Exec.ite_true test ne skip),by simp;omega,keep _,by simp [atId],by simp [root],chain⟩
  | right =>
    by_cases h : sign (arcOfIdx n s i) = .left
    · simp [permits,Mode.keep,h]
      exact ⟨_,_,read.seq (Exec.ite_false (z.mpr h) skip),by simp;omega,keep _,by simp [atId],by simp [root],chain⟩
    · have ne : b ≠ 0 := fun e => h (z.mp (by rw [test,e]))
      obtain ⟨v,run,f,idx,head,c⟩ := put (u.setReg 80 b) rfl
        (fresh (by simp [permits,Mode.keep,h])) (fun j x => by simp [x])
      simp [permits,Mode.keep,h]
      exact ⟨_,_,read.seq (Exec.ite_true test ne run),by simp;omega,f,idx,head,c⟩

end DFlat.Ram.Flex
