import RamRingStorage
import RamAllocationBound

/-! Establish a linear-space bound for the parent slices and park the
tables before the first local call. The original graph uses only its
specified endpoint and dart prefixes. -/

namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Dispatch
set_option maxRecDepth 5000
variable {n e f w cap : Nat} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s t : State} {old : List Nat}

def scratchTables : List Arr := ringTables.drop 4

def clearArrays : List Arr → Cmd
  | [] => .skip
  | a::as => .seq (.alloc a (.const 0)) (clearArrays as)

def clearRing : Cmd := clearArrays scratchTables

theorem ram_clear_arrays {w : Nat} {s : State} (keys : List Arr) :
    ∃ t time, Exec w (clearArrays keys) s t time ∧ time = keys.length+1 ∧ t.regs = s.regs ∧
      (∀ a ∈ keys, t.arrs a = []) ∧ (∀ a, a ∉ keys → t.arrs a = s.arrs a) := by
  induction keys generalizing s with
  | nil => exact ⟨s,1,.skip _,rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons a tail ih =>
    let u := s.setArr a []
    have run : Exec w (.alloc a (.const 0)) s u 1 :=
      .alloc (eval_const (Nat.two_pow_pos _))
    obtain ⟨t,k,rest,fee,regs,clear,keep⟩ := ih (s := u)
    refine ⟨t,1+k,run.seq rest,by simp [fee,Nat.add_comm],regs,?_,?_⟩
    · intro b hb
      by_cases inside : b ∈ tail
      · exact clear b inside
      · have eq := (List.mem_cons.mp hb).resolve_right inside
        subst b
        exact (keep a inside).trans (State.setArr_arrs_self _ _ _)
    · intro b hb
      have ne : b ≠ a := fun eq => hb (List.mem_cons.mpr (.inl eq))
      exact (keep b (fun h => hb (List.mem_cons.mpr (.inr h)))).trans (State.setArr_arrs_ne _ _ ne)

theorem clear_fits {w : Nat} {s : State} {a : Arr} (eq : s.arrs a = []) : ArrayFit w a s :=
  ⟨by rw [eq]; exact Nat.two_pow_pos w,by simp [eq]⟩

def parentLength (a : Arr) : Expr :=
  if a = 36 ∨ a = 37 then .reg 37
  else if a = 220 ∨ a = 221 then .op .mul (.const 2) (.reg 37)
  else .len a

def parentWords (s : State) (e : Nat) (a : Arr) : List Nat :=
  if a = 36 ∨ a = 37 then (s.arrs a).take e
  else if a = 220 ∨ a = 221 then (s.arrs a).take (2*e)
  else s.arrs a

def ringData (s : State) (e : Nat) : List (Arr × List Nat) :=
  ringTables.map (fun a => (a,parentWords s e a))

private theorem prefix_bound {lim : Nat} {xs : List Nat}
    (read : ∀ i < lim, ∃ z, xs[i]? = some z ∧ z < 2^w) :
    (xs.take lim).length = lim ∧ ∀ x ∈ xs.take lim, x < 2^w := by
  have len : lim ≤ xs.length := by
    by_contra h
    obtain ⟨x,h₀,_⟩ := read xs.length (Nat.lt_of_not_ge h)
    simp at h₀
  refine ⟨by rw [List.length_take,Nat.min_eq_left len],?_⟩
  intro x mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  have here : i < lim := hi.trans_le (List.length_take_le _ _)
  obtain ⟨y,readY,wy⟩ := read i here
  have hx : xs[i]? = some x := by
    rw [List.getElem_take] at eq
    rw [List.getElem?_eq_getElem (here.trans_le len),eq]
  exact (Option.some.inj (readY.symm.trans hx)) ▸ wy

theorem parent_words_spec (ends : Endpoints s G) (arrays : Arrays s G)
    (scratch : ∀ a ∈ scratchTables, ArrayFit w a s)
    (width : n+1+2*e+10 < 2^w) (a : Arr) (listed : a ∈ ringTables) :
    (parentLength a).eval w s = some (parentWords s e a).length ∧
      (s.arrs a).take (parentWords s e a).length = parentWords s e a ∧
      ∀ x ∈ parentWords s e a, x < 2^w := by
  have endpoints (b : Bool) : ∀ i < e, ∃ z,
      (s.arrs (if b then 37 else 36))[i]? = some z ∧ z < 2^w := by
    intro i hi
    exact ⟨_,ends.2 (⟨i,hi⟩,b),(G.tail (⟨i,hi⟩,b)).isLt.trans (by omega)⟩
  have turns (b : Bool) : ∀ i < 2*e, ∃ z,
      (s.arrs (if b then 221 else 220))[i]? = some z ∧ z < 2^w := by
    intro i hi
    obtain ⟨d,rfl⟩ := Reserve.dart_of_idx hi
    cases b
    · exact ⟨_,(arrays d).1,(Add.bound _).trans (by omega)⟩
    · exact ⟨_,(arrays d).2,(Add.bound _).trans (by omega)⟩
  have count : (Expr.reg 37).eval w s = some e := by simp [ends.1,show e < 2^w by omega]
  have dbl : (Expr.op .mul (.const 2) (.reg 37)).eval w s = some (2*e) :=
    (eval_op (eval_const (by omega : 2 < 2^w)) count).trans (binop_mul (by omega))
  by_cases h : a = 36 ∨ a = 37
  · have fit : ((s.arrs a).take e).length = e ∧ ∀ x ∈ (s.arrs a).take e, x < 2^w := by
      rcases h with rfl|rfl
      · exact prefix_bound (endpoints false)
      · exact prefix_bound (endpoints true)
    rw [parentLength,ite_eq_left h,parentWords,ite_eq_left h,fit.1]
    exact ⟨count,rfl,fit.2⟩
  · by_cases j : a = 220 ∨ a = 221
    · have fit : ((s.arrs a).take (2*e)).length = 2*e ∧ ∀ x ∈ (s.arrs a).take (2*e), x < 2^w := by
        rcases j with rfl|rfl
        · exact prefix_bound (turns false)
        · exact prefix_bound (turns true)
      rw [parentLength,ite_eq_right h,ite_eq_left j,parentWords,ite_eq_right h,ite_eq_left j,fit.1]
      exact ⟨dbl,rfl,fit.2⟩
    · have listed' : a ∈ scratchTables := by
        have eq : ringTables = 36::37::220::221::scratchTables := rfl
        rw [eq] at listed
        simp only [List.mem_cons] at listed
        exact (((listed.resolve_left (fun x => h (.inl x))).resolve_left (fun x => h (.inr x))).resolve_left
          (fun x => j (.inl x))).resolve_left (fun x => j (.inr x))
      obtain ⟨len,small⟩ := scratch a listed'
      exact ⟨by simp [parentLength,parentWords,h,j,len],by simp [parentWords,h,j],by simpa [parentWords,h,j]⟩

def setLengths : List Arr → Cmd
  | [] => .skip
  | a::as => .seq (.assign (lengthReg a) (parentLength a)) (setLengths as)

theorem ram_set_lengths {w : Nat} {s : State} (keys : List Arr) (words : Arr → List Nat)
    (reads : ∀ a ∈ keys, (parentLength a).eval w s = some (words a).length) (nd : keys.Nodup) :
    ∃ t time, Exec w (setLengths keys) s t time ∧ time ≤ 4*keys.length+1 ∧
      (∀ a ∈ keys, t.regs (lengthReg a) = (words a).length) ∧ t.arrs = s.arrs ∧
      ∀ r, (∀ a ∈ keys, r ≠ lengthReg a) → t.regs r = s.regs r := by
  have low (a : Arr) : (37 : Reg) ≠ lengthReg a :=
    ((show 37 < 900 by decide).trans_le
      (Nat.le_trans (Nat.le_add_right 900 _) (Nat.le_succ _))).ne
  have unique (a b : Arr) (ne : a ≠ b) : lengthReg a ≠ lengthReg b := by
    intro eq
    have arith (x y : Nat) (h : 900+2*x+1 = 900+2*y+1) : x = y := by omega
    exact ne (arith a b eq)
  induction keys generalizing s with
  | nil => exact ⟨s,1,.skip _,by decide,by simp,rfl,fun _ _ => rfl⟩
  | cons a as ih =>
    let u := s.setReg (lengthReg a) (words a).length
    have assign : Exec w (.assign (lengthReg a) (parentLength a)) s u ((parentLength a).cost+1) :=
      .assign (reads _ List.mem_cons_self)
    have next (b : Arr) (h : b ∈ as) : (parentLength b).eval w u = some (words b).length := by
      have input := reads b (List.mem_cons_of_mem _ h)
      unfold parentLength at *
      split_ifs at input ⊢ <;> simpa only [Expr.eval,u,State.setReg_arrs,State.setReg_regs_ne _ _ (low a)] using input
    obtain ⟨t,kt,run,fee,table,arr,regs⟩ := ih next (List.nodup_cons.mp nd).2
    have limit : (parentLength a).cost ≤ 3 := by unfold parentLength; split_ifs <;> simp [Expr.cost]
    refine ⟨t,_,assign.seq run,by simp; omega,?_,arr,?_⟩
    · intro b mem
      rcases List.mem_cons.mp mem with rfl|h
      · exact (regs (lengthReg b) (fun q h => unique b q (fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ h)))).trans
          (State.setReg_regs_self _ _ _)
      · exact table b h
    · intro r good
      exact (regs r (fun b h => good b (List.mem_cons_of_mem _ h))).trans
        (State.setReg_regs_ne _ _ (good a List.mem_cons_self))

def parkRing : Cmd := .seq (setLengths ringTables) (parkMany ringTables)

def ringVirtual (input physical : State) (e : Nat) : State :=
  ⟨physical.regs,fun a => if a ∈ ringTables then parentWords input e a else physical.arrs a⟩

theorem ring_data_length (maxLen : Nat) (caps : ∀ a ∈ scratchTables, (s.arrs a).length ≤ maxLen) :
    (parkWords (ringData s e)).length ≤ ringTables.length*(maxLen+2*e+1) := by
  have bound (a : Arr) (ha : a ∈ ringTables) : (parentWords s e a).length ≤ maxLen+2*e := by
    unfold parentWords
    split_ifs with h j
    · exact (List.length_take_le _ _).trans (by omega)
    · exact (List.length_take_le _ _).trans (by omega)
    · have eq : ringTables = 36::37::220::221::scratchTables := rfl
      rw [eq] at ha
      simp only [List.mem_cons] at ha
      have mem := (((ha.resolve_left (fun x => h (.inl x))).resolve_left (fun x => h (.inr x))).resolve_left
        (fun x => j (.inl x))).resolve_left (fun x => j (.inr x))
      exact (caps a mem).trans (Nat.le_add_right _ _)
  have sum (keys : List Arr) (hs : ∀ a ∈ keys, (parentWords s e a).length ≤ maxLen+2*e) :
      (parkWords (keys.map fun a => (a,parentWords s e a))).length ≤ keys.length*(maxLen+2*e+1) := by
    induction keys with
    | nil => simp [parkWords]
    | cons a tail ih =>
      have atHead := hs a List.mem_cons_self
      have atTail := ih fun r h => hs r (List.mem_cons_of_mem _ h)
      simp only [List.map_cons,List.length_cons]
      change ((parentWords s e a ++ [(parentWords s e a).length]) ++
        parkWords (List.map (fun a => (a,parentWords s e a)) tail)).length ≤ _
      simp only [List.length_append,List.length_singleton]
      rw [Nat.add_mul tail.length 1 (maxLen+2*e+1),Nat.one_mul]
      exact (Nat.add_le_add (Nat.add_le_add_right atHead 1) atTail).trans_eq (Nat.add_comm _ _)
  exact sum ringTables bound

theorem ram_park_ring (q : Prepared G ds s)
    (scratch : ∀ a ∈ scratchTables, ArrayFit w a s)
    (width : n+1+2*e+10 < 2^w) (fit : cap+10 < 2^w)
    (stack : held cap old s) (room : old.length+(parkWords (ringData s e)).length ≤ cap) :
    ∃ t time, Exec w parkRing s t time ∧ time ≤ 4*ringTables.length+42*(parkWords (ringData s e)).length+2 ∧
      held cap (old ++ parkWords (ringData s e)) t ∧
      Rebase.View ringLayout w old.length (ringVirtual s t e) t ∧
      Nonempty (Prepared G ds (ringVirtual s t e)) ∧
      (∀ a p, ringLayout.slot a = some p →
        t.regs p.1+t.regs p.2 ≤ (old ++ parkWords (ringData s e)).length) := by
  let data := ringData s e
  have keys : data.map Prod.fst = ringTables := by simp [data,ringData,List.map_map,Function.comp_def]
  have wr (a : Arr) (h : a ∈ ringTables) :
      (parentLength a).eval w s = some (parentWords s e a).length :=
    (parent_words_spec q.endpoints q.arrays scratch width a h).1
  obtain ⟨u,ku,assign,feeA,lengths,memU,regsU⟩ :=
    ram_set_lengths ringTables (parentWords s e) wr ring_tables_distinct
  have safe (p : Arr × List Nat) (h : p ∈ data) : p.1 ≠ buf ∧ u.regs (lengthReg p.1) = p.2.length ∧
      (u.arrs p.1).take p.2.length = p.2 ∧ ∀ x ∈ p.2, x < 2^w := by
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    have high : ∀ a ∈ ringTables, a ≤ 690 := by decide
    obtain ⟨_,same,words⟩ := parent_words_spec q.endpoints q.arrays scratch width a mem
    exact ⟨((high a mem).trans_lt (by decide : 690 < buf)).ne,lengths a mem,
      by rw [memU]; exact same,words⟩
  have heldU : held cap old u := by
    unfold held Stack.Holds at *
    have top : u.regs sp = s.regs sp := by
      apply regsU
      intro a mem
      have h : 900 ≤ lengthReg a := (Nat.le_add_right 900 _).trans (Nat.le_succ _)
      exact ((show sp < 900 by decide).trans_le h).ne
    rwa [memU,top]
  obtain ⟨t,kt,park,feeP,heldT,positions,memT,regsT⟩ :=
    ram_park_many data (keys.symm ▸ ring_tables_distinct) heldU safe room fit
  have run : Exec w parkRing s t (ku+kt) := assign.seq (keys ▸ park)
  let v := ringVirtual s t e
  have view : Rebase.View ringLayout w old.length v t := by
    have got := parked_array (virtual := v) data heldT (by omega : cap < 2^w) rfl
      (fun a _ h => by simp [v,ringVirtual,show a ∉ ringTables from fun h' => h (keys.symm ▸ h')])
      (fun p h => by
        obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
        simp [v,ringVirtual,mem]) positions
    simpa only [ringLayout,keys] using got
  have same (a : Arr) (ha : a ∈ ringTables) (h₁ : ¬(a = 36 ∨ a = 37)) (h₂ : ¬(a = 220 ∨ a = 221)) :
      v.arrs a = s.arrs a := by simp [v,ringVirtual,ha,parentWords,h₁,h₂]
  have reg (r : Reg) (low : r ≤ 800) (ne : r ≠ 94) : v.regs r = s.regs r := by
    have awayLen (a : Arr) : r ≠ lengthReg a :=
      ((low.trans_lt (show 800 < 900 by decide)).trans_le
        ((Nat.le_add_right 900 _).trans (Nat.le_succ _))).ne
    have awayBase (a : Arr) : r ≠ baseReg a :=
      ((low.trans_lt (show 800 < 900 by decide)).trans_le (Nat.le_add_right 900 _)).ne
    have highSp : r ≠ sp := (low.trans_lt (show 800 < sp by decide)).ne
    exact (regsT r ne highSp (fun a _ => awayBase a)).trans (regsU r (fun a _ => awayLen a))
  have lowRegs (r : Reg) (h : r ∈ ([600,610,618,619] : List Reg)) : v.regs r = s.regs r := by
    have bound : ∀ j ∈ ([600,610,618,619] : List Reg), j ≤ 800 ∧ j ≠ 94 := by decide
    exact reg r (bound r h).1 (bound r h).2
  have table : RingTablesAt s v :=
    ⟨fun a mem _ b c d f => same a mem (by simp [b,c]) (by simp [d,f]),lowRegs⟩
  have ends : Endpoints v G := by
    refine ⟨(reg 37 (by decide) (by decide)).trans q.endpoints.1,?_⟩
    rintro ⟨i,b⟩
    cases b
    · change (v.arrs 36)[i.val]? = _
      rw [show v.arrs 36 = (s.arrs 36).take e by simp [v,ringVirtual,parentWords,ringTables],List.getElem?_take,
        ite_eq_left i.isLt]
      exact q.endpoints.2 (i,false)
    · change (v.arrs 37)[i.val]? = _
      rw [show v.arrs 37 = (s.arrs 37).take e by simp [v,ringVirtual,parentWords,ringTables],List.getElem?_take,
        ite_eq_left i.isLt]
      exact q.endpoints.2 (i,true)
  have arrays : Arrays v G := by
    intro d
    have fits := Add.bound d
    rw [show v.arrs 220 = (s.arrs 220).take (2*e) by simp [v,ringVirtual,parentWords,ringTables],
      show v.arrs 221 = (s.arrs 221).take (2*e) by simp [v,ringVirtual,parentWords,ringTables],
      List.getElem?_take,List.getElem?_take,ite_eq_left fits,ite_eq_left fits]
    exact q.arrays d
  exact ⟨t,ku+kt,run,by change kt ≤ 42*(parkWords (ringData s e)).length+1 at feeP; omega,heldT,view,
    ⟨q.recover table ((reg 30 (by decide) (by decide)).trans q.order) ends arrays⟩,
    by simpa only [ringLayout,keys] using parked_room positions⟩

def initRingCursor : Cmd :=
  .seq (.assign 798 (.reg sp)) (.seq (.assign 797 (.reg 30))
    (.seq (.assign 793 (.const 0)) (.assign 794 (.const 0))))

def ringBoot : Cmd := .seq initCellBank (.seq initRingCursor parkRing)

private theorem ram_init_ring_cursor {w cap N : Nat} {s : State} {old : List Nat}
    (stack : held cap old s) (order : s.regs 30 = N) (fit : cap < 2^w) (width : N+10 < 2^w) :
    ∃ t, Exec w initRingCursor s t 8 ∧ t.arrs = s.arrs ∧
      t.regs 798 = old.length ∧ t.regs 797 = N ∧ t.regs 793 = 0 ∧ t.regs 794 = 0 ∧
      ∀ r : Reg, r ∉ ({793,794,797,798} : Finset Reg) → t.regs r = s.regs r := by
  let a := s.setReg 798 old.length
  let b := a.setReg 797 N
  let c := b.setReg 793 0
  let t := c.setReg 794 0
  have room := reserve_length stack
  have first : Exec w (.assign 798 (.reg sp)) s a 2 := .assign
    (by simp [stack.2.1,show old.length < 2^w by omega])
  have second : Exec w (.assign 797 (.reg 30)) a b 2 := .assign
    (by simp [a,order,show N < 2^w by omega])
  have third : Exec w (.assign 793 (.const 0)) b c 2 := exec_setc (by omega)
  have fourth : Exec w (.assign 794 (.const 0)) c t 2 := exec_setc (by omega)
  have run : Exec w initRingCursor s t 8 := first.seq (second.seq (third.seq fourth))
  refine ⟨t,run,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r ne
  exact run.regs_eq_of_not_mem_writtenRegs (by
    simpa [initRingCursor,Cmd.writtenRegs,and_comm,and_left_comm,and_assoc] using ne)

theorem ram_ring_boot (q : Prepared G ds s) (tri : G.Triangulated)
    (rings : ds.length ≤ n+1)
    (scratch : ∀ a ∈ scratchTables, ArrayFit w a s ∧ (s.arrs a).length ≤ 10600*(n+1))
    (stack : held cap old s) (room : old.length+400000*(n+1) ≤ cap)
    (fit : cap+100 < 2^w) (width : (n+1)+7*paletteStride (n+1) ds.length+2*e+100 < 2^w) :
    ∃ t time input, Exec w ringBoot s t time ∧ time ≤ 17000000*(n+1) ∧
      (parkWords (ringData input e)).length ≤ 400000*(n+1) ∧
      held cap (old ++ parkWords (ringData input e)) t ∧
      Rebase.View ringLayout w old.length (ringVirtual input t e) t ∧
      Nonempty (Prepared G ds (ringVirtual input t e)) ∧
      (∀ a p, ringLayout.slot a = some p →
        t.regs p.1+t.regs p.2 ≤ (old ++ parkWords (ringData input e)).length) ∧
      CellBankCapacity (ringVirtual input t e) (n+1) ds.length ∧
      t.regs 798 = old.length ∧ t.regs 797 = n+1 ∧ t.regs 793 = 0 ∧ t.regs 794 = 0 ∧
      t.regs Dispatch.phase = s.regs Dispatch.phase := by
  have order := tri.order
  have edges := tri.size_exact
  obtain ⟨a,ka,init,feeA,bank,mem,regs⟩ := ram_init_cell_bank (w := w)
    q.order q.ordered.rings.count (by omega)
  have oldMem (j : Arr) (low : j < 685) : a.arrs j = s.arrs j := by
    have bounds : ∀ r ∈ requestSlots, 685 ≤ r := by decide
    exact mem j (fun h => (Nat.not_le_of_lt low) (bounds j h)) ((low.trans (by decide : 685 < 690)).ne)
  have phaseA : a.regs Dispatch.phase = s.regs Dispatch.phase :=
    regs Dispatch.phase (by decide) (by decide) (by decide)
  have ready : RingTablesAt s a :=
    ⟨fun j _ low _ _ _ _ => oldMem j low,fun r h => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact regs _ (by decide) (by decide) (by decide)⟩
  have nA := (regs 30 (by decide) (by decide) (by decide)).trans q.order
  have endpoints : Endpoints a G := by
    refine ⟨(regs 37 (by decide) (by decide) (by decide)).trans q.endpoints.1,?_⟩
    intro d; rw [oldMem _ (by split <;> decide)]; exact q.endpoints.2 d
  have arrays : Arrays a G := by
    intro d; rw [oldMem 220 (by decide),oldMem 221 (by decide)]; exact q.arrays d
  have stackA : held cap old a := by
    unfold held Stack.Holds at *
    rw [mem buf (by decide) (by decide),regs sp (by decide) (by decide) (by decide)]
    exact stack
  obtain ⟨b,boot,arrB,anchor,parent,cursor,mode,regsB⟩ :=
    ram_init_ring_cursor (w := w) stackA nA (by omega) (by omega)
  have keep : RingTablesAt s b :=
    ⟨fun a m n p q r s => (congrFun arrB a).trans (ready.1 a m n p q r s),
      fun r h => (regsB r (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl <;> decide)).trans (ready.2 r h)⟩
  have endsB : Endpoints b G := by
    refine ⟨(regsB 37 (by decide)).trans endpoints.1,?_⟩
    intro d; rw [arrB]; exact endpoints.2 d
  have qB := q.recover keep ((regsB 30 (by decide)).trans nA) endsB
    (fun d => by rw [arrB]; exact arrays d)
  have stackB : held cap old b := by
    unfold held Stack.Holds at *
    rw [arrB,regsB sp (by decide)]
    exact stackA
  have scratchFit (j : Arr) (hj : j ∈ scratchTables) : ArrayFit w j b :=
    by simpa only [ArrayFit,arrB] using (Physical.Exec.array_fit init j (scratch j hj).1)
  have scratchSize (j : Arr) (hj : j ∈ scratchTables) : (b.arrs j).length ≤ 10750*(n+1) := by
    have bound := (Physical.Exec.array_length init j).trans (Nat.add_le_add_right (scratch j hj).2 _)
    rw [arrB]; omega
  have parkedSize : (parkWords (ringData b e)).length ≤ 400000*(n+1) := by
    have bound := ring_data_length (e := e) (s := b) _ scratchSize
    change _ ≤ 36*(10750*(n+1)+2*e+1) at bound
    omega
  obtain ⟨t,kt,park,feeT,heldT,view,prep,inside⟩ := ram_park_ring (w := w) qB scratchFit
    (by omega) (by omega) stackB ((Nat.add_le_add_left parkedSize _).trans room)
  have exec : Exec w ringBoot s t (ka+(8+kt)) := init.seq (boot.seq park)
  have frames (r : Reg) (h : r ∉ parkRing.writtenRegs) : (ringVirtual b t e).regs r = b.regs r :=
    park.regs_eq_of_not_mem_writtenRegs h
  have memBank (j : Arr) (inside : j ∈ requestSlots ∨ j = 690) :
      (ringVirtual b t e).arrs j = a.arrs j := by
    have atJ (x : Arr) (h : x ∈ requestSlots ∨ x = 690) : x ∈ ringTables ∧
        x ≠ 36 ∧ x ≠ 37 ∧ x ≠ 220 ∧ x ≠ 221 := by
      simp only [requestSlots,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (rfl|rfl|rfl|rfl)|rfl <;> decide
    obtain ⟨listed,p₀,p₁,p₂,p₃⟩ := atJ j inside
    simp [ringVirtual,listed,parentWords,p₀,p₁,p₂,p₃,arrB]
  have bankT : CellBankCapacity (ringVirtual b t e) (n+1) ds.length :=
    ⟨(frames 691 (by decide)).trans ((regsB 691 (by decide)).trans bank.order),
     (frames 692 (by decide)).trans ((regsB 692 (by decide)).trans bank.ringCount),
     (frames 690 (by decide)).trans ((regsB 690 (by decide)).trans bank.width),
     fun j hj => (congrArg List.length (memBank j (.inl hj))).trans (bank.rows j hj),
     (congrArg List.length (memBank 690 (.inr rfl))).trans bank.bank⟩
  have total : ka+(8+kt) ≤ 17000000*(n+1) := by
    change kt ≤ 4*36+42*(parkWords (ringData b e)).length+2 at feeT
    omega
  exact ⟨t,_,b,exec,total,parkedSize,heldT,view,prep,inside,bankT,
    (frames 798 (by decide)).trans anchor,(frames 797 (by decide)).trans parent,
    (frames 793 (by decide)).trans cursor,(frames 794 (by decide)).trans mode,
    (frames Dispatch.phase (by decide)).trans ((regsB Dispatch.phase (by decide)).trans phaseA)⟩

end DFlat.Ram.Peel
