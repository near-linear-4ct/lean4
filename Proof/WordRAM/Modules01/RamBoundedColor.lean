import RamBridge
import GraphMinor.Compute.PlanarityRamPrefix
import GraphMinor.Compute.PlanarityRamSolveList

/-! Enumerate bounded palettes in the fixed program, without storing
an exponential loop counter in a machine word. -/

namespace DFlat.Ram.BoundedColor
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical

def palettes : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (palettes n).flatMap (fun xs => [0,1,2,3].map (fun x => x::xs))

theorem palette_spec {N : Nat} {xs : List Nat} :
    xs ∈ palettes N ↔ xs.length = N ∧ ∀ x ∈ xs, x < 4 := by
  induction N generalizing xs with
  | zero =>
    cases xs <;> simp [palettes]
  | succ N ih =>
    constructor
    · intro mem
      obtain ⟨ys,yMem,inside⟩ := List.mem_flatMap.mp mem
      obtain ⟨x,xMem,rfl⟩ := List.mem_map.mp inside
      obtain ⟨len,virt⟩ := ih.mp yMem
      refine ⟨by simp [len],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|tail
      · simp at xMem
        omega
      · exact virt j tail
    · rintro ⟨size,small⟩
      cases xs with
      | nil => simp at size
      | cons x tail =>
        have atHead := small x List.mem_cons_self
        refine List.mem_flatMap.mpr ⟨tail,ih.mpr ⟨by simpa using size,
          fun j m => small j (List.mem_cons_of_mem _ m)⟩,List.mem_map.mpr ⟨x,?_,rfl⟩⟩
        simp
        omega

theorem palette_count (N : Nat) : (palettes N).length = 4^N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [palettes,List.length_flatMap]
    change ((palettes N).map (Function.const (List Nat) (4 : Nat))).sum = 4^(N+1)
    rw [List.map_const,List.sum_replicate,ih,Nat.pow_succ,nsmul_eq_mul]
    rfl

private def putWords : Nat → List Nat → Cmd
  | _, [] => .skip
  | i, x::xs => .seq (.write outArr (.const i) (.const x)) (putWords (i+1) xs)

private def putPalette (xs : List Nat) : Cmd :=
  .seq (.alloc outArr (.const xs.length)) (putWords 0 xs)

private theorem words_arrays (xs : List Nat) (i : Nat) : (putWords i xs).writtenArrs ⊆ {outArr} := by
  induction xs generalizing i with
  | nil => simp [putWords]
  | cons h t ih => simp [putWords,Cmd.writtenArrs,ih]

private theorem words_regs (xs : List Nat) (i : Nat) : (putWords i xs).writtenRegs = ∅ := by
  induction xs generalizing i with
  | nil => rfl
  | cons h t ih => simp [putWords,Cmd.writtenRegs,ih]

private theorem ram_put_words {w : Nat} {s : State} {old xs : List Nat}
    (held : PrefixAt s outArr (old.length+xs.length) old)
    (fit : old.length+xs.length+4 < 2^w) (words : ∀ x ∈ xs, x < 4) :
    ∃ t time, Exec w (putWords old.length xs) s t time ∧ time ≤ 3*xs.length+1 ∧
      t.arrs outArr = old++xs := by
  induction xs generalizing s old with
  | nil =>
    have len : old.length = (s.arrs outArr).length := held.1.symm
    exact ⟨s,1,.skip _,by decide,by simpa [List.take_of_length_le len.ge] using held.2.2⟩
  | cons x xs ih =>
    let u := s.writeArr outArr old.length x
    have room : old.length < (s.arrs outArr).length := by rw [held.1]; simp
    have write : Exec w (.write outArr (.const old.length) (.const x)) s u 3 :=
      .write (eval_const (by omega)) (eval_const ((words _ List.mem_cons_self).trans (by omega))) room
    have kept : PrefixAt u outArr ((old++[x]).length+xs.length) (old++[x]) := by
      have p := held.write_end (by simp) x
      simpa only [List.length_append,List.length_singleton,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
        using p
    obtain ⟨t,time,run,fee,post⟩ := ih kept (by simp at fit ⊢; omega)
      (fun z h => words z (List.mem_cons_of_mem _ h))
    refine ⟨t,3+time,?_,by simp; omega,?_⟩
    · exact write.seq (by simpa using run)
    · simpa only [List.append_assoc,List.singleton_append] using post

private theorem ram_put_palette {w : Nat} {s : State} (xs : List Nat)
    (fit : xs.length+4 < 2^w) (words : ∀ x ∈ xs, x < 4) :
    ∃ t time, Exec w (putPalette xs) s t time ∧ time ≤ 4*xs.length+2 ∧ t.arrs outArr = xs := by
  let a := s.setArr outArr (List.replicate xs.length 0)
  have alloc : Exec w (.alloc outArr (.const xs.length)) s a (1+xs.length) := .alloc (eval_const (by omega))
  obtain ⟨t,k,run,fee,out⟩ := ram_put_words (s := a) (old := [])
    (by simp [PrefixAt,a]) (by simpa using fit) words
  exact ⟨t,_,alloc.seq run,by omega,by simpa using out⟩

private def equalColors : Expr :=
  .op .eq (.read outArr (.read 36 (.reg 795))) (.read outArr (.read 37 (.reg 795)))

private def checkOne : Cmd := .ite equalColors (.assign 796 (.const 0)) .skip

private def checkPalette : Cmd :=
  .seq (.assign 795 (.const 0)) (.seq (.assign 796 (.const 1)) (forUp 795 (.reg 37) checkOne))

variable {n e f w : Nat} {G : Rotation n e f} {s : State}

def colored (G : Rotation n e f) (xs : List Nat) : Prop :=
  ∃ paint : Fin (n+1) → Fin 4, xs = List.ofFn (fun i => (paint i).val) ∧ Outside.Coloring G.H paint

private theorem check_criterion (paint : Fin (n+1) → Fin 4) :
    (∀ i : Fin e, paint (G.tail (i,false)) ≠ paint (G.tail (i,true))) ↔
      Outside.Coloring G.H paint := by
  refine ⟨?_,fun h i => h _ _ ⟨(i,false),rfl,rfl⟩⟩
  rintro clean _ _ ⟨⟨i,b⟩,rfl,rfl⟩
  cases b
  · exact clean i
  · exact (clean i).symm

private theorem ram_check_palette (paint : Fin (n+1) → Fin 4)
    (out : s.arrs outArr = List.ofFn (fun i => (paint i).val)) (ends : Endpoints s G)
    (fit : (n+1)+e+10 < 2^w) :
    ∃ t time, Exec w checkPalette s t time ∧ time ≤ 23*e+7 ∧ t.arrs = s.arrs ∧
      ∃ yes : Bool, t.regs 796 = yes.toNat ∧ (yes = true ↔ Outside.Coloring G.H paint) := by
  let good (j : Nat) : Prop := ∀ i : Fin e, i.val < j → paint (G.tail (i,false)) ≠ paint (G.tail (i,true))
  let Inv (j : Nat) (u : State) : Prop :=
    u.regs 795 = j ∧ u.arrs = s.arrs ∧ u.regs 37 = e ∧
      ∃ yes : Bool, u.regs 796 = yes.toNat ∧ (yes = true ↔ good j)
  let a := s.setReg 795 0
  let b := a.setReg 796 1
  have initA : Exec w (.assign 795 (.const 0)) s a 2 := exec_setc (by omega)
  have initB : Exec w (.assign 796 (.const 1)) a b 2 := exec_setc (by omega)
  have init : Inv 0 b := ⟨rfl,rfl,ends.1,true,rfl,by simp [good]⟩
  have test (j : Nat) (_ : j ≤ e) (u : State) (h : Inv j u) :
      u.regs 795 = j ∧ (Expr.reg 37).eval w u = some e :=
    ⟨h.1,by simp [h.2.2.1,show e < 2^w by omega]⟩
  have steps : ∀ j < e, ⦃Inv j⦄[w] checkOne
      ⦃fun u => Inv (j+1) (u.setReg 795 (j+1)) ∧ u.regs 795 = j⦄ ≤ fun _ => 12 := by
    intro j hj u h
    let i : Fin e := ⟨j,hj⟩
    obtain ⟨cur,arr,count,ready,flag,ok⟩ := h
    have idx : (Expr.reg 795).eval w u = some j := by simp [cur,show j < 2^w by omega]
    have vertex (b : Bool) : (Expr.read (if b then 37 else 36) (.reg 795)).eval w u =
        some (G.tail (i,b)).val :=
      eval_read idx (by rw [arr]; exact ends.2 (i,b)) ((G.tail (i,b)).isLt.trans (by omega))
    have col (b : Bool) : (Expr.read outArr (.read (if b then 37 else 36) (.reg 795))).eval w u =
        some (paint (G.tail (i,b))).val :=
      eval_read (vertex b)
        (by rw [arr,out,List.getElem?_ofFn]; simp [(G.tail (i,b)).isLt])
        ((paint (G.tail (i,b))).isLt.trans (by omega))
    have evalEq := (eval_op (bop := .eq) (col false) (col true)).trans (binop_eq (by omega : 1 < 2^w))
    by_cases clash : paint (G.tail (i,false)) = paint (G.tail (i,true))
    · have raw := congrArg Fin.val clash
      have same : equalColors.eval w u = some 1 := by simpa [equalColors,raw] using evalEq
      let t := u.setReg 796 0
      have run : Exec w checkOne u t 9 := .ite_true same (by decide) (exec_setc (by omega))
      refine ⟨t,_,run,(by decide : (9 : Nat) ≤ 12),⟨rfl,arr,count,false,rfl,?_⟩,cur⟩
      have bad : ¬good (j+1) := fun g => g i (Nat.lt_succ_self j) clash
      simp [bad]
    · have raw : (paint (G.tail (i,false))).val ≠ (paint (G.tail (i,true))).val :=
        fun h => clash (Fin.ext h)
      have diff : equalColors.eval w u = some 0 := by simpa [equalColors,raw] using evalEq
      refine ⟨u,8,.ite_false diff (.skip _),(by decide : (8 : Nat) ≤ 12),⟨rfl,arr,count,ready,flag,?_⟩,cur⟩
      rw [ok]
      refine ⟨fun before l hl => ?_,fun after l hl => after l (by omega)⟩
      by_cases atI : l.val = j
      · have same : l = i := Fin.ext atI
        exact same.symm ▸ clash
      · exact before l (by omega)
  obtain ⟨t,k,run,fee,_,arr,_,yes,flag,goodIff⟩ :=
    Triple.forUp_const Inv e 12 (by omega) (by omega) test steps _ init
  change k ≤ 3+e*19 at fee
  refine ⟨t,_,initA.seq (initB.seq run),by omega,arr,yes,flag,goodIff.trans ?_⟩
  exact (show good e ↔ _ from
    ⟨fun h i => h i i.isLt,fun h i _ => h i⟩).trans (check_criterion (G := G) paint)

private def tryPalettes : List (List Nat) → Cmd
  | [] => .skip
  | xs::tail =>
    .seq (putPalette xs) (.seq checkPalette (.ite (.reg 796) .skip (tryPalettes tail)))

private theorem to_paint {N : Nat} (xs : List Nat) (len : xs.length = N) (fits : ∀ x ∈ xs, x < 4) :
    ∃ c : Fin N → Fin 4, xs = List.ofFn (fun i => (c i).val) := by
  let paint (i : Fin N) : Fin 4 := ⟨xs[i.val]'(len.symm ▸ i.isLt),fits _ (List.getElem_mem _)⟩
  refine ⟨paint,List.ext_getElem (by simp [len]) ?_⟩
  intro j hi _
  rw [List.getElem_ofFn]

private theorem ram_try_palettes (candidates : List (List Nat)) (ends : Endpoints s G)
    (fit : (n+1)+e+10 < 2^w) (lengths : ∀ xs ∈ candidates, xs.length = n+1)
    (words : ∀ xs ∈ candidates, ∀ x ∈ xs, x < 4)
    (existsGood : ∃ xs ∈ candidates, colored G xs) :
    ∃ t time, Exec w (tryPalettes candidates) s t time ∧
      time ≤ 30*(n+1+e+1)*candidates.length+1 ∧ colored G (t.arrs outArr) := by
  induction candidates generalizing s with
  | nil => simp at existsGood
  | cons xs rest ih =>
    have len := lengths xs List.mem_cons_self
    have goodWords := words xs List.mem_cons_self
    obtain ⟨u,ku,runU,timeU,outU⟩ := ram_put_palette (w := w) (s := s) xs (by omega) goodWords
    obtain ⟨paint,vals⟩ := to_paint xs len goodWords
    have endsU : Endpoints u G := by
      refine ⟨(runU.regs_eq_of_not_mem_writtenRegs (by simp [putPalette,Cmd.writtenRegs,words_regs])).trans ends.1,?_⟩
      intro a
      have safe : (if a.2 then 37 else 36 : Arr) ∉ (putPalette xs).writtenArrs := by
        intro h
        have eq : (if a.2 then 37 else 36 : Arr) = outArr := by
          simp only [putPalette,Cmd.writtenArrs,Finset.mem_union,Finset.mem_singleton] at h
          exact h.elim id (fun hx => Finset.mem_singleton.mp (words_arrays xs 0 hx))
        split at eq <;> contradiction
      rw [runU.arrs_eq_of_not_mem_writtenArrs safe]
      exact ends.2 a
    obtain ⟨v,kv,runV,timeV,arrV,yes,flag,valid⟩ :=
      ram_check_palette (w := w) paint (outU.trans vals) endsU fit
    have budget : ku+kv+2 ≤ 30*(n+1+e+1) := by omega
    cases isYes : yes
    · have test : (Expr.reg 796).eval w v = some 0 := by simp [flag,isYes]
      have bad : ¬colored G xs := by
        intro ⟨other,values,proper⟩
        have same : other = paint := by
          funext i
          have equal := congrArg (fun l : List Nat => l[i.val]?) (values.symm.trans vals)
          rw [List.getElem?_ofFn,List.getElem?_ofFn,dite_eq_left i.isLt,dite_eq_left i.isLt] at equal
          exact Fin.ext (Option.some.inj equal)
        exact Bool.false_ne_true (isYes.symm.trans (valid.mpr (same ▸ proper)))
      have good : ∃ zs ∈ rest, colored G zs := by
        obtain ⟨zs,mem,col⟩ := existsGood
        rcases List.mem_cons.mp mem with rfl|tail
        · exact (bad col).elim
        · exact ⟨zs,tail,col⟩
      have endsV : Endpoints v G := by
        have reg : v.regs 37 = u.regs 37 := runV.regs_eq_of_not_mem_writtenRegs (by decide)
        exact ⟨reg.trans endsU.1,fun a => by rw [arrV]; exact endsU.2 a⟩
      obtain ⟨t,kt,runT,timeT,result⟩ := ih endsV
        (fun l h => lengths l (List.mem_cons_of_mem _ h)) (fun l h => words l (List.mem_cons_of_mem _ h)) good
      refine ⟨t,ku+(kv+(1+kt)),runU.seq (runV.seq (.ite_false test runT)),?_,result⟩
      rw [List.length_cons,Nat.mul_succ]
      omega
    · have test : (Expr.reg 796).eval w v = some 1 := by simp [flag,isYes,show 1 < 2^w by omega]
      refine ⟨v,ku+(kv+2),runU.seq (runV.seq (.ite_true test (by decide) (.skip _))),?_,
        paint,(congrFun arrV outArr).trans (outU.trans vals),valid.mp isYes⟩
      rw [List.length_cons,Nat.mul_succ]
      omega

def program : Nat → Cmd
  | 0 => tryPalettes (palettes 0)
  | m+1 => .ite (.op .eq (.reg 30) (.const (m+1))) (tryPalettes (palettes (m+1))) (program m)

theorem ram_bounded_color (bound : Nat) (order : s.regs 30 = n+1) (small : n+1 ≤ bound)
    (ends : Endpoints s G) (witness : ∃ paint, Outside.Coloring G.H paint)
    (fit : bound+(n+1)+e+20 < 2^w) :
    ∃ t time, Exec w (program bound) s t time ∧ time ≤ 30*(n+1+e+1)*4^bound+3*bound+1 ∧
      colored G (t.arrs outArr) := by
  induction bound with
  | zero => omega
  | succ m ih =>
    have test : (Expr.op .eq (.reg 30) (.const (m+1))).eval w s =
        some (if n+1=m+1 then 1 else 0) :=
      (eval_op (show (Expr.reg 30).eval w s = some (n+1) by simp [order,show n+1 < 2^w by omega])
        (eval_const (show m+1 < 2^w by omega))).trans (binop_eq (by omega))
    by_cases eq : n+1 = m+1
    · obtain ⟨paint,proper⟩ := witness
      let words := List.ofFn (fun i => (paint i).val)
      have vals : words ∈ palettes (n+1) := palette_spec.mpr ⟨by simp [words],by
        intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact (paint i).isLt⟩
      obtain ⟨t,time,run,fee,answer⟩ := ram_try_palettes (w := w) (palettes (n+1)) ends (by omega)
        (fun _ h => (palette_spec.mp h).1) (fun _ h => (palette_spec.mp h).2) ⟨words,vals,paint,rfl,proper⟩
      refine ⟨t,3+time,?_,?_,answer⟩
      · exact .ite_true (by simpa [eq] using test) (by decide) (by simpa only [eq] using run)
      · have same : n = m := Nat.succ.inj eq
        subst m
        rw [palette_count] at fee
        omega
    · obtain ⟨t,time,run,fee,answer⟩ := ih (by omega) (by omega)
      have le := Nat.mul_le_mul_left (30*(n+1+e+1))
        (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ m))
      rw [ite_eq_right eq] at test
      refine ⟨t,3+time,.ite_false test run,?_,answer⟩
      change 30*(n+1+e+1)*4^m ≤ 30*(n+1+e+1)*4^(m+1) at le
      omega

private theorem tries_arrays (xs : List (List Nat)) : (tryPalettes xs).writtenArrs ⊆ {outArr} := by
  induction xs with
  | nil => simp [tryPalettes]
  | cons p ps ih =>
    have single := words_arrays p 0
    simp [tryPalettes,putPalette,checkPalette,checkOne,forUp,Cmd.writtenArrs,single,ih]

private theorem tries_regs (xs : List (List Nat)) : (tryPalettes xs).writtenRegs ⊆ {795,796} := by
  induction xs with
  | nil => simp [tryPalettes]
  | cons p ps ih =>
    simp [tryPalettes,putPalette,checkPalette,checkOne,forUp,Cmd.writtenRegs,words_regs]
    intro r m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    · decide
    · decide
    · exact ih m

theorem program_arrays (bound : Nat) : (program bound).writtenArrs ⊆ {outArr} := by
  induction bound with
  | zero => exact tries_arrays _
  | succ b ih => exact Finset.union_subset (tries_arrays _) ih

theorem program_regs (bound : Nat) : (program bound).writtenRegs ⊆ {795,796} := by
  induction bound with
  | zero => exact tries_regs _
  | succ b ih => exact Finset.union_subset (tries_regs _) ih

end DFlat.Ram.BoundedColor
