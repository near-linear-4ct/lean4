import RamDriverLoop

/-! Save the registers that locate persistent slices without copying the
slices between siblings. A parent parks each array once, stores its
metadata at a call, and discards the frame at its final return. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def pushWord (r : Reg) : Cmd :=
  .seq (.write buf (.reg sp) (.reg r)) (.assign sp (.op .add (.reg sp) (.const 1)))

def popWord (r : Reg) : Cmd := .seq (.assign r lastTag) pullTag

def pushMeta : List Reg → Cmd
  | [] => .skip
  | r::rs => .seq (pushWord r) (pushMeta rs)

def popMeta : List Reg → Cmd
  | [] => .skip
  | r::rs => .seq (popMeta rs) (popWord r)

def park (a : Arr) (base len : Reg) : Cmd :=
  .seq (.assign base (.reg sp)) (Stack.push buf sp len a)

def discard (anchor : Reg) : Cmd := .assign sp (.reg anchor)

theorem reserve_length {cap : Nat} {xs : List Nat} {s : State} (h : held cap xs s) :
    xs.length ≤ cap := by
  have lens := congrArg List.length h.2.2
  rw [List.length_take,h.1] at lens
  exact lens ▸ Nat.min_le_right _ _

theorem ram_push_word {w cap : Nat} {xs : List Nat} {s : State} {r : Reg}
    (h : held cap xs s) (room : xs.length < cap) (fit : cap+10 < 2^w)
    (valFits : s.regs r < 2^w) :
    ∃ t, Exec w (pushWord r) s t 7 ∧ held cap (xs ++ [s.regs r]) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧ ∀ q, q ≠ sp → t.regs q = s.regs q := by
  let u := s.writeArr buf xs.length (s.regs r)
  let t := u.setReg sp (xs.length+1)
  have p : (Expr.reg sp).eval w s = some xs.length :=
    by simp [h.2.1,show xs.length < 2^w by omega]
  have value : (Expr.reg r).eval w s = some (s.regs r) := by simp [valFits]
  have put : Exec w (.write buf (.reg sp) (.reg r)) s u 3 := .write p value (h.1.symm ▸ room)
  have move : Exec w (.assign sp (.op .add (.reg sp) (.const 1))) u t 4 :=
    .assign ((eval_op p (eval_const (by omega : 1 < 2^w))).trans (binop_add (by omega)))
  have old : PrefixAt s buf cap xs := ⟨h.1,room.le,h.2.2⟩
  have wrote := old.write_end room (s.regs r)
  exact ⟨t,put.seq move,⟨wrote.1,by simp [t],wrote.2.2⟩,
    fun _ ne => State.writeArr_arrs_ne _ _ _ ne,fun _ ne => State.setReg_regs_ne _ _ ne⟩

theorem ram_discard {w cap : Nat} {xs ys : List Nat} {s : State} {r : Reg}
    (h : held cap (xs ++ ys) s) (atR : s.regs r = xs.length) (fit : cap+10 < 2^w) :
    Exec w (discard r) s (s.setReg sp xs.length) 2 ∧ held cap xs (s.setReg sp xs.length) := by
  have capLe := reserve_length h
  simp only [List.length_append] at capLe
  have old : (s.arrs buf).take xs.length = xs := by
    calc
      _ = ((s.arrs buf).take (xs ++ ys).length).take xs.length := by
        rw [List.take_take,Nat.min_eq_left (by simp)]
      _ = xs := by rw [h.2.2,List.take_append_of_le_length le_rfl]; simp
  exact ⟨.assign (by simp [atR,show xs.length < 2^w by omega]),h.1,rfl,old⟩

theorem ram_pop_word {w cap x : Nat} {xs : List Nat} {s : State} {r : Reg}
    (ne : r ≠ sp) (h : held cap (xs ++ [x]) s) (fit : cap+10 < 2^w) (valFits : x < 2^w) :
    ∃ t, Exec w (popWord r) s t 9 ∧ held cap xs t ∧ t.regs r = x ∧
      t.arrs = s.arrs ∧ ∀ q, q ≠ sp → q ≠ r → t.regs q = s.regs q := by
  let u := s.setReg r x
  let t := u.setReg sp xs.length
  have capLe := reserve_length h
  simp only [List.length_append,List.length_singleton] at capLe
  have p : (Expr.reg sp).eval w s = some (xs.length+1) :=
    by simp [h.2.1,show xs.length+1 < 2^w by omega]
  have address : lastSlot.eval w s = some xs.length := by
    unfold lastSlot
    rw [eval_op p (eval_const (by omega : 1 < 2^w))]
    simp [BinOp.eval,BinOp.raw,show xs.length < 2^w by omega]
  have atX : (s.arrs buf)[xs.length]? = some x := by
    have eq := congrArg (fun l : List Nat => l[xs.length]?) h.2.2
    simpa [List.getElem?_take,List.getElem?_append_right le_rfl] using eq
  have read : Exec w (.assign r lastTag) s u 5 := .assign (eval_read address atX valFits)
  have move : Exec w pullTag u t 4 := .assign (by
    simpa only [lastSlot,Expr.eval,u,State.setReg_regs_ne _ _ ne.symm] using address)
  have takeOld : (s.arrs buf).take xs.length = xs := by
    calc
      _ = ((s.arrs buf).take (xs ++ [x]).length).take xs.length := by
        rw [List.take_take,Nat.min_eq_left (by simp)]
      _ = xs := by rw [h.2.2,List.take_append_of_le_length le_rfl]; simp
  exact ⟨t,read.seq move,⟨h.1,rfl,takeOld⟩,by simp [t,u,ne],rfl,
    fun q hs hr => by simp [t,u,hs,hr]⟩

theorem ram_push_meta {w cap : Nat} {xs : List Nat} {s : State} (regs : List Reg)
    (h : held cap xs s) (room : xs.length+regs.length ≤ cap) (fit : cap+10 < 2^w)
    (safe : ∀ r ∈ regs, r ≠ sp ∧ s.regs r < 2^w) :
    ∃ t time, Exec w (pushMeta regs) s t time ∧ time ≤ 7*regs.length+1 ∧
      held cap (xs ++ regs.map s.regs) t ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧ ∀ q, q ≠ sp → t.regs q = s.regs q := by
  induction regs generalizing xs s with
  | nil => exact ⟨s,1,.skip _,by decide,by simpa using h,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons r rs ih =>
    have fits := (safe r List.mem_cons_self).2
    have free : xs.length < cap := by simp at room; omega
    obtain ⟨u,push,one,memU,regU⟩ := ram_push_word h free fit fits
    have roomU : (xs ++ [s.regs r]).length+rs.length ≤ cap := by simp at room ⊢; omega
    have safeU (q : Reg) (hq : q ∈ rs) : q ≠ sp ∧ u.regs q < 2^w := by
      obtain ⟨ne,small⟩ := safe q (List.mem_cons_of_mem _ hq)
      exact ⟨ne,(regU q ne).symm ▸ small⟩
    obtain ⟨t,kt,more,cost,full,memT,regT⟩ := ih one roomU safeU
    have eq : rs.map u.regs = rs.map s.regs := by
      apply List.map_congr_left
      exact fun q hq => regU q (safeU q hq).1
    refine ⟨t,7+kt,push.seq more,by simp; omega,?_,
      fun a ne => (memT a ne).trans (memU a ne), fun q ne => (regT q ne).trans (regU q ne)⟩
    simpa only [List.map_cons,List.append_assoc,List.singleton_append,eq] using full

theorem ram_pop_meta {w cap : Nat} {xs : List Nat} {s : State} (data : List (Reg × Nat))
    (h : held cap (xs ++ data.map Prod.snd) s) (fit : cap+10 < 2^w)
    (distinct : (data.map Prod.fst).Nodup)
    (safe : ∀ p ∈ data, p.1 ≠ sp ∧ p.2 < 2^w) :
    ∃ t time, Exec w (popMeta (data.map Prod.fst)) s t time ∧ time ≤ 9*data.length+1 ∧
      held cap xs t ∧ (∀ p ∈ data, t.regs p.1 = p.2) ∧ t.arrs = s.arrs ∧
      ∀ q, q ≠ sp → q ∉ data.map Prod.fst → t.regs q = s.regs q := by
  induction data generalizing xs s with
  | nil => exact ⟨s,1,.skip _,by decide,by simpa using h,by simp,rfl,fun _ _ _ => rfl⟩
  | cons p rest ih =>
    have upper : held cap ((xs ++ [p.2]) ++ rest.map Prod.snd) s := by simpa using h
    have pSafe := safe p List.mem_cons_self
    have pNew := (List.nodup_cons.mp distinct).1
    obtain ⟨u,k,more,cost,one,got,memU,regU⟩ := ih upper (List.nodup_cons.mp distinct).2
      (fun q hq => safe q (List.mem_cons_of_mem _ hq))
    obtain ⟨t,pop,old,val,memT,regT⟩ := ram_pop_word pSafe.1 one fit pSafe.2
    refine ⟨t,k+9,more.seq pop,by simp; omega,old,?_,memT.trans memU,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact val
      · have different : q.1 ≠ p.1 := fun eq => pNew (List.mem_map.mpr ⟨q,hq,eq⟩)
        exact (regT q.1 (safe q (List.mem_cons_of_mem _ hq)).1 different).trans (got q hq)
    · intro q hsp none
      exact (regT q hsp (fun eq => none (by simp [eq]))).trans
        (regU q hsp (fun hit => none (by simp [hit])))

theorem ram_park {w cap : Nat} {xs words : List Nat} {s : State} {a : Arr} {base len : Reg}
    (safe : a ≠ buf ∧ base ≠ sp ∧ base ≠ 94 ∧ base ≠ len ∧ len ≠ sp ∧ len ≠ 94)
    (source : (s.arrs a).take words.length = words) (count : s.regs len = words.length)
    (h : held cap xs s) (room : xs.length+words.length+1 ≤ cap) (fit : cap+10 < 2^w)
    (vals : ∀ x ∈ words, x < 2^w) :
    ∃ t time, Exec w (park a base len) s t time ∧ time ≤ 2+40*(words.length+1) ∧
      held cap (xs ++ words ++ [words.length]) t ∧ t.regs base = xs.length ∧
      (∀ a, a ≠ buf → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ base → r ≠ sp → r ≠ 94 → t.regs r = s.regs r := by
  let u := s.setReg base xs.length
  have before : (Expr.reg sp).eval w s = some xs.length :=
    by simp [h.2.1,show xs.length < 2^w by omega]
  have init : Exec w (.assign base (.reg sp)) s u 2 := .assign before
  have hold : held cap xs u := ⟨h.1,(State.setReg_regs_ne _ _ safe.2.1.symm).trans h.2.1,h.2.2⟩
  have size : u.regs len = words.length := (State.setReg_regs_ne _ _ safe.2.2.2.1.symm).trans count
  obtain ⟨t,time,run,cost,full,mem,regs⟩ := Stack.push_spec safe.1.symm
    (by decide : sp ≠ 94) safe.2.2.2.2.2 safe.2.2.2.2.1.symm fit hold size source room vals
  exact ⟨t,2+time,init.seq run,by omega,full,
    (regs base safe.2.1 safe.2.2.1).trans (State.setReg_regs_self _ _ _),mem,
    fun r ne spNe optionNe => (regs r spNe optionNe).trans (State.setReg_regs_ne _ _ ne)⟩

end DFlat.Ram.Dispatch
