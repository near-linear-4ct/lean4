import RamPrimaryBuckets
import DFlat.Plane.Restrict

/-! Scan the tail buckets in order. The stamp x+1 identifies heads
already encountered in the bucket for x. Only the false orientation
writes the answer for an edge. -/
namespace DFlat.Ram.Primary
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Physical Plane Plane.Rotation Classical
variable {n e f w : ℕ} {G : Rotation n e f} {s : State}

private abbrev bucket (G : Rotation n e f) (x : Fin (n+1)) := Buckets.bucket (key G) x

private theorem earlier_in_bucket (x : Fin (n+1)) (j : Fin (bucket G x).length) (a : Fin (2*e)) :
    (∃ (i : ℕ) (hi : i < (bucket G x).length), i < j.val ∧ (bucket G x)[i] = a) ↔
      key G a = x ∧ a.val < (bucket G x)[j.val].val := by
  have sorted : (bucket G x).Pairwise (fun a b => a.val < b.val) := by
    apply List.Pairwise.sublist List.filter_sublist
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa only [List.getElem_finRange,Fin.val_cast] using lt
  have order := List.pairwise_iff_getElem.mp sorted
  constructor
  · rintro ⟨i,hi,lt,rfl⟩
    exact ⟨beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2,order _ _ hi j.isLt lt⟩
  · rintro ⟨own,small⟩
    have mem : a ∈ bucket G x := by simp [Buckets.bucket,own]
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    refine ⟨i,hi,?_,eq⟩
    by_cases same : i = j.val
    · subst i
      rw [← eq] at small
      exact (Nat.lt_irrefl _ small).elim
    · rcases Nat.lt_or_gt_of_ne same with h|h
      · exact h
      · have bad := order _ _ j.isLt hi h
        rw [eq] at bad
        omega

private theorem primary_false (i : Fin e) :
    G.primary i ↔ G.tail (i,false) ≠ G.head (i,false) ∧
      (∀ b : Plane.Dart e, G.tail b = G.tail (i,false) → G.head b = G.head (i,false) → i.val ≤ b.1.val) := by
  refine ⟨fun h => h (i,false) rfl,?_⟩
  rintro ⟨ne,least⟩ ⟨k,b⟩ same
  change k = i at same
  subst k
  cases b
  · exact ⟨ne,least⟩
  · refine ⟨Ne.symm ne,?_⟩
    intro d h₀ h₁
    exact least (rev d) h₁ (by simpa [head,rev] using h₀)

private def Seen (G : Rotation n e f) (x : Fin (n+1)) (j : ℕ) (y : Fin (n+1)) : Prop :=
  ∃ (i : ℕ) (hi : i < (bucket G x).length), i < j ∧ G.head (decode (bucket G x)[i]) = y

private theorem primary_at (x : Fin (n+1)) (j : Fin (bucket G x).length) (i : Fin e)
    (tail : G.tail (i,false) = x) (current : (bucket G x)[j.val] = number (i,false)) :
    G.primary i ↔ G.head (i,false) ≠ x ∧ ¬Seen G x j.val (G.head (i,false)) := by
  have earlier : Seen G x j.val (G.head (i,false)) ↔
      ∃ b : Plane.Dart e, b.1.val < i.val ∧ G.tail b = x ∧ G.head b = G.head (i,false) := by
    constructor
    · rintro ⟨l,hl,lt,he⟩
      have p := (earlier_in_bucket x j (bucket G x)[l]).mp ⟨l,hl,lt,rfl⟩
      have order := p.2
      rw [current,← idx_decode (bucket G x)[l]] at order
      change idx (decode (bucket G x)[l]) < idx (i,false) at order
      refine ⟨decode (bucket G x)[l],?_,p.1,he⟩
      unfold idx at order
      simp only [Bool.toNat_false,Nat.add_zero] at order
      omega
    · rintro ⟨b,before,hb,endB⟩
      have idLess : idx b < idx (i,false) := by
        unfold idx
        have := Bool.toNat_le b.2
        simp only [Bool.toNat_false,Nat.add_zero]
        omega
      have keyB : key G (number b) = x := by simpa only [key,decode_number] using hb
      obtain ⟨l,hl,lt,eq⟩ := (earlier_in_bucket x j (number b)).mpr ⟨keyB,by rw [current]; exact idLess⟩
      exact ⟨l,hl,lt,by rw [eq,decode_number]; exact endB⟩
  rw [primary_false,tail,earlier]
  constructor
  · rintro ⟨ne,least⟩
    exact ⟨Ne.symm ne,fun ⟨b,h,l,r⟩ => Nat.not_lt_of_ge (least b l r) h⟩
  · rintro ⟨ne,none⟩
    exact ⟨Ne.symm ne,fun b l r => Nat.le_of_not_gt (fun h => none ⟨b,h,l,r⟩)⟩

private def stamp : Expr := .op .add (.reg 686) (.const 1)
private def scanIndex : Expr := .op .add (.reg 688) (.reg 687)
private def dartEdge : Expr := .op .div (.reg 689) (.const 2)
private def dartSign : Expr := .op .mod (.reg 689) (.const 2)
private def readHead : Cmd :=
  .ite (.reg 691) (.assign 692 (.read 36 (.reg 690))) (.assign 692 (.read 37 (.reg 690)))
private def notLoop : Expr := .op .sub (.const 1) (.op .eq (.reg 692) (.reg 686))
private def unseen : Expr := .op .lt (.read 657 (.reg 692)) stamp
private def output : Expr := .op .mul notLoop unseen
private def put : Cmd := .ite (.reg 691) .skip (.write 650 (.reg 690) output)

private def scanDart : Cmd :=
  .seq (.assign 689 (.read 654 scanIndex))
    (.seq (.assign 690 dartEdge)
      (.seq (.assign 691 dartSign)
        (.seq readHead (.seq put (.write 657 (.reg 692) stamp)))))

private def scanBucket : Cmd :=
  .seq (.assign 688 (.read 653 (.reg 686)))
    (.seq (.assign 687 (.const 0)) (forUp 687 (.read 652 (.reg 686)) scanDart))

private def scanProgram : Cmd :=
  .seq (.alloc 650 (.reg 37)) (.seq (.alloc 657 (.reg 30))
    (.seq (.assign 686 (.const 0)) (forUp 686 (.reg 30) scanBucket)))

def program : Cmd := .seq tailKeys (.seq bucketProgram scanProgram)

private def value (G : Rotation n e f) (x : Fin (n+1)) (d : Plane.Dart e) (old : ℕ) : ℕ :=
  (decide (G.head d ≠ x ∧ old < x.val+1)).toNat

private def readDartState (s : State) (G : Rotation n e f) (d : Plane.Dart e) : State :=
  (((s.setReg 689 (idx d)).setReg 690 d.1.val).setReg 691 d.2.toNat).setReg 692 (G.head d).val

private def readFlagsState (s : State) (G : Rotation n e f) (x : Fin (n+1)) (d : Plane.Dart e)
    (old : ℕ) : State :=
  let u := readDartState s G d
  if d.2 then u else u.writeArr 650 d.1.val (value G x d old)

private def scanState (s : State) (G : Rotation n e f) (x : Fin (n+1)) (d : Plane.Dart e)
    (old : ℕ) : State :=
  (readFlagsState s G x d old).writeArr 657 (G.head d).val (x.val+1)

private theorem scanDart_exec (ends : Endpoints s G) (width : n+1+2*e+100 < 2^w)
    (x : Fin (n+1)) (p j : ℕ) (pj : p+j < 2*e) (d : Plane.Dart e) (old : ℕ)
    (tailReg : s.regs 686 = x.val) (posReg : s.regs 687 = j) (baseReg : s.regs 688 = p)
    (read : (s.arrs 654)[p+j]? = some (idx d)) (stampAt : (s.arrs 657)[(G.head d).val]? = some old)
    (below : old ≤ x.val+1) (flagSize : (s.arrs 650).length = e)
    (stampSize : (s.arrs 657).length = n+1) :
    ∃ time, Exec w scanDart s (scanState s G x d old) time ∧ time ≤ 40 := by
  let a := s.setReg 689 (idx d)
  let b := a.setReg 690 d.1.val
  let c := b.setReg 691 d.2.toNat
  let u := readDartState s G d
  let v := readFlagsState s G x d old
  have vpos : (Expr.reg 687).eval w s = some j := by simp [posReg,show j < 2^w by omega]
  have start : (Expr.reg 688).eval w s = some p := by simp [baseReg,show p < 2^w by omega]
  have loc : scanIndex.eval w s = some (p+j) :=
    (eval_op start vpos).trans (binop_add (by omega))
  have fetch : Exec w (.assign 689 (.read 654 scanIndex)) s a 5 :=
    .assign (eval_read loc read ((Add.bound d).trans (by omega)))
  have codeW : (Expr.reg 689).eval w a = some (idx d) := by
    simp [a,(Add.bound d).trans (by omega : 2*e < 2^w)]
  have z := d.1.isLt
  have edge : dartEdge.eval w a = some d.1.val := by
    rw [dartEdge,eval_op codeW (eval_const (by omega))]
    simp [BinOp.eval,BinOp.raw,Add.half,show d.1.val < 2^w by omega]
  have codeW' : (Expr.reg 689).eval w b = some (idx d) := codeW
  have sign : dartSign.eval w b = some d.2.toNat := by
    rw [dartSign,eval_op codeW' (eval_const (by omega))]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,(Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)]
  have edgeReg : (Expr.reg 690).eval w c = some d.1.val := by simp [c,b,show d.1.val < 2^w by omega]
  have bitReg : (Expr.reg 691).eval w c = some d.2.toNat := by
    simp [c,(Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)]
  have hd := (G.head d).isLt
  have headAt := ends.2 (rev d)
  change (s.arrs (if !d.2 then 37 else 36))[d.1.val]? = some (G.head d).val at headAt
  have getHead : Exec w readHead c u 4 := by
    have hd' := eval_read edgeReg headAt (by omega : (G.head d).val < 2^w)
    cases bit : d.2 with
    | false =>
      rw [bit] at bitReg hd'
      exact .ite_false bitReg (.assign hd')
    | true =>
      rw [bit] at bitReg hd'
      exact .ite_true bitReg (by decide) (.assign hd')
  have index : (Expr.reg 690).eval w u = some d.1.val := edgeReg
  have b : (Expr.reg 691).eval w u = some d.2.toNat := bitReg
  have head : (Expr.reg 692).eval w u = some (G.head d).val := by
    simp [u,readDartState,show (G.head d).val < 2^w by omega]
  have tail : (Expr.reg 686).eval w u = some x.val := by
    simp [u,readDartState,tailReg,show x.val < 2^w by omega]
  have timeStamp : stamp.eval w u = some (x.val+1) :=
    (eval_op tail (eval_const (show 1 < 2^w by omega))).trans (binop_add (by omega))
  have cmp := (eval_op (bop:=.eq) head tail).trans (binop_eq (by omega : 1 < 2^w))
  have cmpEq : (Expr.op .eq (.reg 692) (.reg 686)).eval w u =
      some (if G.head d = x then 1 else 0) := by simpa only [Fin.ext_iff] using cmp
  have readOld : (Expr.read 657 (.reg 692)).eval w u = some old := eval_read head stampAt (by omega)
  have miss : unseen.eval w u = some (if old < x.val+1 then 1 else 0) :=
    (eval_op readOld timeStamp).trans (binop_lt (by omega))
  have result : output.eval w u = some (value G x d old) := by
    have otherEq : notLoop.eval w u = some (1-(if G.head d = x then 1 else 0)) :=
      (eval_op (eval_const (show 1 < 2^w by omega)) cmpEq).trans (checkWord_of_lt (by omega))
    rw [output,eval_op otherEq miss]
    by_cases loop : G.head d = x <;> by_cases seen : old < x.val+1 <;>
      simp [BinOp.eval,BinOp.raw,value,loop,seen,show 1 < 2^w by omega,show 0 < 2^w by omega]
  obtain ⟨time,putExec,tm⟩ : ∃ time, Exec w put u v time ∧ time ≤ 15 := by
    cases bit : d.2 with
    | true =>
      rw [bit] at b
      have same : v = u := by simp [v,readFlagsState,bit,u]
      exact ⟨2,same.symm ▸ Exec.ite_true b (by decide) (.skip _),by decide⟩
    | false =>
      rw [bit] at b
      have same : v = u.writeArr 650 d.1.val (value G x d old) := by simp [v,readFlagsState,bit,u]
      exact ⟨15,same.symm ▸ Exec.ite_false b (.write index result (flagSize.symm ▸ z)),le_rfl⟩
  have regV : v.regs = u.regs := by simp [v,u,readFlagsState]; split <;> rfl
  have arrV : v.arrs 657 = s.arrs 657 := by
    unfold v readFlagsState
    split <;> simp [readDartState]
  have set : Exec w (.write 657 (.reg 692) stamp) v (scanState s G x d old) 5 :=
    .write (by rw [Expr.eval,regV]; exact head)
      (by simp only [stamp,Expr.eval,regV] at timeStamp ⊢; exact timeStamp)
      (by rw [arrV,stampSize]; exact hd)
  refine ⟨_,fetch.seq ((Exec.assign edge).seq ((Exec.assign sign).seq (getHead.seq (putExec.seq set)))),?_⟩
  change 5+(4+(4+(4+(time+5)))) ≤ 40
  omega

private theorem seen_succ (x : Fin (n+1)) (j : Fin (bucket G x).length) (y : Fin (n+1)) :
    Seen G x (j.val+1) y ↔ Seen G x j.val y ∨ G.head (decode (bucket G x)[j.val]) = y := by
  constructor
  · rintro ⟨i,hi,lt,h⟩
    by_cases before : i < j.val
    · exact .inl ⟨i,hi,before,h⟩
    · have eq : i = j.val := by omega
      subst i
      exact .inr h
  · rintro (⟨i,hi,lt,h⟩|h)
    · exact ⟨i,hi,by omega,h⟩
    · exact ⟨j.val,j.isLt,by omega,h⟩

private def FlagAt (G : Rotation n e f) (s : State) (i : Fin e) : Prop :=
  (s.arrs 650)[i.val]? = some (decide (G.primary i)).toNat

private def Recorded (G : Rotation n e f) (x : Fin (n+1)) (j : ℕ) (s : State) : Prop :=
  ∀ i : Fin e, ((G.tail (i,false)).val < x.val ∨
    G.tail (i,false) = x ∧ ∃ (p : ℕ) (hp : p < (bucket G x).length),
      p < j ∧ (bucket G x)[p] = number (i,false)) → FlagAt G s i

private def Stamps (G : Rotation n e f) (x : Fin (n+1)) (j : ℕ) (s : State) : Prop :=
  ∀ y : Fin (n+1), ∃ old, (s.arrs 657)[y.val]? = some old ∧
    old ≤ x.val+1 ∧ (old = x.val+1 ↔ Seen G x j y)

private theorem state_flags (x : Fin (n+1)) (d : Plane.Dart e) (old : ℕ) :
    (scanState s G x d old).arrs 650 =
      if d.2 then s.arrs 650 else (s.arrs 650).set d.1.val (value G x d old) := by
  cases bit : d.2 <;> simp [scanState,readFlagsState,readDartState,bit]

private theorem state_stamps (x : Fin (n+1)) (d : Plane.Dart e) (old : ℕ) :
    (scanState s G x d old).arrs 657 = (s.arrs 657).set (G.head d).val (x.val+1) := by
  cases bit : d.2 <;> simp [scanState,readFlagsState,readDartState,bit]

private theorem state_keep (x : Fin (n+1)) (d : Plane.Dart e) (old : ℕ) {a : Arr}
    (notFlag : a ≠ 650) (notStamp : a ≠ 657) :
    (scanState s G x d old).arrs a = s.arrs a := by
  cases bit : d.2 <;> simp [scanState,readFlagsState,readDartState,bit,notFlag,notStamp]

private theorem state_regs (x : Fin (n+1)) (d : Plane.Dart e) (old : ℕ) {r : Reg}
    (outside : r < 689 ∨ 692 < r) : (scanState s G x d old).regs r = s.regs r := by
  have neq (j : ℕ) (lo : 689 ≤ j) (hi : j ≤ 692) : r ≠ j :=
    outside.elim (fun h => (Nat.lt_of_lt_of_le h lo).ne) (fun h => (Nat.lt_of_le_of_lt hi h).ne.symm)
  cases bit : d.2 <;> simp [scanState,readFlagsState,readDartState,bit,
    neq 689 (by decide) (by decide),neq 690 (by decide) (by decide),
    neq 691 (by decide) (by decide),neq 692 (by decide) (by decide)]

private theorem extend_stamps (x : Fin (n+1)) (j : Fin (bucket G x).length)
    (old : ℕ) (before : Stamps G x j.val s) (len : (s.arrs 657).length = n+1) :
    Stamps G x (j.val+1) (scanState s G x (decode (bucket G x)[j.val]) old) := by
  let d := decode (bucket G x)[j.val]
  intro y
  rw [state_stamps,seen_succ]
  by_cases same : G.head d = y
  · subst y
    exact ⟨x.val+1,List.getElem?_set_self (len.symm ▸ (G.head d).isLt),le_rfl,by simp [d]⟩
  · obtain ⟨z,hz,bound,iff⟩ := before y
    rw [List.getElem?_set_ne (fun eq => same (Fin.ext eq))]
    exact ⟨z,hz,bound,by simpa only [show G.head (decode (bucket G x)[j.val]) ≠ y from same,or_false] using iff⟩

private theorem extend_recorded (x : Fin (n+1)) (j : Fin (bucket G x).length)
    (old : ℕ) (bound : old ≤ x.val+1)
    (stampMatches : old = x.val+1 ↔ Seen G x j.val (G.head (decode (bucket G x)[j.val])))
    (before : Recorded G x j.val s) (len : (s.arrs 650).length = e) :
    Recorded G x (j.val+1) (scanState s G x (decode (bucket G x)[j.val]) old) := by
  let d := decode (bucket G x)[j.val]
  have tail : G.tail d = x := by
    have mem : (bucket G x)[j.val] ∈ bucket G x := List.getElem_mem j.isLt
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  intro i hi
  by_cases isNow : d = (i,false)
  · have bit : d.2 = false := congrArg Prod.snd isNow
    have edge : d.1 = i := congrArg Prod.fst isNow
    rw [FlagAt,state_flags,bit]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [edge,List.getElem?_set_self (len.symm ▸ i.isLt)]
    have code : (bucket G x)[j.val] = number (i,false) := (number_decode _).symm.trans (congrArg number isNow)
    have p : G.primary i ↔ G.head d ≠ x ∧ old < x.val+1 := by
      have hit : old < x.val+1 ↔ ¬Seen G x j.val (G.head d) :=
        ⟨fun lt h => (Nat.ne_of_lt lt) (stampMatches.mpr h),
          fun no => Nat.lt_of_le_of_ne bound (fun eq => no (stampMatches.mp eq))⟩
      rw [hit,isNow]
      exact primary_at x j i (by simpa only [isNow] using tail) code
    simpa only [d,value] using congrArg (fun b : Bool => some b.toNat)
      (decide_eq_decide.mpr p).symm
  · have earlier : (G.tail (i,false)).val < x.val ∨ G.tail (i,false) = x ∧
        ∃ (j' : ℕ) (hj' : j' < (bucket G x).length), j' < j.val ∧ (bucket G x)[j'] = number (i,false) := by
      rcases hi with h|⟨tailI,l,hl,lt,eq⟩
      · exact .inl h
      · by_cases before : l < j.val
        · exact .inr ⟨tailI,l,hl,before,eq⟩
        · have same : l = j.val := by omega
          subst l
          exact (isNow (by dsimp [d]; rw [eq]; exact decode_number _)).elim
    have h := before i earlier
    rw [FlagAt,state_flags]
    cases bit : d.2
    · have no : d.1.val ≠ i.val := by
        intro eq
        exact isNow (Prod.ext (Fin.ext eq) bit)
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [List.getElem?_set_ne no]
      exact h
    · exact h

private structure BucketAt (G : Rotation n e f) (x : Fin (n+1)) (s : State) : Prop where
  count : (s.arrs 652)[x.val]? = some (bucket G x).length
  start : (s.arrs 653)[x.val]? = some (Buckets.start (key G) x)
  item : ∀ j : Fin (bucket G x).length,
    (s.arrs 654)[Buckets.start (key G) x+j.val]? = some (bucket G x)[j.val].val

private theorem scanBucket_exec (ends : Endpoints s G) (width : n+1+2*e+100 < 2^w)
    (x : Fin (n+1)) (atBucket : BucketAt G x s) (cursor : s.regs 686 = x.val)
    (flags : (s.arrs 650).length = e) (stamps : (s.arrs 657).length = n+1)
    (marked : Recorded G x 0 s) (seen : Stamps G x 0 s) :
    ∃ t time, Exec w scanBucket s t time ∧ time ≤ 9+48*(bucket G x).length ∧
      (t.arrs 650).length = e ∧ (t.arrs 657).length = n+1 ∧
      Recorded G x (bucket G x).length t ∧ Stamps G x (bucket G x).length t ∧
      (∀ a : Arr, a ≠ 650 → a ≠ 657 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r < 687 ∨ 692 < r → t.regs r = s.regs r := by
  let count := (bucket G x).length
  let offset := Buckets.start (key G) x
  let a := s.setReg 688 offset
  let initial := a.setReg 687 0
  have total : offset+count ≤ 2*e := Buckets.bucket_room (key G) x
  have readX : (Expr.reg 686).eval w s = some x.val := by
    simp [cursor,x.isLt.trans (show n+1 < 2^w by omega)]
  have start : Exec w (.assign 688 (.read 653 (.reg 686))) s a 3 :=
    .assign (eval_read readX atBucket.start (by omega))
  have zero : Exec w (.assign 687 (.const 0)) a initial 2 := exec_setc (by omega)
  let I j u := u.regs 687 = j ∧ u.regs 688 = offset ∧ (u.arrs 650).length = e ∧
    (u.arrs 657).length = n+1 ∧ Recorded G x j u ∧ Stamps G x j u ∧
    (∀ a : Arr, a ≠ 650 → a ≠ 657 → u.arrs a = s.arrs a) ∧
    ∀ r : Reg, r < 687 ∨ 692 < r → u.regs r = s.regs r
  have init : I 0 initial := by
    refine ⟨rfl,rfl,flags,stamps,marked,seen,fun _ _ _ => rfl,?_⟩
    intro r h
    have n687 : r ≠ 687 := h.elim Nat.ne_of_lt (fun h => (Nat.lt_of_le_of_lt (by decide : 687 ≤ 692) h).ne.symm)
    have n688 : r ≠ 688 := h.elim (fun h => (Nat.lt_of_lt_of_le h (by decide : 687 ≤ 688)).ne)
      (fun h => (Nat.lt_of_le_of_lt (by decide : 688 ≤ 692) h).ne.symm)
    simp [initial,a,n687,n688]
  have test (j) (_ : j ≤ count) (u : State) (h : I j u) :
      u.regs 687 = j ∧ (Expr.read 652 (.reg 686)).eval w u = some count := by
    obtain ⟨cursor',_,_,_,_,_,arrays,regs⟩ := h
    have xword : (Expr.reg 686).eval w u = some x.val := by
      rw [Expr.eval,regs 686 (.inl (by decide))]
      exact readX
    exact ⟨cursor',eval_read xword (by rw [arrays 652 (by decide) (by decide)]; exact atBucket.count)
      (by omega)⟩
  have body : ∀ j < count, ⦃I j⦄[w] scanDart
      ⦃fun u => I (j+1) (u.setReg 687 (j+1)) ∧ u.regs 687 = j⦄ ≤ fun _ => 40 := by
    rintro j hj u ⟨position,base,fLen,sLen,marked,stampMem,arrays,regs⟩
    let i : Fin count := ⟨j,hj⟩
    let d := decode (bucket G x)[i.val]
    obtain ⟨old,rOld,small,matchOld⟩ := stampMem (G.head d)
    let t := scanState u G x d old
    have item : (u.arrs 654)[offset+j]? = some (idx d) := by
      rw [arrays 654 (by decide) (by decide),show idx d = (bucket G x)[i.val].val from idx_decode _]
      exact atBucket.item i
    have endsU : Endpoints u G := by
      refine ⟨(regs _ (.inl (by decide))).trans ends.1,?_⟩
      rintro ⟨k,_|_⟩
      · change (u.arrs 36)[k.val]? = some (G.tail (k,false)).val
        rw [arrays 36 (by decide) (by decide)]
        exact ends.2 (k,false)
      · change (u.arrs 37)[k.val]? = some (G.tail (k,true)).val
        rw [arrays 37 (by decide) (by decide)]
        exact ends.2 (k,true)
    have atX : u.regs 686 = x.val := (regs _ (.inl (by decide))).trans cursor
    obtain ⟨time,go,short⟩ := scanDart_exec endsU width x offset j (by omega) d old
      atX position base item rOld small fLen sLen
    refine ⟨t,time,go,short,⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · exact (state_regs x d old (.inl (by decide))).trans base
    · change (t.arrs 650).length = e
      rw [show t.arrs 650 = _ from state_flags x d old]
      cases d.2 <;> simp [fLen]
    · change (t.arrs 657).length = n+1
      rw [show t.arrs 657 = _ from state_stamps x d old,List.length_set,sLen]
    · exact extend_recorded x i old small matchOld marked fLen
    · exact extend_stamps x i old stampMem sLen
    · intro a nf ns
      exact (state_keep x d old nf ns).trans (arrays a nf ns)
    · intro r h
      have ne : r ≠ 687 := h.elim Nat.ne_of_lt (fun h => (Nat.lt_of_le_of_lt (by decide : 687 ≤ 692) h).ne.symm)
      rw [State.setReg_regs_ne _ _ ne]
      exact (state_regs x d old (h.imp (fun h => Nat.lt_of_lt_of_le h (by decide)) id)).trans (regs r h)
    · exact (state_regs x d old (.inl (by decide))).trans position
  obtain ⟨u,k,loop,time,_,_,fLen,sLen,result,stampRows,arrays,regs⟩ :=
    Triple.forUp_const I count 40 (by omega) (by omega) test body initial init
  change k ≤ 4+count*48 at time
  exact ⟨u,_,start.seq (zero.seq loop),by omega,fLen,sLen,result,stampRows,arrays,regs⟩

private def Finished (G : Rotation n e f) (x : ℕ) (s : State) : Prop :=
  ∀ i : Fin e, (G.tail (i,false)).val < x → FlagAt G s i

private theorem scanProgram_exec (ends : Endpoints s G) (order : s.regs 30 = n+1)
    (grouped : Grouped G s) (width : n+1+2*e+100 < 2^w) :
    ∃ t time, Exec w scanProgram s t time ∧ time ≤ 18*(n+1)+100*e+8 ∧
      (t.arrs 650).length = e ∧ ∀ i : Fin e, FlagAt G t i := by
  let a := s.setArr 650 (List.replicate e 0)
  let b := a.setArr 657 (List.replicate (n+1) 0)
  let initial := b.setReg 686 0
  let I x u := u.regs 686 = x ∧ (u.arrs 650).length = e ∧ (u.arrs 657).length = n+1 ∧
    Finished G x u ∧ (∀ y : Fin (n+1), ∃ old, (u.arrs 657)[y.val]? = some old ∧ old ≤ x) ∧
    (∀ a : Arr, a ≠ 650 → a ≠ 657 → u.arrs a = s.arrs a) ∧
    ∀ r : Reg, r < 686 ∨ 692 < r → u.regs r = s.regs r
  have flags : Exec w (.alloc 650 (.reg 37)) s a (1+e) := .alloc (by simp [ends.1,show e < 2^w by omega])
  have stamps : Exec w (.alloc 657 (.reg 30)) a b (1+(n+1)) :=
    .alloc (by simp [a,order,show n+1 < 2^w by omega])
  have zero : Exec w (.assign 686 (.const 0)) b initial 2 := exec_setc (by omega)
  have boot : I 0 initial := by
    refine ⟨rfl,by simp [initial,b,a],by simp [initial,b],fun _ h => (Nat.not_lt_zero _ h).elim,?_,?_,?_⟩
    · intro y
      exact ⟨0,by simp [initial,b,y.isLt],le_rfl⟩
    · intro j h₀ h₁
      simp [initial,b,a,h₀,h₁]
    · intro r h
      have ne : r ≠ 686 := h.elim Nat.ne_of_lt (fun h => (Nat.lt_of_le_of_lt (by decide : 686 ≤ 692) h).ne.symm)
      simp [initial,b,a,ne]
  have test (x) (_ : x ≤ n+1) (u : State) (h : I x u) :
      u.regs 686 = x ∧ (Expr.reg 30).eval w u = some (n+1) := by
    obtain ⟨cursor,_,_,_,_,_,regs⟩ := h
    exact ⟨cursor,by simp [(regs 30 (.inl (by decide))).trans order,show n+1 < 2^w by omega]⟩
  let length (x : ℕ) := if h : x < n+1 then (bucket G ⟨x,h⟩).length else 0
  let fee (x : ℕ) := 9+48*length x
  have body : ∀ x < n+1, ⦃I x⦄[w] scanBucket
      ⦃fun t => I (x+1) (t.setReg 686 (x+1)) ∧ t.regs 686 = x⦄ ≤ fun _ => fee x := by
    rintro x hx u ⟨cursor,fLen,sLen,finished,stampMem,arrays,regs⟩
    let v : Fin (n+1) := ⟨x,hx⟩
    have endsU : Endpoints u G := by
      refine ⟨(regs _ (.inl (by decide))).trans ends.1,?_⟩
      rintro ⟨i,_|_⟩
      · change (u.arrs 36)[i.val]? = some (G.tail (i,false)).val
        rw [arrays 36 (by decide) (by decide)]
        exact ends.2 (i,false)
      · change (u.arrs 37)[i.val]? = some (G.tail (i,true)).val
        rw [arrays 37 (by decide) (by decide)]
        exact ends.2 (i,true)
    have input : BucketAt G v u := by
      refine ⟨?_,?_,?_⟩
      · rw [arrays 652 (by decide) (by decide)]
        exact grouped.count v
      · rw [arrays 653 (by decide) (by decide)]
        exact grouped.starts v
      · intro j
        rw [arrays 654 (by decide) (by decide)]
        exact grouped.item v j
    have marked : Recorded G v 0 u := by
      rintro i (old|⟨_,_,_,lt,_⟩)
      · exact finished i old
      · omega
    have start : Stamps G v 0 u := by
      intro y
      obtain ⟨l,h,b⟩ := stampMem y
      refine ⟨l,h,by dsimp [v]; omega,?_⟩
      constructor
      · intro eq
        dsimp [v] at eq
        omega
      · rintro ⟨_,_,bad,_⟩
        omega
    obtain ⟨t,time,run,tm,fLen',sLen',done,stampRows,kept,keepR⟩ :=
      scanBucket_exec endsU width v input cursor fLen sLen marked start
    refine ⟨t,time,run,?_ ,⟨rfl,fLen',sLen',?_,?_,?_,?_⟩,(keepR _ (.inl (by decide))).trans cursor⟩
    · simpa only [fee,length,dite_eq_left hx] using tm
    · intro i hi
      have h : (G.tail (i,false)).val < x+1 := hi
      by_cases before : (G.tail (i,false)).val < x
      · exact done i (.inl before)
      · have same : G.tail (i,false) = v := Fin.ext (by dsimp [v]; omega)
        have mem : number (i,false) ∈ bucket G v := by simp [Buckets.bucket,key,same]
        obtain ⟨l,hl,eq⟩ := List.mem_iff_getElem.mp mem
        exact done i (.inr ⟨same,l,hl,hl,eq⟩)
    · intro y
      obtain ⟨old,atY,small,_⟩ := stampRows y
      exact ⟨old,atY,small⟩
    · intro a h₀ h₁
      exact (kept a h₀ h₁).trans (arrays a h₀ h₁)
    · intro r out
      have ne : r ≠ 686 := out.elim Nat.ne_of_lt (fun h => (Nat.lt_of_le_of_lt (by decide : 686 ≤ 692) h).ne.symm)
      exact (State.setReg_regs_ne _ _ ne).trans
        ((keepR r (out.imp (fun h => Nat.lt_of_lt_of_le h (by decide)) id)).trans (regs r out))
  obtain ⟨t,k,go,tm,_,len,_,done,_,_,_⟩ :=
    Triple.forUp_sum I (n+1) fee (by omega) (by omega) test body initial boot
  have sumLen : (∑ x ∈ Finset.range (n+1), length x) = 2*e := by
    have sum := Buckets.total_buckets (key G) (2*e) le_rfl
    simp only [Buckets.bucket_full] at sum
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Finset.sum_congr rfl fun x _ => by
      change (if h : x.val < n+1 then (bucket G ⟨x.val,h⟩).length else 0) =
        (bucket G x).length
      rw [dite_eq_left x.isLt]).trans sum
  have work : k ≤ 3+16*(n+1)+96*e := by
    change k ≤ 3+∑ j ∈ Finset.range (n+1), (7+fee j) at tm
    have form (j : ℕ) : 7+fee j = 16+48*length j := by unfold fee; omega
    simp only [form,Finset.sum_add_distrib,← Finset.mul_sum,sumLen,Finset.sum_const,Finset.card_range] at tm
    simp only [nsmul_eq_mul] at tm
    simp only [Nat.cast_id] at tm
    omega
  refine ⟨t,_,flags.seq (stamps.seq (zero.seq go)),by omega,len,?_⟩
  exact fun i => done i (G.tail (i,false)).isLt

/-- Keep the first nonloop edge of each bundle of parallel edges.
The scratch arrays and registers are confined to the primary workspace. -/
theorem ram_primary (order : s.regs 30 = n+1) (ends : Endpoints s G)
    (width : n+1+2*e+100 < 2^w) :
    ∃ t time, Exec w program s t time ∧ time ≤ 350*(n+1+e+1) ∧
      (t.arrs 650).length = e ∧ (∀ i : Fin e, (t.arrs 650)[i.val]? = some (decide (G.primary i)).toNat) ∧
      (∀ a : Arr, a < 650 ∨ 657 < a → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r < 680 ∨ 692 < r → t.regs r = s.regs r := by
  obtain ⟨u,j,keys,tm₁,number,read,arrays,regs⟩ := tailKeys_exec ends width
  have orderU := (regs 30 (by decide) (by decide)).trans order
  obtain ⟨v,k,group,tm₂,grouped,bArray,bRegs⟩ := bucketProgram_exec orderU number read width
  have orderV := (bRegs 30 (.inl (by decide))).trans orderU
  have endV : Endpoints v G := by
    refine ⟨(bRegs 37 (.inl (by decide))).trans ((regs 37 (by decide) (by decide)).trans ends.1),?_⟩
    rintro ⟨i,_|_⟩
    · change (v.arrs 36)[i.val]? = some (G.tail (i,false)).val
      rw [(bArray 36 (.inl (by decide))).trans (arrays 36 (by decide))]
      exact ends.2 (i,false)
    · change (v.arrs 37)[i.val]? = some (G.tail (i,true)).val
      rw [(bArray 37 (.inl (by decide))).trans (arrays 37 (by decide))]
      exact ends.2 (i,true)
  obtain ⟨t,l,scan,tm₃,len,mask⟩ := scanProgram_exec endV orderV grouped width
  have run : Exec w program s t (j+(k+l)) := keys.seq (group.seq scan)
  refine ⟨t,_,run,by omega,len,mask,?_,?_⟩
  · intro a out
    apply run.arrs_eq_of_not_mem_writtenArrs
    have safe : ∀ j ∈ program.writtenArrs, 650 ≤ j ∧ j ≤ 657 := by decide
    exact fun m => out.elim (fun h => (Nat.not_le_of_lt h) (safe a m).1)
      (fun h => (Nat.not_le_of_lt h) (safe a m).2)
  · intro r out
    apply run.regs_eq_of_not_mem_writtenRegs
    have safe : ∀ j ∈ program.writtenRegs, 680 ≤ j ∧ j ≤ 692 := by decide
    exact fun m => out.elim (fun h => (Nat.not_le_of_lt h) (safe r m).1)
      (fun h => (Nat.not_le_of_lt h) (safe r m).2)

end DFlat.Ram.Primary
