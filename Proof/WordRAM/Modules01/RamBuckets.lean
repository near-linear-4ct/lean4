import RamBucketOffsets
import RamCompact

/-! Place items in their key's half-open bucket interval. Increasing
per-bucket cursors give stable slices and a direct inverse position map. -/

namespace DFlat.Ram.Buckets
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {N k w : Nat} {key : Fin k → Fin N} {s : State}

structure Grouped (key : Fin k → Fin N) (s : State) : Prop where
  countLength : (s.arrs 620).length = N
  startLength : (s.arrs 621).length = N
  itemsLength : (s.arrs 622).length = k
  inverseLength : (s.arrs 623).length = k
  count : ∀ x : Fin N, (s.arrs 620)[x.val]? = some (bucket key x).length
  starts : ∀ x : Fin N, (s.arrs 621)[x.val]? = some (start key x)
  item : ∀ (x : Fin N) (j : Fin (bucket key x).length),
    (s.arrs 622)[start key x+j.val]? = some (bucket key x)[j.val].val
  inverse : ∀ (x : Fin N) (j : Fin (bucket key x).length),
    (s.arrs 623)[(bucket key x)[j.val].val]? = some (start key x+j.val)

private def scatterStep (src : Arr) : Cmd :=
  .seq (.assign 624 (.read src (.reg 621)))
    (.seq (.assign 625 (.read 624 (.reg 624)))
      (.seq (.write 622 (.reg 625) (.reg 621))
        (.seq (.write 623 (.reg 621) (.reg 625))
          (.write 624 (.reg 624) (.op .add (.reg 625) (.const 1))))))

private def bucketScatter (src : Arr) : Cmd :=
  .seq (.alloc 622 (.reg 620)) (.seq (.alloc 623 (.reg 620))
    (.seq (.assign 621 (.const 0)) (forUp 621 (.reg 620) (scatterStep src))))

def groupProgram (src : Arr) : Cmd := .seq (countBuckets src) (.seq bucketOffsets (bucketScatter src))

private def scattered (s : State) (i : Fin k) (x : Fin N) (pos : Nat) : State :=
  ((((s.setReg 624 x.val).setReg 625 pos).writeArr 622 pos i.val).writeArr 623 i.val pos).writeArr
    624 x.val (pos+1)

private theorem scatter_exec {src : Arr} (i : Fin k) (x : Fin N) (pos : Nat)
    (width : N+k+100 < 2^w) (cursor : s.regs 621 = i.val) (input : (s.arrs src)[i.val]? = some x.val)
    (target : (s.arrs 624)[x.val]? = some pos) (posFit : pos < k)
    (itemLength : (s.arrs 622).length = k) (invLength : (s.arrs 623).length = k)
    (cursorLength : (s.arrs 624).length = N) : Exec w (scatterStep src) s (scattered s i x pos) 17 := by
  let a := s.setReg 624 x.val
  let b := a.setReg 625 pos
  let c := b.writeArr 622 pos i.val
  let d := c.writeArr 623 i.val pos
  have iFit : i.val < 2^w := i.isLt.trans (by omega)
  have xFit : x.val < 2^w := x.isLt.trans (by omega)
  have addrFit : pos < 2^w := posFit.trans (by omega)
  have index : (Expr.reg 621).eval w s = some i.val := by simp [cursor,iFit]
  have addr : (Expr.reg 624).eval w a = some x.val := by simp [a,xFit]
  have posRead : (Expr.reg 625).eval w b = some pos := by simp [b,addrFit]
  have selectKey : Exec w (.assign 624 (.read src (.reg 621))) s a 3 :=
    .assign (eval_read index input xFit)
  have selectSlot : Exec w (.assign 625 (.read 624 (.reg 624))) a b 3 :=
    .assign (eval_read addr target addrFit)
  have putItem : Exec w (.write 622 (.reg 625) (.reg 621)) b c 3 :=
    .write posRead index (itemLength.symm ▸ posFit)
  have putInverse : Exec w (.write 623 (.reg 621) (.reg 625)) c d 3 :=
    .write index posRead (by simp [c,b,a,invLength])
  have plus : (Expr.op .add (.reg 625) (.const 1)).eval w d = some (pos+1) :=
    (eval_op posRead (eval_const (by omega))).trans (binop_add (by omega))
  have next : Exec w (.write 624 (.reg 624) (.op .add (.reg 625) (.const 1))) d (scattered s i x pos) 5 :=
    .write addr plus (by simp [d,c,b,a,cursorLength])
  exact selectKey.seq (selectSlot.seq (putItem.seq (putInverse.seq next)))

private def scatterSlot (key : Fin k → Fin N) (i : Fin k) : Nat :=
  start key (key i) + (bucketPrefix key i.val (key i)).length

private theorem scatter_inside (key : Fin k → Fin N) (i : Fin k) :
    scatterSlot key i < start key (key i)+(bucket key (key i)).length := by
  have step := congrArg List.length (bucket_succ key i (key i))
  simp only [ite_true, List.length_append, List.length_singleton] at step
  have bound := bucketPrefix_mono key (key i) (show i.val+1 ≤ k from i.isLt)
  change (bucketPrefix key (i.val+1) (key i)).length ≤ (bucketPrefix key k (key i)).length at bound
  rw [bucket_full] at bound
  dsimp [scatterSlot]
  omega

private theorem scatter_room (key : Fin k → Fin N) (i : Fin k) : scatterSlot key i < k :=
  (scatter_inside key i).trans_le (bucket_room key (key i))

private theorem old_slot_ne (key : Fin k → Fin N) (i : Fin k) (x : Fin N)
    (j : Fin (bucketPrefix key i.val x).length) : scatterSlot key i ≠ start key x+j.val := by
  by_cases same : x = key i
  · subst x
    have := j.isLt
    dsimp [scatterSlot]
    omega
  · have xBefore : start key x+j.val < start key x+(bucket key x).length := by
      apply Nat.add_lt_add_left
      exact j.isLt.trans_le (by simpa only [bucket_full] using bucketPrefix_mono key x i.isLt.le)
    rcases Nat.lt_or_gt_of_ne (mt Fin.ext same) with less | more
    · have cut := bucket_before key (x := x) (y := key i) less
      dsimp [scatterSlot]
      omega
    · have cut := bucket_before key (x := key i) (y := x) more
      have inside := scatter_inside key i
      omega

private def BucketWrites (key : Fin k → Fin N) (i : Nat) (s : State) : Prop :=
  ∀ (x : Fin N) (j : Fin (bucketPrefix key i x).length),
    (s.arrs 622)[start key x+j.val]? = some (bucketPrefix key i x)[j.val].val ∧
    (s.arrs 623)[(bucketPrefix key i x)[j.val].val]? = some (start key x+j.val)

private theorem extend_writes (key : Fin k → Fin N) (i : Fin k)
    (items : (s.arrs 622).length = k) (inverse : (s.arrs 623).length = k) (before : BucketWrites key i.val s) :
    BucketWrites key (i.val+1) (scattered s i (key i) (scatterSlot key i)) := by
  let pos := scatterSlot key i
  let t := scattered s i (key i) pos
  have itemArray : t.arrs 622 = (s.arrs 622).set pos i.val := by simp [t,scattered]
  have inverseArray : t.arrs 623 = (s.arrs 623).set i.val pos := by simp [t,scattered]
  have older (x : Fin N) (j : Fin (bucketPrefix key i.val x).length) :
      (t.arrs 622)[start key x+j.val]? = some (bucketPrefix key i.val x)[j.val].val ∧
      (t.arrs 623)[(bucketPrefix key i.val x)[j.val].val]? = some (start key x+j.val) := by
    have index : (bucketPrefix key i.val x)[j.val].val < i.val :=
      Physical.survivingPrefix_member (flags := fun a => key a == x) (List.getElem_mem j.isLt)
    rw [itemArray,inverseArray,List.getElem?_set_ne (old_slot_ne key i x j),List.getElem?_set_ne (Nat.ne_of_gt index)]
    exact before x j
  intro x j
  have eq := bucket_succ key i x
  by_cases matchKey : key i = x
  · subst x
    rw [ite_eq_left rfl] at eq
    by_cases earlier : j.val < (bucketPrefix key i.val (key i)).length
    · let old : Fin (bucketPrefix key i.val (key i)).length := ⟨j.val,earlier⟩
      have word : (bucketPrefix key (i.val+1) (key i))[j.val] = (bucketPrefix key i.val (key i))[old.val] := by
        have atJ := congrArg (fun l : List (Fin k) => l[j.val]?) eq
        rw [List.getElem?_eq_getElem j.isLt,List.getElem?_append_left earlier,List.getElem?_eq_getElem earlier] at atJ
        exact Option.some.inj atJ
      rw [word]
      exact older _ old
    · have bound : j.val < (bucketPrefix key i.val (key i)).length+1 := by
        simpa only [eq,List.length_append,List.length_singleton] using j.isLt
      have last : j.val = (bucketPrefix key i.val (key i)).length := by omega
      have word : (bucketPrefix key (i.val+1) (key i))[j.val] = i := by
        have atJ := congrArg (fun l : List (Fin k) => l[j.val]?) eq
        rw [List.getElem?_eq_getElem j.isLt,List.getElem?_append_right (by omega)] at atJ
        have zero : j.val-(bucketPrefix key i.val (key i)).length = 0 := by omega
        rw [zero] at atJ
        exact Option.some.inj atJ
      rw [word,last]
      change (t.arrs 622)[pos]? = some i.val ∧ (t.arrs 623)[i.val]? = some pos
      rw [itemArray,inverseArray,List.getElem?_set_self (items.symm ▸ scatter_room key i),
        List.getElem?_set_self (inverse.symm ▸ i.isLt)]
      exact ⟨rfl,rfl⟩
  · rw [ite_eq_right matchKey,List.append_nil] at eq
    have lt : j.val < (bucketPrefix key i.val x).length := by simpa only [eq] using j.isLt
    let old : Fin (bucketPrefix key i.val x).length := ⟨j.val,lt⟩
    have word : (bucketPrefix key (i.val+1) x)[j.val] = (bucketPrefix key i.val x)[old.val] := by
      have atJ := congrArg (fun l : List (Fin k) => l[j.val]?) eq
      rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem lt] at atJ
      exact Option.some.inj atJ
    rw [word]
    exact older x old

private theorem ram_bucket_scatter {src : Arr} (order : s.regs 30 = N) (count : s.regs 620 = k)
    (data : ∀ i : Fin k, (s.arrs src)[i.val]? = some (key i).val)
    (itemsNe : src ≠ 622) (inverseNe : src ≠ 623) (cursorsNe : src ≠ 624)
    (starts : BucketStarts key s) (width : N+k+100 < 2^w) :
    ∃ t time, Exec w (bucketScatter src) s t time ∧ time ≤ 26*k+7 ∧
      (t.arrs 622).length = k ∧ (t.arrs 623).length = k ∧ BucketWrites key k t ∧
      (∀ a : Arr, a ≠ 622 → a ≠ 623 → a ≠ 624 → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 621 → r ≠ 624 → r ≠ 625 → t.regs r = s.regs r := by
  let a := s.setArr 622 (List.replicate k 0)
  let b := a.setArr 623 (List.replicate k 0)
  let initial := b.setReg 621 0
  let Inv (j : Nat) (u : State) : Prop :=
    u.regs 621 = j ∧ (u.arrs 622).length = k ∧ (u.arrs 623).length = k ∧ (u.arrs 624).length = N ∧
      (∀ x : Fin N, (u.arrs 624)[x.val]? = some (start key x+(bucketPrefix key j x).length)) ∧
      BucketWrites key j u ∧ (∀ a : Arr, a ≠ 622 → a ≠ 623 → a ≠ 624 → u.arrs a = s.arrs a) ∧
      ∀ r : Reg, r ≠ 621 → r ≠ 624 → r ≠ 625 → u.regs r = s.regs r
  have ready : Inv 0 initial := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [initial,b,a]
    · simp [initial,b]
    · simp [initial,b,a,starts.cursorLength]
    · intro x; simpa [initial,b,a,bucketPrefix] using starts.cursors x
    · intro x j
      have impossible : j.val < 0 := by simpa [bucketPrefix] using j.isLt
      omega
    · intro j h₁ h₂ _; simp [initial,b,a,h₁,h₂]
    · intro r h₁ _ _; simp [initial,b,a,h₁]
  have kFit : k < 2^w := by omega
  have test (j : Nat) (_ : j ≤ k) (u : State) (h : Inv j u) :
      u.regs 621 = j ∧ (Expr.reg 620).eval w u = some k := by
    exact ⟨h.1,by simp [(h.2.2.2.2.2.2.2 620 (by decide) (by decide) (by decide)).trans count,kFit]⟩
  have body : ∀ i < k, ⦃Inv i⦄[w] scatterStep src
      ⦃fun t => Inv (i+1) (t.setReg 621 (i+1)) ∧ t.regs 621 = i⦄ ≤ fun _ => 17 := by
    rintro i hi u ⟨cursor,itemLength,invLength,cursorLength,cursors,before,arrays,regs⟩
    let j : Fin k := ⟨i,hi⟩
    let dst := scatterSlot key j
    let t := scattered u j (key j) dst
    have input : (u.arrs src)[i]? = some (key j).val := by rw [arrays src itemsNe inverseNe cursorsNe]; exact data j
    have pos : (u.arrs 624)[(key j).val]? = some dst := cursors (key j)
    have go := scatter_exec (src := src) j (key j) dst width cursor input pos (scatter_room key j)
      itemLength invLength cursorLength
    have write := extend_writes key j itemLength invLength before
    refine ⟨t,17,go,le_rfl,⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩,cursor⟩
    · simp [t,scattered,itemLength]
    · simp [t,scattered,invLength]
    · simp [t,scattered,cursorLength]
    · intro x
      change (t.arrs 624)[x.val]? = some (start key x+(bucketPrefix key (j.val+1) x).length)
      have cells : t.arrs 624 = (u.arrs 624).set (key j).val (dst+1) := by simp [t,scattered]
      rw [cells,bucket_succ]
      by_cases same : key j = x
      · subst x
        rw [List.getElem?_set_self (cursorLength.symm ▸ (key j).isLt)]
        simp [dst,scatterSlot,Nat.add_assoc]
      · rw [List.getElem?_set_ne (mt Fin.ext same),cursors x,ite_eq_right same,List.append_nil]
    · exact write
    · intro a h₁ h₂ h₃; simpa [t,scattered,h₁,h₂,h₃] using arrays a h₁ h₂ h₃
    · intro r h₁ h₂ h₃; simpa [t,scattered,h₁,h₂,h₃] using regs r h₁ h₂ h₃
  obtain ⟨t,kTime,loop,time,_,items,inverse,_,_,writes,arrays,regs⟩ :=
    Triple.forUp_const Inv k 17 (by omega) kFit test body _ ready
  have size : (Expr.reg 620).eval w s = some k := by simp [count,kFit]
  have allocA : Exec w (.alloc 622 (.reg 620)) s a (1+k) := .alloc size
  have allocB : Exec w (.alloc 623 (.reg 620)) a b (1+k) := .alloc size
  have reset : Exec w (.assign 621 (.const 0)) b initial 2 := exec_setc (by omega)
  refine ⟨t,_,allocA.seq (allocB.seq (reset.seq loop)),?_,items,inverse,writes,arrays,regs⟩
  change kTime ≤ 3+k*24 at time
  omega

theorem Grouped.slice (h : Grouped key s) (x : Fin N) :
    ((s.arrs 622).drop (start key x)).take (bucket key x).length = (bucket key x).map Fin.val := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (bucket key x).length
  · rw [List.getElem?_take,ite_eq_left hi,List.getElem?_drop,List.getElem?_map,List.getElem?_eq_getElem hi]
    exact h.item x ⟨i,hi⟩
  · rw [List.getElem?_take,ite_eq_right hi,List.getElem?_map,List.getElem?_eq_none (by omega)]
    rfl

theorem bucket_disjoint {x y : Fin N} (ne : x ≠ y) {j : Nat}
    (lo : start key x ≤ j) (hi : j < start key x+(bucket key x).length) :
    ¬ (start key y ≤ j ∧ j < start key y+(bucket key y).length) := by
  intro ⟨loY,hiY⟩
  rcases Nat.lt_or_gt_of_ne (mt Fin.ext ne) with lt | gt
  · have := bucket_before key lt
    omega
  · have := bucket_before key gt
    omega

theorem Grouped.locate (h : Grouped key s) (i : Fin k) :
    ∃ j : Fin k, (s.arrs 623)[i.val]? = some j.val ∧ (s.arrs 622)[j.val]? = some i.val ∧
      start key (key i) ≤ j.val ∧ j.val < start key (key i)+(bucket key (key i)).length := by
  have mem : i ∈ bucket key (key i) := by simp [bucket]
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
  let pos : Fin k := ⟨start key (key i)+j, (Nat.add_lt_add_left hj _).trans_le (bucket_room key (key i))⟩
  refine ⟨pos,?_,?_,Nat.le_add_right _ _,Nat.add_lt_add_left hj _⟩
  · have found := h.inverse (key i) ⟨j,hj⟩
    change (s.arrs 623)[(bucket key (key i))[j].val]? = some pos.val at found
    rwa [eq] at found
  · have found := h.item (key i) ⟨j,hj⟩
    change (s.arrs 622)[pos.val]? = some (bucket key (key i))[j].val at found
    rwa [eq] at found

theorem ram_buckets {src : Arr} (key : Fin k → Fin N) (order : s.regs 30 = N) (count : s.regs 620 = k)
    (data : ∀ i : Fin k, (s.arrs src)[i.val]? = some (key i).val) (fresh : src < 620 ∨ 624 < src)
    (width : N+k+100 < 2^w) :
    ∃ t time, Exec w (groupProgram src) s t time ∧ time ≤ 100*(N+k+1) ∧ Grouped key t ∧
      (∀ a : Arr, (a < 620 ∨ 624 < a) → t.arrs a = s.arrs a) ∧
      ∀ r : Reg, (r < 621 ∨ 625 < r) → t.regs r = s.regs r := by
  have outsideArr {a : Arr} (h : a < 620 ∨ 624 < a) (j : Arr) (lo : 620 ≤ j) (hi : j ≤ 624) : a ≠ j :=
    h.elim (fun l => (l.trans_le lo).ne) (fun r => (hi.trans_lt r).ne.symm)
  have outsideReg {r : Reg} (h : r < 621 ∨ 625 < r) (j : Reg) (lo : 621 ≤ j) (hi : j ≤ 625) : r ≠ j :=
    h.elim (fun l => (l.trans_le lo).ne) (fun r => (hi.trans_lt r).ne.symm)
  obtain ⟨a,l,countRun,lTime,counts,countArr,countReg⟩ :=
    ram_bucket_count key order count data (outsideArr fresh 620 (by decide) (by decide)) width
  obtain ⟨b,p,prefixRun,pTime,starts,prefixArr,prefixReg⟩ :=
    ram_bucket_offsets counts ((countReg 30 (by decide)).trans order) width
  have srcB : b.arrs src = s.arrs src :=
    (prefixArr src (outsideArr fresh 621 (by decide) (by decide)) (outsideArr fresh 624 (by decide) (by decide))).trans
      (countArr src (outsideArr fresh 620 (by decide) (by decide)))
  have orderB := (prefixReg 30 (by decide) (by decide)).trans ((countReg 30 (by decide)).trans order)
  have countB := (prefixReg 620 (by decide) (by decide)).trans ((countReg 620 (by decide)).trans count)
  obtain ⟨t,q,scatterRun,qTime,itemLen,invLen,writes,scatterArr,scatterReg⟩ :=
    ram_bucket_scatter orderB countB (fun i => by rw [srcB]; exact data i)
      (outsideArr fresh 622 (by decide) (by decide)) (outsideArr fresh 623 (by decide) (by decide))
      (outsideArr fresh 624 (by decide) (by decide)) starts width
  have countsAt : t.arrs 620 = a.arrs 620 := (scatterArr 620 (by decide) (by decide) (by decide)).trans
    (prefixArr 620 (by decide) (by decide))
  have startsAt : t.arrs 621 = b.arrs 621 := scatterArr 621 (by decide) (by decide) (by decide)
  have stored (x : Fin N) : ∀ j : Fin (bucket key x).length,
      (t.arrs 622)[start key x+j.val]? = some (bucket key x)[j.val].val ∧
      (t.arrs 623)[(bucket key x)[j.val].val]? = some (start key x+j.val) := by
    intro j
    have eq := bucket_full key x
    let p : Fin (bucketPrefix key k x).length := Fin.cast (congrArg List.length eq.symm) j
    have atJ : (bucketPrefix key k x)[p.val] = (bucket key x)[j.val] := List.getElem_of_eq eq p.isLt
    have read := writes x p
    rw [atJ] at read
    exact read
  refine ⟨t,_,countRun.seq (prefixRun.seq scatterRun),by omega,?_,?_,?_⟩
  · refine ⟨by rw [countsAt]; exact counts.capacity, by rw [startsAt]; exact starts.startLength,
      itemLen,invLen,?_,?_,fun x j => (stored x j).1,fun x j => (stored x j).2⟩
    · intro x
      rw [countsAt]
      simpa only [bucket_full] using counts.atCount x
    · intro x
      rw [startsAt]
      exact starts.starts x
  · intro a' h
    have ne (j : Arr) (lo : 620 ≤ j) (hi : j ≤ 624) := outsideArr h j lo hi
    exact (scatterArr a' (ne 622 (by decide) (by decide)) (ne 623 (by decide) (by decide))
      (ne 624 (by decide) (by decide))).trans ((prefixArr a' (ne 621 (by decide) (by decide))
        (ne 624 (by decide) (by decide))).trans (countArr a' (ne 620 (by decide) (by decide))))
  · intro r h
    have ne (j : Reg) (lo : 621 ≤ j) (hi : j ≤ 625) := outsideReg h j lo hi
    exact (scatterReg r (ne 621 (by decide) (by decide)) (ne 624 (by decide) (by decide))
      (ne 625 (by decide) (by decide))).trans ((prefixReg r (ne 622 (by decide) (by decide))
        (ne 623 (by decide) (by decide))).trans (countReg r (ne 621 (by decide) (by decide))))

end DFlat.Ram.Buckets
