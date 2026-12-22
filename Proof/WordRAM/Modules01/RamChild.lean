import RamComplete

/-! Restore a packed child rotation to the work tables and complete it
to a triangulation. The packed arrays and other high arrays remain available
to the caller. -/
namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation

namespace Child
variable {n m f w : ℕ} {R : Rotation n m f} {s : State}

structure Packed (s : State) (R : Rotation n m f) : Prop where
  order : s.regs 151 = n+1
  edges : s.regs 153 = m
  tail : ∀ a : Plane.Dart m,
    (s.arrs (if a.2 then 234 else 233))[a.1.val]? = some (R.tail a).val
  around : ∀ a : Plane.Dart m, (s.arrs 231)[idx a]? = some (idx (R.step (Plane.rev a)))
  step : ∀ a : Plane.Dart m, (s.arrs 232)[idx a]? = some (idx (R.step a))

def counts : Cmd :=
  .seq (.assign 30 (.reg 151))
    (.seq (.assign 37 (.reg 153))
      (.seq (.assign 110 (.op .sub (.op .mul (.const 3) (.reg 30)) (.const 6)))
        (.seq (.assign 111 (.op .mul (.const 2) (.reg 37)))
          (.assign 112 (.op .mul (.const 2) (.reg 110))))))

def loadTable (src dst cnt lim : ℕ) : Cmd :=
  .seq (.alloc dst (.reg lim)) (Reserve.copy src dst cnt)

def restore : Cmd :=
  .seq counts
    (.seq (loadTable 233 36 37 110)
      (.seq (loadTable 234 37 37 110)
        (.seq (loadTable 231 220 111 112) (loadTable 232 221 111 112))))

def initDegrees : Cmd :=
  .seq (.alloc 223 (.reg 30))
    (.seq (.assign 130 (.const 0)) (forUp 130 (.reg 37) Degree.scanEdge))

def program : Cmd :=
  .seq restore (.seq initDegrees (.seq (.assign 106 (.const 0)) Complete.loop))

private theorem counts_spec (packed : Packed s R) (le : m ≤ 3*(n+1)-6)
    (big : 4 ≤ n+1) (word : 6*(n+1) < 2^w) :
    ∃ u, Exec w counts s u 18 ∧ u.arrs = s.arrs ∧
      u.regs 30 = n+1 ∧ u.regs 37 = m ∧ u.regs 110 = 3*(n+1)-6 ∧
      u.regs 111 = 2*m ∧ u.regs 112 = 2*(3*(n+1)-6) := by
  let K := 3*(n+1)-6
  let a := s.setReg 30 (n+1)
  let b := a.setReg 37 m
  let c := b.setReg 110 K
  let d := c.setReg 111 (2*m)
  have start : Exec w (.assign 30 (.reg 151)) s a 2 :=
    Exec.assign (by simp [packed.order,show n+1 < 2^w by omega])
  have live : Exec w (.assign 37 (.reg 153)) a b 2 :=
    Exec.assign (by simp [a,packed.edges,show m < 2^w by omega])
  have vn : (Expr.reg 30).eval w b = some (n+1) := by
    simp [b,a,show n+1 < 2^w by omega]
  have tri := (eval_op (bop := .mul) (eval_const (show 3 < 2^w by omega)) vn).trans
    (checkWord_of_lt (show 3*(n+1) < 2^w by omega))
  have cap := (eval_op (bop := .sub) tri (eval_const (show 6 < 2^w by omega))).trans
    (checkWord_of_lt (show K < 2^w by unfold K;omega))
  have dbl (t : State) (i v : ℕ) (read : t.regs i = v) (h : 2*v < 2^w) :
      (Expr.op .mul (.const 2) (.reg i)).eval w t = some (2*v) :=
    (eval_op (eval_const (show 2 < 2^w by omega))
      (show (Expr.reg i).eval w t = some v by simp [read,show v < 2^w by omega])).trans
      (checkWord_of_lt h)
  have dart := Exec.assign (r := 111) (dbl c 37 m rfl (by omega))
  have full := Exec.assign (r := 112) (dbl d 110 K rfl (by unfold K;omega))
  exact ⟨_,start.seq (live.seq ((Exec.assign (r := 110) cap).seq (dart.seq full))),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem loadTable_spec {src dst cnt lim live cap : ℕ}
    (diff : src ≠ dst) (counter : cnt ≠ 94) (size : s.regs cnt = live)
    (limit : s.regs lim = cap) (room : live ≤ cap) (large : 1 < 2^w) (word : cap < 2^w)
    (data : Reserve.Readable w live (s.arrs src)) :
    ∃ t k, Exec w (loadTable src dst cnt lim) s t k ∧ k ≤ cap+28*live+13 ∧
      (t.arrs dst).length = cap ∧
      (∀ i < live, (t.arrs dst)[i]? = (s.arrs src)[i]?) ∧
      (∀ j, j ≠ dst → t.arrs j = s.arrs j) ∧
      (∀ j, j ≠ 94 → t.regs j = s.regs j) := by
  let u := s.setArr dst (List.replicate cap 0)
  have alloc := Exec.alloc (a := dst)
    (show (Expr.reg lim).eval w s = some cap by simp [limit,word])
  have retain : u.arrs src = s.arrs src := State.setArr_arrs_ne _ _ diff
  obtain ⟨t,k,copy,time,frame,values⟩ := Reserve.copy_spec (s := u) diff counter size large
    (Nat.lt_of_le_of_lt room word) (by rw [retain]; exact data) (by simp [u,room])
  refine ⟨t,_,alloc.seq copy,?_,?_,?_,?_,frame.2.2⟩
  · rw [Expr.cost_reg];omega
  · rw [frame.2.1]; simp [u]
  · intro i hi
    rw [values i hi,retain]
  · intro j ne
    exact (frame.1 j ne).trans (State.setArr_arrs_ne _ _ ne)

private theorem restore_spec (packed : Packed s R) (le : m ≤ 3*(n+1)-6)
    (big : 4 ≤ n+1) (word : 6*(n+1) < 2^w) :
    ∃ t k, Exec w restore s t k ∧ k ≤ 168*m+6*(3*(n+1)-6)+70 ∧ t.regs 30 = n+1 ∧
      Endpoints t R ∧ Arrays t R ∧ Capacity t (3*(n+1)-6) := by
  let K := 3*(n+1)-6
  have hi : 1 < 2^w := by omega
  have small : K < 2^w := by unfold K;omega
  have full : 2*K < 2^w := by unfold K;omega
  have endpoint (b : Bool) : Reserve.Readable w m (s.arrs (if b then 234 else 233)) := by
    intro i h
    exact ⟨_,packed.tail (⟨i,h⟩,b),by have := (R.tail (⟨i,h⟩,b)).isLt;omega⟩
  have turns : Reserve.Readable w (2*m) (s.arrs 231) ∧
      Reserve.Readable w (2*m) (s.arrs 232) := by
    constructor <;> intro i hi <;> obtain ⟨a,rfl⟩ := Reserve.dart_of_idx hi
    · exact ⟨_,packed.around a,by have := Add.bound (R.step (Plane.rev a));omega⟩
    · exact ⟨_,packed.step a,by have := Add.bound (R.step a);omega⟩
  obtain ⟨a,init,arr,v,e,lim,dart,top⟩ := counts_spec packed le big word
  obtain ⟨b,k₁,ex₁,tm₁,len₁,data₁,keep₁,reg₁⟩ :=
    loadTable_spec (s:=a) (src:=233) (dst:=36) (cnt:=37) (lim:=110)
      (by decide) (by decide) e lim le hi small (by rw [arr]; exact endpoint false)
  obtain ⟨c,k₂,ex₂,tm₂,len₂,data₂,keep₂,reg₂⟩ :=
    loadTable_spec (s:=b) (src:=234) (dst:=37) (cnt:=37) (lim:=110) (by decide) (by decide)
      ((reg₁ _ (by decide)).trans e) ((reg₁ _ (by decide)).trans lim) le hi small
      (by rw [keep₁ _ (by decide),arr]; exact endpoint true)
  have toA (j) (ne₁ : j ≠ 36) (ne₂ : j ≠ 37) : c.arrs j = s.arrs j :=
    (keep₂ j ne₂).trans ((keep₁ j ne₁).trans (congrFun arr j))
  have regsB (j) (ne : j ≠ 94) : c.regs j = a.regs j :=
    (reg₂ j ne).trans (reg₁ j ne)
  obtain ⟨d,k₃,ex₃,tm₃,len₃,data₃,keep₃,reg₃⟩ :=
    loadTable_spec (s:=c) (src:=231) (dst:=220) (cnt:=111) (lim:=112) (by decide) (by decide)
      ((regsB _ (by decide)).trans dart) ((regsB _ (by decide)).trans top)
      (Nat.mul_le_mul_left 2 le) hi full (by rw [toA _ (by decide) (by decide)]; exact turns.1)
  obtain ⟨t,k₄,ex₄,tm₄,len₄,data₄,keep₄,reg₄⟩ :=
    loadTable_spec (s:=d) (src:=232) (dst:=221) (cnt:=111) (lim:=112) (by decide) (by decide)
      ((reg₃ _ (by decide)).trans ((regsB _ (by decide)).trans dart))
      ((reg₃ _ (by decide)).trans ((regsB _ (by decide)).trans top))
      (Nat.mul_le_mul_left 2 le) hi full
      (by rw [keep₃ _ (by decide),toA _ (by decide) (by decide)]; exact turns.2)
  have retain (j) (ne : j ≠ 94) : t.regs j = a.regs j :=
    (reg₄ j ne).trans ((reg₃ j ne).trans (regsB j ne))
  have out36 : t.arrs 36 = b.arrs 36 := by
    rw [keep₄ _ (by decide),keep₃ _ (by decide),keep₂ _ (by decide)]
  have out37 : t.arrs 37 = c.arrs 37 := by
    rw [keep₄ _ (by decide),keep₃ _ (by decide)]
  have out220 : t.arrs 220 = d.arrs 220 := keep₄ _ (by decide)
  refine ⟨t,_,init.seq (ex₁.seq (ex₂.seq (ex₃.seq ex₄))),?_,
    (retain _ (by decide)).trans v,⟨(retain _ (by decide)).trans e,?_⟩,?_,?_⟩
  · omega
  · intro x
    have h := packed.tail x
    cases bit : x.2 <;> simp only [bit,Bool.false_eq_true,↓reduceIte] at h ⊢
    · rw [out36,data₁ _ x.1.isLt,arr]; exact h
    · rw [out37,data₂ _ x.1.isLt,keep₁ _ (by decide),arr]; exact h
  · intro x
    rw [out220,data₃ _ (Add.bound x),data₄ _ (Add.bound x),keep₃ _ (by decide),
      toA 231 (by decide) (by decide),toA 232 (by decide) (by decide)]
    exact ⟨packed.around x,packed.step x⟩
  · unfold Capacity
    rw [out36,out37,out220,len₁,len₂,len₃,len₄]
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

private theorem scanEdge_spec (i : Fin m) (cursor : s.regs 130 = i.val)
    (ends : Endpoints s R) (stored : Degree.Stored s (Degree.count R i.val))
    (vn : n+1 < 2^w) (word : 2*(m+1) < 2^w) :
    ∃ t, Exec w Degree.scanEdge s t 16 ∧ Degree.Stored t (Degree.count R (i.val+1)) ∧
      Endpoints t R ∧ t.regs 130 = i.val := by
  have index : (Expr.reg 130).eval w s = some i.val := by simp [cursor,show i.val < 2^w by omega]
  have left := eval_read index (ends.2 (i,false)) (show (R.tail (i,false)).val < 2^w by omega)
  obtain ⟨u,go₁,val₁,regs₁,keep₁,_⟩ := Degree.bump_spec left stored
    (by have := Degree.count_bound R i.val (R.tail (i,false)); omega)
  have index' : (Expr.reg 130).eval w u = some i.val := by rw [Expr.eval,regs₁]; exact index
  have right : (Expr.read 37 (.reg 130)).eval w u = some (R.tail (i,true)).val :=
    eval_read index' (by rw [keep₁ _ (by decide)]; exact ends.2 (i,true)) (by omega)
  obtain ⟨t,go₂,val₂,regs₂,keep₂,_⟩ := Degree.bump_spec right val₁ (by
    have := Degree.count_bound R i.val (R.tail (i,true))
    unfold Degree.addOne
    split <;> omega)
  rw [Degree.count_succ]
  refine ⟨t,go₁.seq go₂,val₂,⟨by rw [regs₂,regs₁]; exact ends.1,?_⟩,
    by rw [regs₂,regs₁]; exact cursor⟩
  intro a
  have ne : (if a.2 then 37 else 36 : ℕ) ≠ 223 := by split <;> decide
  rw [keep₂ _ ne,keep₁ _ ne]
  exact ends.2 a

private theorem initDegrees_spec (order : s.regs 30 = n+1) (ends : Endpoints s R)
    (vn : n+1 < 2^w) (word : 2*(m+1) < 2^w) :
    ∃ t k, Exec w initDegrees s t k ∧ k ≤ n+1+23*m+6 ∧ Degrees t R ∧
      (∀ j, j ≠ 223 → t.arrs j = s.arrs j) ∧ (∀ j, j ≠ 130 → t.regs j = s.regs j) := by
  have size : (Expr.reg 30).eval w s = some (n+1) := by simp [order,vn]
  have alloc := Exec.alloc (a := 223) size
  let u := s.setArr 223 (List.replicate (n+1) 0)
  have boot := exec_setc (s := u) (dst := 130) (show 0 < 2^w by omega)
  let I := fun i (t : State) => t.regs 130 = i ∧ Endpoints t R ∧ Degree.Stored t (Degree.count R i)
  have initial : I 0 (u.setReg 130 0) := by
    refine ⟨rfl,⟨ends.1,?_⟩,?_⟩
    · intro a
      rw [State.setReg_arrs,State.setArr_arrs_ne _ _
        (show (if a.2 then 37 else 36 : ℕ) ≠ 223 by split <;> decide)]
      exact ends.2 a
    · rw [Degree.count_zero]
      intro v
      simp [u,List.getElem?_replicate]; omega
  have step : ∀ i < m, ⦃I i⦄[w] Degree.scanEdge
      ⦃fun t => I (i+1) (t.setReg 130 (i+1)) ∧ t.regs 130 = i⦄ ≤ fun _ => 16 := by
    rintro i hi u ⟨ctr,en,data⟩
    obtain ⟨t,run,done,en',ctr'⟩ := scanEdge_spec ⟨i,hi⟩ ctr en data vn word
    exact ⟨_,_,run,le_rfl,⟨rfl,⟨en'.1,en'.2⟩,done⟩,ctr'⟩
  have test (i) (_ : i ≤ m) (u : State) (h : I i u) :
      u.regs 130 = i ∧ (Expr.reg 37).eval w u = some m :=
    ⟨h.1,by simp [h.2.1.1,show m < 2^w by omega]⟩
  obtain ⟨t,k,loop,time,_,_,deg⟩ := Triple.forUp_const I m 16 (by omega) (by omega) test step _ initial
  change k ≤ 3+m*23 at time
  rw [Degree.count_all] at deg
  have run : Exec w initDegrees s t _ := alloc.seq (boot.seq loop)
  refine ⟨t,_,run,by rw [Expr.cost_reg]; omega,deg,?_,?_⟩
  · intro j ne
    apply run.arrs_eq_of_not_mem_writtenArrs
    rw [show initDegrees.writtenArrs = {223} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)
  · intro j ne
    apply run.regs_eq_of_not_mem_writtenRegs
    rw [show initDegrees.writtenRegs = {130} from by decide]
    exact fun h => ne (Finset.mem_singleton.mp h)

end Child

/-- Complete the child rotation on its own vertex set. The child darts
occupy the initial portion of the output tables. -/
theorem ram_child {n m f w : ℕ} {R : Rotation n m f} {s : State}
    (packed : Child.Packed s R) (simpR : R.Simple) (sph : R.Spherical)
    (ord : 4 ≤ n+1) (width : wordSize 2 (n+1) ≤ w) :
    ∃ t steps, Exec w Child.program s t steps ∧ steps ≤ 17600*(n+1) ∧ t.regs 30 = n+1 ∧
      (∀ j, 226 ≤ j → t.arrs j = s.arrs j) ∧
      ∃ M g, ∃ A : Rotation n M g, A.Triangulated ∧ M = 3*(n+1)-6 ∧
        R.Augments (3*(n+1)-6-m) A ∧ Endpoints t A ∧ Arrays t A ∧ Degrees t A := by
  have word := Reserve.fit width
  have le := simpR.edge_bound sph (by omega)
  obtain ⟨u,i,restore,restoreTime,order,ends,arr,cap⟩ := Child.restore_spec packed le ord word
  obtain ⟨v,j,init,initTime,deg,keep,regs⟩ :=
    Child.initDegrees_spec order ends (by omega) (by omega : 2*(m+1) < 2^w)
  have en : Endpoints v R := by
    refine ⟨(regs _ (by decide)).trans ends.1,?_⟩
    intro a
    rw [keep _ (show (if a.2 then 37 else 36 : ℕ) ≠ 223 by split <;> decide)]
    exact ends.2 a
  have ar : Arrays v R := by
    intro a
    rw [keep 220 (by decide),keep 221 (by decide)]
    exact arr a
  have capacity : Capacity v (3*(n+1)-6) := by
    unfold Capacity
    rw [keep 36 (by decide),keep 37 (by decide),keep 220 (by decide),keep 221 (by decide)]
    exact cap
  obtain ⟨M,g,A,q,tri,trace,touch,aug⟩ := Cheap.linear simpR sph ord
  have sz := tri.size_exact
  have tab : Pick.Tables w R v := ⟨by omega,by omega,en,ar,deg⟩
  have zero := Exec.assign (r:=106) (eval_const (s:=v) (show 0 < 2^w by omega))
  obtain ⟨t,k,ex,tm,post,_,_⟩ := Complete.execute trace (by omega)
    (tab.set (r:=106) (by decide) 0) (by rw [sz]; exact capacity) rfl
  have run : Exec w Child.program s t _ := restore.seq (init.seq (zero.seq ex))
  refine ⟨t,_,run,?_,?_,?_,M,g,A,tri,sz,aug,post.ends,post.table,post.deg⟩
  · change i + (j + (2 + k)) ≤ 17600*(n+1)
    omega
  · have untouched : 30 ∉ Complete.loop.writtenRegs := by decide
    exact (ex.regs_eq_of_not_mem_writtenRegs untouched).trans ((regs _ (by decide)).trans order)
  · intro j high
    apply run.arrs_eq_of_not_mem_writtenArrs
    have sub : Child.program.writtenArrs ⊆ {36,37,220,221,223} := by decide
    intro hj
    have member := sub hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;>
      exact Nat.not_succ_le_self 225 (Nat.le_trans high (by decide))

end DFlat.Ram.Physical
