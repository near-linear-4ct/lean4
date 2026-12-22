import RamInsert
import TransferRam

/-! Reserve all edge and dart slots for a triangular supergraph once.
Only the live prefixes are read. In particular the size and contents
of any pre-existing unused space are immaterial to the time bound. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane

namespace Reserve

/-- Register 37 remains the live edge count. Registers 110,111,112 hold
the edge limit, live dart count and dart limit. The copy loop uses 94. -/
def init : Cmd :=
  .seq (.assign 110 (.op .sub (.op .mul (.const 3) header) (.const 6)))
    (.seq (.assign 111 (.op .mul (.const 2) (.reg 37)))
      (.assign 112 (.op .mul (.const 2) (.reg 110))))

def copy (src dst cnt : ℕ) : Cmd :=
  Parts.transfer (.reg cnt) (.reg 94) (.read src (.reg 94)) dst

def grow (a cnt lim : ℕ) : Cmd :=
  .seq (.alloc 222 (.reg cnt))
    (.seq (copy a 222 cnt) (.seq (.alloc a (.reg lim)) (copy 222 a cnt)))

def program : Cmd :=
  .seq init (.seq (grow 36 37 110) (.seq (grow 37 37 110)
    (.seq (grow 220 111 112) (.seq (grow 221 111 112) (.alloc 222 (.const 0))))))

variable {s t : State} {n m f w cnt lim src dst : ℕ} {R : Rotation n m f}

def Readable (w m : ℕ) (a : List ℕ) :=
  ∀ i < m, ∃ x, a[i]? = some x ∧ x < 2^w

theorem copy_spec (diff : src ≠ dst) (counter : cnt ≠ 94) (atM : s.regs cnt = m)
    (hw : 1 < 2^w) (small : m < 2^w)
    (ok : Readable w m (s.arrs src)) (space : m ≤ (s.arrs dst).length) :
    ∃ u k, Exec w (copy src dst cnt) s u k ∧ k ≤ 28*m+12 ∧
      Parts.Frame dst s u ∧ ∀ i < m, (u.arrs dst)[i]? = (s.arrs src)[i]? := by
  have values (i : Fin m) : ∃ x, (s.arrs src)[i.val]? = some x ∧ x < 2^w := ok i i.isLt
  choose v hv fit using values
  have c (u : State) (keep : Parts.Frame dst s u) : (Expr.reg cnt).eval w u = some m := by
    rw [Expr.eval,keep.2.2 cnt counter,atM]
    exact checkWord_of_lt small
  have reads (i : Fin m) (u : State) (keep : Parts.Frame dst s u) (p : u.regs 94 = i.val) :
      (Expr.reg 94).eval w u = some i.val ∧
      (Expr.read src (.reg 94)).eval w u = some (v i) := by
    have index : (Expr.reg 94).eval w u = some i.val := by
      simp [p,Nat.lt_trans i.isLt small]
    exact ⟨index,eval_read index (by rw [keep.1 src diff];exact hv i) (fit i)⟩
  obtain ⟨u,k,ex,tm,frame,fill,_⟩ :=
    Parts.transfer_spec (target := dst) Fin.val v small hw (fun i => Nat.lt_of_lt_of_le i.isLt space)
      Fin.val_injective (by change 1 ≤ 8;decide) (by change 4 ≤ 14;decide) c reads
  exact ⟨_,_,ex,tm,frame,fun i h => (fill ⟨i,h⟩).trans (hv ⟨i,h⟩).symm⟩

theorem grow_spec {a b : ℕ} (diff : a ≠ 222) (c : cnt ≠ 94) (l : lim ≠ 94)
    (live : s.regs cnt = m) (endPt : s.regs lim = b)
    (cap : m ≤ b) (hw : 1 < 2^w) (h : b < 2^w)
    (ok : Readable w m (s.arrs a)) :
    ∃ u k, Exec w (grow a cnt lim) s u k ∧ k ≤ 57*m+b+26 ∧
      (u.arrs a).length = b ∧
      (∀ i < m, (u.arrs a)[i]? = (s.arrs a)[i]?) ∧
      (∀ j, j ≠ a → j ≠ 222 → u.arrs j = s.arrs j) ∧
      (∀ r, r ≠ 94 → u.regs r = s.regs r) := by
  have small := Nat.lt_of_le_of_lt cap h
  have start := Exec.alloc (a := 222) (show (Expr.reg cnt).eval w s = some m by simp [live,small])
  let t := s.setArr 222 (List.replicate m 0)
  have old : t.arrs a = s.arrs a := State.setArr_arrs_ne _ _ diff
  obtain ⟨x,k,e,time,keep,fill⟩ := copy_spec (s := t) diff c live hw small
    (by rw [old];exact ok) (by simp [t])
  have length : (Expr.reg lim).eval w x = some b := by
    rw [Expr.eval,keep.2.2 _ l]
    change checkWord w (s.regs lim) = some b
    rw [endPt];exact checkWord_of_lt h
  have alloc := Exec.alloc (a := a) length
  let y := x.setArr a (List.replicate b 0)
  have tmp : y.arrs 222 = x.arrs 222 := State.setArr_arrs_ne _ _ diff.symm
  have data : Readable w m (y.arrs 222) := by
    intro i hi
    rw [tmp,fill i hi,old];exact ok i hi
  obtain ⟨z,j,p,cost,f,back⟩ := copy_spec (s := y) diff.symm c
    ((keep.2.2 _ c).trans live) hw small data (by simp [y,cap])
  refine ⟨_,_,start.seq (e.seq (alloc.seq p)),?_,?_,?_,?_,?_⟩
  · rw [Expr.cost_reg,Expr.cost_reg];omega
  · rw [f.2.1];simp [y]
  · intro i hi
    rw [back _ hi,tmp,fill _ hi,old]
  · intro i ne out
    rw [f.1 _ ne,show y.arrs i = x.arrs i from State.setArr_arrs_ne _ _ ne,
      keep.1 _ out]
    exact State.setArr_arrs_ne _ _ out
  · intro i ne
    exact (f.2.2 _ ne).trans (keep.2.2 _ ne)

theorem edge_words (ends : Endpoints s R) (vn : n+1 < 2^w) (b : Bool) :
    Readable w m (s.arrs (if b then 37 else 36)) :=
  fun i h => ⟨_,ends.2 (⟨i,h⟩,b),Nat.lt_trans (Fin.isLt _) vn⟩

theorem dart_of_idx {i : ℕ} (fit : i < 2*m) : ∃ d : Plane.Dart m, idx d = i := by
  let k : Fin m := ⟨i/2,by omega⟩
  by_cases even : i%2 = 0
  · exact ⟨(k,false),by simp [idx,k];omega⟩
  · exact ⟨(k,true),by simp [idx,k];omega⟩

theorem dart_words (arr : Arrays s R) (fit : 2*m < 2^w) :
    Readable w (2*m) (s.arrs 220) ∧ Readable w (2*m) (s.arrs 221) := by
  constructor <;> intro i hi <;> obtain ⟨d,rfl⟩ := dart_of_idx hi
  · exact ⟨_,(arr d).1,Nat.lt_trans (Add.bound _) fit⟩
  · exact ⟨_,(arr d).2,Nat.lt_trans (Add.bound _) fit⟩

theorem fit (wsize : wordSize 2 (n+1) ≤ w) : 6*(n+1) < 2^w := by
  have h := Nat.lt_of_lt_of_le (sq_lt_two_pow_wordSize (n := n+1) (by decide : 2 ≤ 2))
    (Nat.pow_le_pow_right (by decide) wsize)
  by_cases hn : n = 0
  · subst n
    omega
  have ge := Nat.mul_le_mul_right (n+1) (show 2 ≤ n+1 by omega)
  rw [Nat.add_mul (n+1) 2,Nat.mul_add,Nat.mul_comm (n+1) 2] at h
  omega

theorem init_spec {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (csr : CSR G x) (input : s.arrs inArr = x) (ends : Endpoints s R)
    (le : m ≤ 3*(n+1)-6) (small : 6*(n+1) < 2^w) :
    ∃ u, Exec w init s u 15 ∧ u.arrs = s.arrs ∧ u.regs 37 = m ∧
      u.regs 110 = 3*(n+1)-6 ∧ u.regs 111 = 2*m ∧ u.regs 112 = 2*(3*(n+1)-6) := by
  have nread : header.eval w s = some (n+1) :=
    eval_read (eval_const (show 0 < 2^w by omega))
      ((congrArg (fun a => a[0]?) input).trans csr.order) (by omega)
  have tri := (eval_op (bop := .mul) (eval_const (show 3 < 2^w by omega)) nread).trans
      (show BinOp.eval w .mul 3 (n+1) = some (3*(n+1)) from checkWord_of_lt (by omega))
  let cap := 3*(n+1)-6
  have hi := (eval_op (bop := .sub) tri (eval_const (show 6 < 2^w by omega))).trans
      (show BinOp.eval w .sub (3*(n+1)) 6 = some cap from checkWord_of_lt (by omega))
  have start := Exec.assign (r := 110) hi
  let a := s.setReg 110 cap
  let b := a.setReg 111 (2*m)
  have dbl (t : State) (i v : ℕ) (read : t.regs i = v) (h : 2*v < 2^w) :
      (Expr.op .mul (.const 2) (.reg i)).eval w t = some (2*v) := by
    rw [eval_op (eval_const (show 2 < 2^w by omega)) (show (Expr.reg i).eval w t = some v by
      simp [read,show v < 2^w by omega])]
    exact checkWord_of_lt h
  have used := Exec.assign (r := 111) (dbl a 37 m ends.1 (by omega))
  have final := Exec.assign (r := 112) (dbl b 110 cap rfl (by unfold cap;omega))
  exact ⟨_,start.seq (used.seq final),rfl,ends.1,rfl,rfl,rfl⟩

theorem run {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (csr : CSR G x) (input : s.arrs inArr = x) (ends : Endpoints s R) (arr : Arrays s R)
    (le : m ≤ 3*(n+1)-6) (wsize : wordSize 2 (n+1) ≤ w) :
    let k := 3*(n+1)-6
    ∃ u cost, Exec w program s u cost ∧ cost ≤ 342*m+6*k+120 ∧
      u.arrs inArr = x ∧ Capacity u k ∧ Endpoints u R ∧ Arrays u R ∧
      (u.arrs 36).length = k ∧ (u.arrs 37).length = k ∧
      (u.arrs 220).length = 2*k ∧ (u.arrs 221).length = 2*k ∧ u.arrs 222 = [] := by
  let k := 3*(n+1)-6
  have hw := fit wsize
  have large : 1 < 2^w := by omega
  have live : n+1 < 2^w := by omega
  have limit : k < 2^w := by unfold k;omega
  have full : 2*k < 2^w := by unfold k;omega
  obtain ⟨first,second⟩ := dart_words arr (show 2*m < 2^w by omega)
  obtain ⟨a,e₀,same,reg,cap,dart,dartCap⟩ := init_spec csr input ends le hw
  obtain ⟨b,k₁,e₁,tm₁,len₁,at₁,skip₁,r₁⟩ :=
    grow_spec (s := a) (a := 36) (cnt := 37) (lim := 110)
      (by decide) (by decide) (by decide) reg cap le large limit
      (by rw [same];exact edge_words ends live false)
  obtain ⟨c,k₂,e₂,tm₂,len₂,at₂,skip₂,r₂⟩ :=
    grow_spec (s := b) (a := 37) (cnt := 37) (lim := 110)
      (by decide) (by decide) (by decide) ((r₁ _ (by decide)).trans reg)
      ((r₁ _ (by decide)).trans cap) le large limit
      (by rw [skip₁ _ (by decide) (by decide),same];exact edge_words ends live true)
  obtain ⟨d,k₃,e₃,tm₃,len₃,at₃,skip₃,r₃⟩ :=
    grow_spec (s := c) (a := 220) (cnt := 111) (lim := 112)
      (by decide) (by decide) (by decide)
      ((r₂ _ (by decide)).trans ((r₁ _ (by decide)).trans dart))
      ((r₂ _ (by decide)).trans ((r₁ _ (by decide)).trans dartCap))
      (Nat.mul_le_mul_left 2 le) large full
      (by rw [skip₂ _ (by decide) (by decide),skip₁ _ (by decide) (by decide),same];exact first)
  obtain ⟨e,k₄,e₄,tm₄,len₄,at₄,skip₄,r₄⟩ :=
    grow_spec (s := d) (a := 221) (cnt := 111) (lim := 112)
      (by decide) (by decide) (by decide)
      ((r₃ _ (by decide)).trans ((r₂ _ (by decide)).trans ((r₁ _ (by decide)).trans dart)))
      ((r₃ _ (by decide)).trans ((r₂ _ (by decide)).trans ((r₁ _ (by decide)).trans dartCap)))
      (Nat.mul_le_mul_left 2 le) large full
      (by rw [skip₃ _ (by decide) (by decide),skip₂ _ (by decide) (by decide),
        skip₁ _ (by decide) (by decide),same];exact second)
  let u := e.setArr 222 []
  have finish : Exec w (.alloc 222 (.const 0)) e u 1 :=
    Exec.alloc (eval_const (show 0 < 2^w by omega))
  have out36 : u.arrs 36 = b.arrs 36 := by
    rw [show u.arrs 36 = e.arrs 36 from rfl,skip₄ _ (by decide) (by decide),
      skip₃ _ (by decide) (by decide),skip₂ _ (by decide) (by decide)]
  have out37 : u.arrs 37 = c.arrs 37 := by
    rw [show u.arrs 37 = e.arrs 37 from rfl,skip₄ _ (by decide) (by decide),
      skip₃ _ (by decide) (by decide)]
  have out220 : u.arrs 220 = d.arrs 220 := skip₄ _ (by decide) (by decide)
  have out221 : u.arrs 221 = e.arrs 221 := rfl
  have z₁ : (u.arrs 36).length = k := out36 ▸ len₁
  have z₂ : (u.arrs 37).length = k := out37 ▸ len₂
  have z₃ : (u.arrs 220).length = 2*k := out220 ▸ len₃
  have z₄ : (u.arrs 221).length = 2*k := len₄
  refine ⟨u,_,e₀.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq finish)))),?_,?_,
    ⟨z₁.ge,z₂.ge,z₃.ge,z₄.ge⟩,⟨?_,?_⟩,?_,z₁,z₂,z₃,z₄,by simp [u]⟩
  · omega
  · rw [show u.arrs inArr = e.arrs inArr from rfl,skip₄ _ (by decide) (by decide),
      skip₃ _ (by decide) (by decide),skip₂ _ (by decide) (by decide),
      skip₁ _ (by decide) (by decide),same,input]
  · rw [show u.regs = e.regs from rfl,r₄ _ (by decide),r₃ _ (by decide),r₂ _ (by decide),
      r₁ _ (by decide),reg]
  · intro x
    have h := ends.2 x
    split
    · rename_i bit
      rw [ite_eq_left bit] at h
      rw [out37,at₂ _ x.1.isLt,skip₁ _ (by decide) (by decide),same,h]
    · rename_i bit
      rw [ite_eq_right bit] at h
      rw [out36,at₁ _ x.1.isLt,same,h]
  · intro x
    rw [out220,out221,at₃ _ (Add.bound x),at₄ _ (Add.bound x),
      skip₃ 221 (by decide) (by decide),skip₂ 220 (by decide) (by decide),
      skip₂ 221 (by decide) (by decide),skip₁ 220 (by decide) (by decide),
      skip₁ 221 (by decide) (by decide),same]
    exact arr x

end Reserve

/-- A single resize suffices for every subsequent diagonal insertion
up to the triangular edge bound. No data from unused storage are read. -/
theorem ram_reserve {n m f w : ℕ} {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    {s : State} {R : Rotation n m f}
    (csr : CSR G x) (input : s.arrs inArr = x) (ends : Endpoints s R) (arr : Arrays s R)
    (le : m ≤ 3*(n+1)-6) (wsize : wordSize 2 (n+1) ≤ w) :
    ∃ t cost, Exec w Reserve.program s t cost ∧ cost ≤ 1200*(n+1) ∧
      t.arrs inArr = x ∧ Capacity t (3*(n+1)-6) ∧ Endpoints t R ∧ Arrays t R := by
  obtain ⟨t,k,ex,tm,keep,cap,en,ar,_⟩ := Reserve.run csr input ends arr le wsize
  exact ⟨_,_,ex,by omega,keep,cap,en,ar⟩

variable {n m f w : ℕ} {G : SimpleGraph (Fin (n+1))} {x : List ℕ} {s : State}

/-- Integrate the resize with reconstruction from the raw CSR. -/
theorem ram_rotation_reserved (csr : CSR G x) (plane : Planar G) (conn : G.Connected)
    (edge : Nonempty (Dart G)) (order : 3 ≤ n+1)
    (wsize : wordSize 42 (n+1) ≤ w) (input : s.arrs inArr = x) :
    ∃ t cost, Exec w (.seq Flex.rotationProgram Reserve.program) s t cost ∧
      cost ≤ 17200*(n+1+1) ∧ t.arrs inArr = x ∧ Capacity t (3*(n+1)-6) ∧
      ∃ (m f : ℕ) (R : Rotation n m f), m = Nat.card G.edgeSet ∧ R.Spherical ∧
        (∀ u v, R.H u v ↔ G.Adj u v) ∧ Endpoints t R ∧ Arrays t R := by
  classical
  obtain ⟨u,k,ex,tm,m,f,R,size,sph,adj,en,arr⟩ :=
    ram_rotation csr plane conn edge w wsize s input
  have bound : m ≤ 3*(n+1)-6 := by
    have le := GraphMinor.Crossing.planar_edge_bound_univ (G := G) plane (by simpa using order)
    rw [size,Nat.card_eq_fintype_card,← G.edgeFinset_card]
    simpa using le
  have hw := Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 42) _) wsize
  obtain ⟨t,j,run,time,kept,cap,post,table⟩ :=
    ram_reserve csr ((retained ex).trans input) en arr bound hw
  exact ⟨t,_,ex.seq run,by omega,kept,cap,m,f,R,size,sph,adj,post,table⟩

/-- The resize needs only its temporary buffer and these private registers. -/
theorem reserve_frame {t : State} {cost : ℕ} (e : Exec w Reserve.program s t cost) :
    (∀ i : ℕ, i ≠ 36 → i ≠ 37 → i ≠ 220 → i ≠ 221 → i ≠ 222 → t.arrs i = s.arrs i) ∧
    (∀ i : ℕ, i ≠ 94 → (i < 110 ∨ 112 < i) → t.regs i = s.regs i) := by
  constructor
  · intro i h1 h2 h3 h4 h5
    apply e.arrs_eq_of_not_mem_writtenArrs
    have sub : Reserve.program.writtenArrs ⊆ {36,37,220,221,222} := by decide
    intro h
    have p := sub h
    simp only [Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl|rfl <;> contradiction
  · intro i h1 h2
    apply e.regs_eq_of_not_mem_writtenRegs
    have sub : Reserve.program.writtenRegs ⊆ {94,110,111,112} := by decide
    intro h
    have p := sub h
    simp only [Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl|rfl|rfl <;> omega

end DFlat.Ram.Physical
