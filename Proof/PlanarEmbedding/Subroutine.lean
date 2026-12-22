module

public import TransferRam

/-! Calls to a connected-graph coloring program. Locations 400 and 401
serve as relocated input and output. Parent registers and global arrays
are protected, even if the subroutine destroys every private array. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

def Solves (P : Cmd) (C c : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : List ℕ),
    Planar G → G.Connected → CSR G x →
    ∀ w, wordSize c n ≤ w → ∀ a : State, a.arrs inArr = x →
    ∃ t k, Exec w P a t k ∧ k ≤ C * fourColoringTimeScale n ∧ IsFourColoringOutput G (t.arrs outArr)

def ConnectedTarget : Prop := ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧ Solves P C c

def sizeOfPart := Expr.read 301 (.reg 90)
def blockSize := Expr.op .add (.op .add sizeOfPart (.const 3)) (.read 302 (.reg 90))
def partAddress := Expr.op .add (.read 308 (.reg 90)) (.reg 94)
def originalId := Expr.read 310 (.op .add (.read 307 (.reg 90)) (.reg 94))
def childInput := Cmd.seq (.alloc 400 blockSize)
    (transfer blockSize (.reg 94) (.read 311 partAddress) 400)
def scatter := transfer sizeOfPart originalId (.read 401 (.reg 94)) outArr

def paintPart (P : Cmd) :=
  Cmd.ite sizeOfPart (.seq childInput (.seq (call 400 P) scatter)) .skip

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {w : ℕ} {a z : State} {b : Fin n}

structure Data (G : SimpleGraph (Fin n)) (R : Fin n → Fin n) (r : Rows n)
    (a : State) : Prop where
  adj : IsAdjListFamily G r
  layout : Layout G r R a
  all : ∀ v, Written R r v a

def Core (a z : State) := ∀ i : ℕ, i < 400 → i ≠ outArr → z.arrs i = a.arrs i

theorem Core.trans {t : State} (p : Core a z) (q : Core z t) : Core a t :=
  fun i m d => (q i m d).trans (p i m d)

theorem data_cells (d : Data G R r a) (mem : Core a z) (cur : z.regs 90 = b.val)
    (room : Room w r) :
    sizeOfPart.eval w z = some (size R b) ∧
    blockSize.eval w z = some (size R b+3+degreeSum R r n b) := by
  have hw := room.large
  have cnt := count_bound R n b
  have deg := degree_bound R r n b
  have atB : (Expr.reg 90).eval w z = some b.val := by simp [cur,show b.val < 2^w by omega]
  have val : sizeOfPart.eval w z = some (size R b) :=
    eval_read atB (by rw [mem _ (by decide) (by decide)];exact d.layout.state.countAt b)
      (Nat.lt_of_le_of_lt cnt (by omega))
  change size R b ≤ n at cnt
  have ent := eval_read atB (a := 302)
    (show (z.arrs 302)[b.val]? = some (degreeSum R r n b) by
      rw [mem _ (by decide) (by decide)];exact d.layout.state.volAt b)
    (show degreeSum R r n b < 2^w by omega)
  exact ⟨val,(eval_op ((eval_op val (eval_const (show 3 < 2^w by omega))).trans
    (binop_add (by omega))) ent).trans (binop_add (by omega))⟩

theorem child_width (R : Fin n → Fin n) (b : Fin n) (c : ℕ) :
    wordSize c (size R b) ≤ wordSize c n :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right
    (Nat.add_le_add_right (show size R b ≤ n from count_bound R n b) 2)) _)

theorem load_part (d : Data G R r a) (mem : Core a z) (cur : z.regs 90 = b.val)
    (room : Room w r) (hw : wordSize 2 n ≤ w) (active : size R b ≠ 0) :
    ∃ t k, Exec w childInput z t k ∧ k ≤ 29*(block R r b).length+19 ∧
      (view 400 t).arrs inArr = encode (rows R r b) ∧ Core a t ∧
      t.regs 90 = b.val ∧ t.arrs outArr = z.arrs outArr := by
  have high := room.large
  let L := block R r b
  have eq : L = encode (rows R r b) := ite_eq_right active
  have csr : CSR (graph R G b) L := ⟨_,rows_valid d.layout.state.label d.adj b,eq.symm⟩
  obtain ⟨small,words⟩ := csr.fits (Nat.le_trans (child_width _ _ _) hw)
  have len (u : State) (p : Core a u) (atB : u.regs 90 = b.val) :
      blockSize.eval w u = some L.length := by
    rw [show L.length = _ from block_length R r active]
    exact (data_cells d p atB room).2
  let v := z.setArr 400 (List.replicate L.length 0)
  have init := Exec.alloc (a := 400) (len z mem cur)
  have first : Core a v := fun i hi ne =>
    (State.setArr_arrs_ne _ _ (Nat.ne_of_lt hi)).trans (mem i hi ne)
  have keep (u : State) (p : Frame 400 v u) : Core a u :=
    fun i hi ne => (p.1 i (Nat.ne_of_lt hi)).trans (first i hi ne)
  have atB (u : State) (p : Frame 400 v u) : u.regs 90 = b.val :=
    (p.2.2 _ (by decide)).trans cur
  have args (i : Fin L.length) (u : State) (p : Frame 400 v u) (atI : u.regs 94 = i.val) :
      (Expr.reg 94).eval w u = some i.val ∧
      (Expr.read 311 partAddress).eval w u = some (L.get i) := by
    have same := keep _ p
    have j : (Expr.reg 94).eval w u = some i.val := by simp [atI,show i.val < 2^w by omega]
    have q : (Expr.reg 90).eval w u = some b.val := by simp [atB _ p,show b.val < 2^w by omega]
    have bound := start_bound R r b.isLt
    rw [show start R r (b.val+1) = start R r b.val + L.length from
      prefix_step (fun v => (block R r v).length) b] at bound
    have index := eval_read q (a := 308)
      (show (u.arrs 308)[b.val]? = some (start R r b.val) by
        rw [same _ (by decide) (by decide)];exact (d.layout.catalog.atKey b b.isLt active).2.2.2.1)
      (by omega)
    have source : (u.arrs 311)[start R r b.val+i.val]? = some (L.get i) := by
      rw [same _ (by decide) (by decide)]
      exact (packed_rows d.all b active i.val i.isLt).trans
        (by rw [← eq];exact List.getElem?_eq_getElem i.isLt)
    exact ⟨j,eval_read ((eval_op index j).trans (binop_add (by omega))) source
      (words _ (List.get_mem _ _))⟩
  obtain ⟨t,k,run,tm,f,cell,_⟩ := transfer_spec (count := blockSize) (fun i : Fin L.length => i.val)
    L.get small (show 1 < 2^w by omega) (fun i => by simp [v]) Fin.val_injective
    (by decide) (by decide) (fun u p => len _ (keep u p) (atB u p)) args
  have copied : t.arrs 400 = L := by
    apply List.ext_getElem (by rw [f.2.1];simp [v])
    intro i hi hj
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (cell ⟨i,hj⟩))
  refine ⟨_,_,init.seq run,?_,copied.trans eq,keep _ f,atB _ f,f.1 _ (by decide)⟩
  change 7+L.length+k ≤ 29*L.length+19
  omega

def Painted (G : SimpleGraph (Fin n)) (R : Fin n → Fin n) (b : Fin n) (A : List ℕ) :=
  ∃ f : (graph R G b).Coloring (Fin 4), ∀ i, A[(vertex R b i).val]? = some (f i).val

theorem scatter_spec (d : Data G R r a) (mem : Core a z) (cur : z.regs 90 = b.val)
    (room : Room w r) (len : (z.arrs outArr).length = n) (active : size R b ≠ 0)
    (output : IsFourColoringOutput (graph R G b) (z.arrs 401)) :
    ∃ t k, Exec w scatter z t k ∧ k ≤ 28 * size R b + 12 ∧
      Core a t ∧ t.regs 90 = b.val ∧ (t.arrs outArr).length = n ∧
      Painted G R b (t.arrs outArr) ∧
      ∀ v : Fin n, R v ≠ b → (t.arrs outArr)[v.val]? = (z.arrs outArr)[v.val]? := by
  obtain ⟨f,eq⟩ := (four_coloring_output_iff_coloring _ _).mp output
  have high := room.large
  have lim : size R b ≤ n := count_bound R _ _
  have keep (u : State) (p : Frame outArr z u) : Core a u :=
    fun i hi ne => (p.1 i ne).trans (mem i hi ne)
  have atB (u : State) (p : Frame outArr z u) : u.regs 90 = b.val :=
    (p.2.2 _ (by decide)).trans cur
  have args (i : Fin (size R b)) (u : State) (p : Frame outArr z u) (atI : u.regs 94 = i.val) :
      originalId.eval w u = some (vertex R b i).val ∧
      (Expr.read 401 (.reg 94)).eval w u = some (f i).val := by
    have same := keep _ p
    have j : (Expr.reg 94).eval w u = some i.val := by simp [atI,show i.val < 2^w by omega]
    have q : (Expr.reg 90).eval w u = some b.val := by simp [atB _ p,show b.val < 2^w by omega]
    have bound := mono (size R) b.isLt
    rw [prefix_step,show prefixSum (size R) n = n from base_total R] at bound
    change base R b.val + size R b ≤ n at bound
    have index := eval_read q (a := 307)
      (show (u.arrs 307)[b.val]? = some (base R b.val) by
        rw [same _ (by decide) (by decide)];exact (d.layout.catalog.atKey b b.isLt active).2.2.1)
      (by omega)
    have target : (u.arrs 310)[base R b.val+i.val]? = some (vertex R b i).val := by
      rw [same _ (by decide) (by decide)]
      exact all_vertices d.all b i
    have result : (u.arrs 401)[i.val]? = some (f i).val := by
      rw [p.1 401 (by decide),eq,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
    exact ⟨eval_read ((eval_op index j).trans (binop_add (by omega))) target (by omega),
      eval_read j result (by omega)⟩
  have inj : Function.Injective (fun i => (vertex R b i).val) :=
    fun _ _ h => List.nodup_iff_injective_get.mp (nd_group R b) (Fin.ext h)
  obtain ⟨t,k,run,tm,p,set,out⟩ := transfer_spec (count := sizeOfPart) (target := outArr)
    (fun i => (vertex R b i).val) (fun i => (f i).val) (by omega) (show 1 < 2^w by omega)
    (fun i => by rw [len];omega) inj (by decide) (by decide)
    (fun u p => (data_cells d (keep u p) (atB u p) room).1) args
  refine ⟨_,_,run,tm,keep _ p,atB _ p,p.2.1.trans len,⟨f,set⟩,?_⟩
  intro v ne
  apply out
  intro i e
  exact ne ((congrArg R (Fin.ext e).symm).trans (vertex_mem R b i))

def Each (G : SimpleGraph (Fin n)) (R : Fin n → Fin n) (k : ℕ) (A : List ℕ) :=
  ∀ b : Fin n, b.val < k → size R b ≠ 0 → Painted G R b A

variable {C c : ℕ} {P : Cmd}

theorem runPart (solve : Solves P C c) (plane : Planar G) (d : Data G R r a)
    (mem : Core a z) (cur : z.regs 90 = b.val) (room : Room w r)
    (hw : wordSize 2 n ≤ w) (hc : wordSize c n ≤ w)
    (len : (z.arrs outArr).length = n) (doneBefore : Each G R b.val (z.arrs outArr)) :
    ∃ t k, Exec w (paintPart P) z t k ∧
      k ≤ 29*(block R r b).length + 28*size R b + C * fourColoringTimeScale (size R b) + 33 ∧
      Core a t ∧ t.regs 90 = b.val ∧ (t.arrs outArr).length = n ∧
      Each G R (b.val+1) (t.arrs outArr) := by
  have cond := (data_cells d mem cur room).1
  by_cases empty : size R b = 0
  · rw [empty] at cond
    refine ⟨_,_,Exec.ite_false cond (.skip _),by rw [show sizeOfPart.cost = 2 from rfl];omega,
      mem,cur,len,?_⟩
    intro u hu active
    have ne : u.val ≠ b.val := fun eq => active (by rw [Fin.ext eq,empty])
    exact doneBefore u (by omega) active
  obtain ⟨t,j,load,tLoad,encoded,mem',b',out⟩ := load_part d mem cur room hw empty
  obtain ⟨y,k,run,time,result⟩ := solve (size R b) (graph R G b) _ (planar_piece plane _ _)
    (graph_connected R d.layout.state.label _ (Nat.pos_of_ne_zero empty))
    ⟨_,rows_valid d.layout.state.label d.adj b,rfl⟩ w (Nat.le_trans (child_width _ _ _) hc) _ encoded
  obtain ⟨u,child,eq⟩ := call_exec run 400 t rfl
  have m : Core a u := fun i hi ne => (call_keep child i hi).2.trans (mem' _ hi ne)
  have atB := (call_keep child 90 (by decide)).1.trans b'
  have same := (call_keep child outArr (by decide)).2.trans out
  rw [← eq] at result
  obtain ⟨v,l,save,tSave,p,reg,cap,written,keep⟩ := scatter_spec d m atB room
    (by rw [same,len]) empty result
  refine ⟨_,_,Exec.ite_true cond empty (load.seq (child.seq save)),?_,p,reg,cap,?_⟩
  · rw [show sizeOfPart.cost = 2 from rfl];omega
  · intro x hx active
    by_cases e : x=b
    · subst x;exact written
    have ne : x.val ≠ b.val := fun h => e (Fin.ext h)
    obtain ⟨f,all⟩ := doneBefore x (by omega) active
    refine ⟨f,fun i => ?_⟩
    rw [keep _ (by rw [vertex_mem R x i];exact e),same]
    exact all i

end DFlat.Ram.Parts
