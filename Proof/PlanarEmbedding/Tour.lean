module

public import TargetTable

/-! Signed depth-first traversal. On descent from v to u, slot v of
array 213 receives u. Thus an arc to ancestor x finds in slot x the
child whose contour will receive the target. No explicit activation
frames are needed: the parent and the parent-edge record recover the
return address. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree Undo

def parentWord := Expr.read Field.parent.array (.reg 85)
def tourCond := Expr.op .add (.reg 82) parentWord
def resumeId := Expr.op .sub (.read Field.parentEdge.array (.reg 85)) (.const 1)
def ascend : Cmd :=
  .seq (.assign 82 (.read 211 resumeId)) (.assign 85 (.op .sub parentWord (.const 1)))
def descend : Cmd :=
  .seq (.write 213 (.reg 85) (.reg 86))
    (.seq (.assign 85 (.reg 86)) (.assign 82 (.read 212 (.reg 86))))
def storeTarget : Cmd :=
  .seq readSide
    (.seq (.assign 87 (.op .add (.op .mul (.const 2) (.read 213 (.reg 86))) (.reg 80)))
      (.seq (.write 215 (.reg 81) (.read 214 (.reg 87)))
        (.seq (.write 214 (.reg 87) (.reg 82)) (.assign 82 (.read 211 (.reg 81))))))
def forwardBody : Cmd :=
  .seq (.assign 81 (.op .sub (.reg 82) (.const 1)))
    (.seq (.assign 86 (.read Field.head.array (.reg 81)))
      (.ite (.read Field.tree.array (.reg 81)) descend storeTarget))
def tourBody : Cmd := .ite (.reg 82) forwardBody ascend
def tour : Cmd := .while tourCond tourBody

def Segment (w : ℕ) (a b : State) (cost : ℕ) : Prop :=
  ∀ t j, Exec w tour b t j → ∃ k, Exec w tour a t k ∧ k ≤ cost+j

theorem Segment.refl (w : ℕ) (s : State) : Segment w s s 0 :=
  fun _ j e => ⟨j,e,by omega⟩

theorem Segment.trans {w : ℕ} {a b c : State} {u v : ℕ}
    (h : Segment w a b u) (e : Segment w b c v) : Segment w a c (u+v) := by
  intro t j exec
  obtain ⟨k,run,p⟩ := e t j exec
  obtain ⟨l,out,q⟩ := h t k run
  exact ⟨l,out,by omega⟩

theorem Segment.le {w : ℕ} {a b : State} {u v : ℕ}
    (h : Segment w a b u) (le : u ≤ v) : Segment w a b v := by
  intro t j exec
  obtain ⟨i,e,hi⟩ := h t j exec
  exact ⟨i,e,by omega⟩

theorem Segment.step {w : ℕ} {a b : State} {v k : ℕ}
    (cond : tourCond.eval w a = some v) (nz : v ≠ 0) (run : Exec w tourBody a b k) :
    Segment w a b (4+k) := by
  intro t j exec
  exact ⟨_,Exec.while_true cond nz run exec,by rw [show tourCond.cost = 4 from rfl]⟩

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m a b : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {v : Fin n} {history : List ℕ} {ptr0 : ℕ}

structure Context (w M : ℕ) (G : SimpleGraph (Fin n)) (s : Search) (sign : Arc n → Color)
    (m : State) : Prop where
  data : Prepared M s sign m
  facts : SearchFacts G s
  hw : 2*n+M+2 < 2^w

structure Cursor (M : ℕ) (m : State) (s : Search) (sign : Arc n → Color)
    (v : Fin n) (ptr0 : ℕ) (history : List ℕ) (a : State) : Prop where
  mem : lowMem a m
  order : ∀ x : Fin n, Done s sign x.val a
  capacity : (a.arrs 213).length = n
  spine : Spine (s.forest n) v (a.arrs 213)
  table : Table M s sign history (a.arrs 214) (a.arrs 215)
  atV : a.regs 85 = v.val
  atP : a.regs 82 = ptr0

theorem Cursor.condition (ctx : Context w M G s sign m) (h : Cursor M m s sign v ptr0 history a)
    (fit : ptr0 ≤ M) :
    tourCond.eval w a = some (ptr0 + optionWord (s.parent[v.val]?.join)) := by
  have hw := ctx.hw
  have sz := ctx.data.search.2.1
  have cell : (a.arrs Field.parent.array)[v.val]? = some (optionWord (s.parent[v.val]?.join)) := by
    rw [h.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.1.get (by simp [sz])]
    simp [sz]
  have le : optionWord (s.parent[v.val]?.join) ≤ n := by
    cases e : s.parent[v.val]?.join with
    | none => exact Nat.zero_le _
    | some i => exact ctx.data.bounded.2.2.2.2.1 v i e
  have reg : (Expr.reg 85).eval w a = some v.val := by simp [h.atV,show v.val < 2^w by omega]
  have p : (Expr.reg 82).eval w a = some ptr0 := by simp [h.atP,show ptr0 < 2^w by omega]
  rw [tourCond,parentWord,eval_op p (eval_read reg cell (by omega))]
  exact binop_add (by omega)

theorem Cursor.next {i : ℕ} (ctx : Context w M G s sign m)
    (h : Cursor M m s sign v (i+1) history a) (hi : i < s.edges.size) :
    let u := (arcOfIdx n s i).2
    let b := (a.setReg 81 i).setReg 86 u.val
    ∀ t cost, Exec w (.ite (.read Field.tree.array (.reg 81)) descend storeTarget) b t cost →
      Segment w a t (12+cost) := by
  intro u b t cost body
  have hw := ctx.hw
  have max := ctx.data.bound
  have p : (Expr.reg 82).eval w a = some (i+1) := by simp [h.atP,show i+1 < 2^w by omega]
  have set : Exec w (.assign 81 (.op .sub (.reg 82) (.const 1))) a (a.setReg 81 i) 4 := by
    apply Exec.assign
    rw [eval_op p (eval_const (show 1 < 2^w by omega))]
    simp [BinOp.eval,BinOp.raw,show i < 2^w by omega]
  have id : (Expr.reg 81).eval w (a.setReg 81 i) = some i := by simp [show i < 2^w by omega]
  have head : (a.arrs Field.head.array)[i]? = some u.val := by
    rw [h.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
    change _ = some (arcOfIdx n s i).2.val
    rw [← (ctx.facts.record hi).2.1]
    simp [getElem!_pos s.edges i hi]
  have get : Exec w (.assign 86 (.read Field.head.array (.reg 81))) (a.setReg 81 i) b 3 :=
    Exec.assign (eval_read id head (by omega))
  have iter : Exec w tourBody a t (1+(4+(3+cost))) :=
    Exec.ite_true p (by omega) (set.seq (get.seq body))
  exact (Segment.step (h.condition ctx (by omega)) (by omega) iter).le (by omega)

theorem Cursor.treeRead {i : ℕ} (ctx : Context w M G s sign m)
    (h : Cursor M m s sign v (i+1) history a) (hi : i < s.edges.size) :
    let b := (a.setReg 81 i).setReg 86 (arcOfIdx n s i).2.val
    (Expr.read Field.tree.array (.reg 81)).eval w b = some (s.edges[i]!).tree.toNat := by
  intro b
  have tree : (a.arrs Field.tree.array)[i]? = some (s.edges[i]!).tree.toNat := by
    rw [h.mem _ (by decide),ctx.data.search.2.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
    simp [getElem!_pos s.edges i hi]
  have := ctx.hw
  have := ctx.data.bound
  exact eval_read (by simp [b,show i < 2^w by omega]) tree
    (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega))

end DFlat.Ram.Flex
