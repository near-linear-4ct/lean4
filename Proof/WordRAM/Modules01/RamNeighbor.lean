import RamInsert
import RamSparse

/-! Read-only neighborhood lookup in a physical rotation. The saved
starting position and target vertex are in registers 115 and 116.
Register 117 is the result, 118 the cursor, 119 the loop flag, and 120
the endpoint just read. No copy of the neighborhood is allocated. -/
namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation

namespace Neighbor

def init : Cmd :=
  .seq (.assign 117 (.const 0))
    (.seq (.assign 118 (.reg 115)) (.assign 119 (.const 1)))

def readHead : Cmd :=
  let i := Expr.op .div (.reg 118) (.const 2)
  .ite (.op .mod (.reg 118) (.const 2))
    (.assign 120 (.read 36 i))
    (.assign 120 (.read 37 i))

def remember : Cmd :=
  .ite (.op .eq (.reg 120) (.reg 116))
    (.assign 117 (.const 1))
    (.assign 117 (.reg 117))

def advance : Cmd :=
  .seq (.assign 118 (.read 220 (.reg 118)))
    (.assign 119 (.op .eq (.op .eq (.reg 118) (.reg 115)) (.const 0)))

def body : Cmd := .seq readHead (.seq remember advance)
def scan : Cmd := .while (.reg 119) body

variable {n e f w : ℕ} {G : Rotation n e f} {d a : Plane.Dart e}
    {s : State} {y : Fin (n+1)}

def next (G : Rotation n e f) (a : Plane.Dart e) : Plane.Dart e := G.step (rev a)

private theorem eval {r j : ℕ} (eq : s.regs r = j) (h : j < 2^w) :
    (Expr.reg r).eval w s = some j := by simp [eq,h]

private theorem read (word : 2*e+10 < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s G) (atA : s.regs 118 = idx a) :
    Exec w readHead s (s.setReg 120 (G.head a).val) 8 := by
  have bound := Add.bound a
  have i := eval atA (w:=w) (by omega)
  have c := eval_const (s:=s) (show 2 < 2^w by omega)
  have div : (Expr.op .div (.reg 118) (.const 2)).eval w s = some a.1.val := by
    rw [eval_op i c]
    simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^w by omega]
  have mod : (Expr.op .mod (.reg 118) (.const 2)).eval w s = some a.2.toNat := by
    rw [eval_op i c]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,Nat.lt_of_le_of_lt
      (Bool.toNat_le _) (by omega : 1 < 2^w)]
  have get := ends.2 (rev a)
  change (s.arrs (if !a.2 then 37 else 36))[a.1.val]? = some (G.head a).val at get
  have val := eval_read div get (show (G.head a).val < 2^w by omega)
  cases flag : a.2 with
  | false =>
    rw [flag] at mod val
    exact Exec.ite_false mod (Exec.assign val)
  | true =>
    rw [flag] at mod val
    exact Exec.ite_true mod (by decide) (Exec.assign val)

private theorem update (vn : n+1 < 2^w) (atY : s.regs 116 = y.val)
    (atH : s.regs 120 = (G.head a).val) (small : s.regs 117 ≤ 1) :
    Exec w remember s (s.setReg 117 (if G.head a = y then 1 else s.regs 117)) 5 := by
  have eq := (eval_op (bop:=.eq)
    (eval atH (show (G.head a).val < 2^w by omega))
    (eval atY (show y.val < 2^w by omega))).trans
    (binop_eq (show 1 < 2^w by omega))
  by_cases h : G.head a = y
  · rw [ite_eq_left h]
    rw [ite_eq_left (congrArg Fin.val h)] at eq
    exact Exec.ite_true eq (by decide) (exec_setc (by omega))
  · rw [ite_eq_right h]
    rw [ite_eq_right (mt Fin.ext h)] at eq
    exact Exec.ite_false eq (exec_mov (by omega))

private theorem advance_spec (word : 2*e+10 < 2^w) (arr : Arrays s G)
    (atD : s.regs 115 = idx d) (atA : s.regs 118 = idx a) :
    Exec w advance s ((s.setReg 118 (idx (next G a))).setReg 119
      (if next G a = d then 0 else 1)) 9 := by
  have fit (z : Plane.Dart e) : idx z < 2^w := by have := Add.bound z; omega
  have get := eval_read (eval atA (fit _)) (arr a).1 (fit _)
  let u := s.setReg 118 (idx (next G a))
  have test := (eval_op (bop:=.eq)
    (eval (show u.regs 118 = idx (next G a) from rfl) (fit _))
    (eval (show u.regs 115 = idx d from atD) (fit _))).trans
    (binop_eq (show 1 < 2^w by omega))
  have stop := (eval_op (bop:=.eq) test (eval_const (show 0 < 2^w by omega))).trans
    (binop_eq (show 1 < 2^w by omega))
  have conv : (if (if idx (next G a) = idx d then 1 else 0) = 0 then 1 else 0) =
      if next G a = d then (0:ℕ) else 1 := by
    split <;> split_ifs <;> first | rfl | contradiction | grind [Add.code_injective]
  rw [conv] at stop
  exact (Exec.assign (r:=118) get).seq (Exec.assign (r:=119) stop)

/-- The finite set is used only in the correctness proof. At entry to
the body, exactly its members have already been processed. The current
dart is new, and every noninitial dart in the prefix has a predecessor
in the processed set. -/
structure Prefix (G : Rotation n e f) (d a : Plane.Dart e)
    (S : Finset (Plane.Dart e)) : Prop where
  cursor : G.tail a = G.tail d
  part : ∀ b ∈ S, G.tail b = G.tail d
  first : d ∈ insert a S
  fresh : a ∉ S
  before : ∀ b ∈ insert a S, b = d ∨ ∃ c ∈ S, next G c = b
  after : ∀ b ∈ S, next G b ∈ insert a S

variable {S : Finset (Plane.Dart e)}
namespace Prefix

theorem start (G : Rotation n e f) (d : Plane.Dart e) : Prefix G d d ∅ := by
  constructor <;> simp

private theorem turn (G : Rotation n e f) (d : Plane.Dart e) :
    G.tail (next G d) = G.tail d := by simp [next,G.follows]

theorem progress (h : Prefix G d a S) (ne : next G a ≠ d) :
    Prefix G d (next G a) (insert a S) := by
  refine ⟨(turn _ _).trans h.cursor,?_,Finset.mem_insert_of_mem h.first,?_,?_,?_⟩
  · intro b m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact h.cursor
    · exact h.part _ m
  · intro back
    obtain ⟨c,m,eq⟩ := (h.before _ back).resolve_left ne
    have same := congrArg rev (G.injective _ _ eq)
    rw [rev_rev,rev_rev] at same
    exact h.fresh (same ▸ m)
  · intro b m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact .inr ⟨a,Finset.mem_insert_self _ _,rfl⟩
    exact (h.before b m).imp_right fun ⟨c,hc,e⟩ => ⟨c,Finset.mem_insert_of_mem hc,e⟩
  · intro b m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (h.after _ m)

theorem subset (h : Prefix G d a S) :
    insert a S ⊆ Finset.univ.filter (fun b => G.tail b = G.tail d) := by
  intro b hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_insert.mp hb with rfl|hb
  · exact h.cursor
  exact h.part _ hb

theorem size (h : Prefix G d a S) : S.card + 1 ≤ Sparse.degree G (G.tail d) := by
  have le := Finset.card_le_card h.subset
  rw [Finset.card_insert_of_notMem h.fresh] at le
  exact le

theorem complete (h : Prefix G d a S) (stop : next G a = d) :
    insert a S = Finset.univ.filter (fun b => G.tail b = G.tail d) := by
  apply Finset.Subset.antisymm h.subset
  intro b hb
  have all (c) (p : Orbit (next G) d c) : c ∈ insert a S := by
    induction p with
    | refl => exact h.first
    | @next u _ ih =>
      rcases Finset.mem_insert.mp ih with rfl|hu
      · rw [stop]; exact h.first
      exact h.after u hu
  exact all b (G.rotation _ _ ((Finset.mem_filter.mp hb).2.symm))

end Prefix

open Classical in
noncomputable def seen (G : Rotation n e f) (S : Finset (Plane.Dart e)) (y : Fin (n+1)) : ℕ :=
  if ∃ b ∈ S, G.head b = y then 1 else 0

theorem seen_small (G : Rotation n e f) (S : Finset (Plane.Dart e)) (y : Fin (n+1)) :
    seen G S y ≤ 1 := by unfold seen; split <;> decide

theorem seen_insert (G : Rotation n e f) (S : Finset (Plane.Dart e))
    (a : Plane.Dart e) (y : Fin (n+1)) :
    seen G (insert a S) y = if G.head a = y then 1 else seen G S y := by
  classical
  have iff' : (∃ b ∈ insert a S, G.head b = y) ↔ G.head a = y ∨ ∃ b ∈ S, G.head b = y := by
    simp
  unfold seen
  rw [if_congr iff' rfl rfl]
  split_ifs <;> grind

open Classical

theorem seen_answer (G : Rotation n e f) (d : Plane.Dart e) (y : Fin (n+1)) :
    seen G (Finset.univ.filter (fun b => G.tail b = G.tail d)) y =
      (decide (G.H (G.tail d) y)).toNat := by
  classical
  have iff' : (∃ b ∈ Finset.univ.filter (fun b => G.tail b = G.tail d), G.head b = y) ↔
      G.H (G.tail d) y := by simp [Plane.Rotation.H,adj,Plane.Rotation.head]
  unfold seen
  rw [if_congr iff' rfl rfl]
  split <;> simp_all

theorem iteration (word : 2*e+10 < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s G) (arr : Arrays s G)
    (atD : s.regs 115 = idx d) (atY : s.regs 116 = y.val)
    (atA : s.regs 118 = idx a) (prior : s.regs 117 = seen G S y) :
    ∃ u, Exec w body s u 22 ∧ Endpoints u G ∧ Arrays u G ∧
      u.regs 115 = idx d ∧ u.regs 116 = y.val ∧ u.regs 118 = idx (next G a) ∧
      u.regs 117 = seen G (insert a S) y ∧ u.regs 119 = if next G a = d then 0 else 1 := by
  let r := s.setReg 120 (G.head a).val
  let ans := if G.head a = y then 1 else r.regs 117
  let q := r.setReg 117 ans
  have fetch := read word vn ends atA
  have test := update (s:=r) vn atY (show r.regs 120 = (G.head a).val from rfl)
    (show r.regs 117 ≤ 1 from by change s.regs 117 ≤ 1; rw [prior]; exact seen_small _ _ _)
  have step := advance_spec (s:=q) word arr atD atA
  refine ⟨_,fetch.seq (test.seq step),ends,arr,atD,atY,rfl,?_,rfl⟩
  change ans = seen G (insert a S) y
  rw [seen_insert,← prior]
  rfl

theorem scan_spec (k : ℕ) (word : 2*e+10 < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s G) (arr : Arrays s G)
    (atD : s.regs 115 = idx d) (atY : s.regs 116 = y.val)
    (atA : s.regs 118 = idx a) (prior : s.regs 117 = seen G S y) (go : s.regs 119 = 1)
    (path : Prefix G d a S) (count : Sparse.degree G (G.tail d) = S.card + k) :
    ∃ t, Exec w scan s t (23*k+1) ∧
      t.regs 117 = (decide (G.H (G.tail d) y)).toNat := by
  induction k generalizing a S s with
  | zero => have := path.size; omega
  | succ k ih =>
    obtain ⟨u,run,he,ha,start,target,cursor,ans,flag⟩ :=
      iteration word vn ends arr atD atY atA prior
    have cond := eval go (show 1 < 2^w by omega)
    have inc := Finset.card_insert_of_notMem path.fresh
    by_cases stop : next G a = d
    · rw [ite_eq_left stop] at flag
      have done := path.complete stop
      have full : (insert a S).card = Sparse.degree G (G.tail d) := congrArg Finset.card done
      have small : k = 0 := by omega
      subst k
      rw [done,seen_answer] at ans
      exact ⟨u,Exec.while_true cond (by decide) run
        (Exec.while_false (eval flag (by omega))),ans⟩
    · rw [ite_eq_right stop] at flag
      obtain ⟨t,tail,h⟩ := ih he ha start target cursor ans flag
        (path.progress stop) (by omega)
      rw [show 23*(k+1)+1 = 1+22+(23*k+1) by omega]
      exact ⟨t,Exec.while_true cond (by decide) run tail,h⟩

theorem execute (word : 2*e+10 < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s G) (arr : Arrays s G)
    (atD : s.regs 115 = idx d) (atY : s.regs 116 = y.val) :
    ∃ t, Exec w (.seq init scan) s t (23 * Sparse.degree G (G.tail d) + 7) ∧
      t.regs 117 = (decide (G.H (G.tail d) y)).toNat := by
  let r := s.setReg 117 0
  let q := r.setReg 118 (idx d)
  let u := q.setReg 119 1
  have start : Exec w init s u 6 := (Exec.assign (r:=117) (eval_const (s:=s) (show 0 < 2^w by omega))).seq
    ((Exec.assign (r:=118) (eval (show r.regs 115 = idx d from atD) (show idx d < 2^w by have := Add.bound d; omega))).seq
       (Exec.assign (r:=119) (eval_const (s:=q) (show 1 < 2^w by omega))))
  have ans : u.regs 117 = seen G ∅ y := by
    change 0 = _
    simp [seen]
  obtain ⟨t,loop,h⟩ := scan_spec (Sparse.degree G (G.tail d)) (s:=u) word vn ends arr
    atD atY (show u.regs 118 = idx d from rfl) ans rfl (Prefix.start G d) (by simp)
  rw [show 23 * Sparse.degree G (G.tail d) + 7 = 6 + (23 * Sparse.degree G (G.tail d) + 1)
      by omega]
  exact ⟨t,start.seq loop,h⟩

end Neighbor

def neighbor : Cmd := .seq Neighbor.init Neighbor.scan

variable {n e f w : ℕ} {G : Rotation n e f} {s : State} {d : Plane.Dart e} {y : Fin (n+1)}

open Classical in
theorem ram_neighbor (word : 2*e+10 < 2^w) (vn : n+1 < 2^w)
    (ends : Endpoints s G) (arr : Arrays s G)
    (start : s.regs 115 = idx d) (target : s.regs 116 = y.val) :
    ∃ t, Exec w neighbor s t (23 * Sparse.degree G (G.tail d) + 7) ∧
      t.regs 117 = (decide (G.H (G.tail d) y)).toNat ∧
      t.arrs = s.arrs ∧ ∀ j : ℕ, j < 117 ∨ 120 < j → t.regs j = s.regs j := by
  obtain ⟨t,run,h⟩ := Neighbor.execute word vn ends arr start target
  refine ⟨t,run,h,?_,?_⟩
  · funext j
    apply run.arrs_eq_of_not_mem_writtenArrs
    have empty : neighbor.writtenArrs = ∅ := by decide
    change j ∉ neighbor.writtenArrs
    simp [empty]
  · intro j outside
    apply run.regs_eq_of_not_mem_writtenRegs
    have small : neighbor.writtenRegs ⊆ {117,118,119,120} := by decide
    intro h
    have mem := small h
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> omega

#print axioms ram_neighbor

end DFlat.Ram.Physical
