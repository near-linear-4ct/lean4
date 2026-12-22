import RamChooser
import RamNeighbor
import RamDegrees

/-! Linear-time RAM completion of a simple connected spherical rotation. -/
namespace DFlat.Ram.Physical
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Rotation.Insert
variable {n m f w : ℕ} {R : Rotation n m f} {s : State} {a : Plane.Dart m}

namespace Pick

def same := Expr.op .eq (tip (.reg 108)) (tip (go (go (.reg 108))))
def fallback : Cmd := .assign 100 (.reg 109)
def useFirst : Cmd := .assign 100 (.reg 108)
def choose : Cmd := .ite same fallback (.ite (.reg 117) fallback useFirst)

open Classical in
theorem choose_ok (t : Tables w R s) (l : s.regs 108 = idx (low R a))
    (r : s.regs 109 = idx (alt R a))
    (check : s.regs 117 = (decide (R.H (R.tail (R.step (near R (low R a))))
      (R.head (far R (low R a))))).toNat) :
    ∃ k, Exec w choose s (s.setReg 100 (idx (Cheap.pick R a))) k ∧ k ≤ 100 := by
  have := t.word
  have i := reg t l
  have j := reg t r
  have eq := (eval_op (bop:=.eq) (tip_ok t i) (tip_ok t (step t (step t i)))).trans
    (binop_eq (by omega))
  let b := low R a
  have test : same.eval w s = some (if R.head b = R.head (c R b) then 1 else 0) := by
    simp only [← Fin.ext_iff] at eq;exact eq
  have move : Exec w fallback s (s.setReg 100 (idx (alt R a))) 2 := Exec.assign j
  have take : Exec w useFirst s (s.setReg 100 (idx (low R a))) 2 := Exec.assign i
  by_cases e : R.head b = R.head (c R b)
  · rw [ite_eq_left e] at test
    have no : ¬ Scan.available R (low R a) := fun q => q.1 e
    rw [Cheap.pick,ite_eq_right no]
    exact ⟨_,Exec.ite_true test (by decide) move,by decide⟩
  rw [ite_eq_right e] at test
  have ne : R.head (near R b) ≠ R.head (far R b) := by
    unfold near far;split <;> first | exact e | exact Ne.symm e
  have iff' := (near_far R b).2
  by_cases ed : R.H (R.tail (R.step (near R b))) (R.head (far R b))
  · have flag : (Expr.reg 117).eval w s = some 1 := by
      have j : s.regs 117 = 1 := check.trans (by simp [b] at ed; simp [ed])
      simp [j,show 1 < 2^w by omega]
    have no : ¬Scan.available R (low R a) := fun h => (iff'.mp h).2 ed
    rw [Cheap.pick,ite_eq_right no]
    exact ⟨_,Exec.ite_false test (Exec.ite_true flag (by decide) move),by decide⟩
  · have flag : (Expr.reg 117).eval w s = some 0 := by
      have j : s.regs 117 = 0 := check.trans (by simp [b] at ed; simp [ed])
      simp [j]
    have yes := iff'.mpr ⟨ne,ed⟩
    rw [Cheap.pick,ite_eq_left yes]
    exact ⟨_,Exec.ite_false test (Exec.ite_false flag take),by decide⟩

def decideDart := Cmd.seq load (.seq neighbor choose)

theorem decision (t : Tables w R s) (start : s.regs 106 = idx a) :
    ∃ u k, Exec w decideDart s u k ∧ k ≤ 1610 + 23 * Cheap.fee R a ∧
      Tables w R u ∧ u.arrs = s.arrs ∧ u.regs 106 = idx a ∧ u.regs 100 = idx (Cheap.pick R a) := by
  obtain ⟨v,k,run,tm,tv,lo,hi,arr,cur,src,dst⟩ := load_spec t start
  obtain ⟨y,go,flag,mem,keep⟩ := ram_neighbor (y:=R.head (far R (low R a)))
    tv.word tv.vn tv.ends tv.table src dst
  have ty : Tables w R y := by
    refine ⟨tv.word,tv.vn,⟨(keep 37 (by decide)).trans tv.ends.1,?_⟩,?_,?_⟩
    · rw [mem];exact tv.ends.2
    · unfold Arrays;rw [mem];exact tv.table
    · rw [mem];exact tv.deg
  obtain ⟨j,select,bound⟩ := choose_ok (a:=a) ty
    ((keep 108 (by decide)).trans lo) ((keep 109 (by decide)).trans hi) flag
  have eq : Sparse.degree R (R.tail (R.step (near R (low R a)))) = Cheap.fee R a :=
    (near_far R _).1
  exact ⟨_,_,run.seq (go.seq select),by omega,ty.set (by decide) _,
    mem.trans arr,(keep _ (by decide : 106 < 117 ∨ 120 < 106)).trans cur,rfl⟩

end Pick

namespace Complete
open Pick
def more := Expr.op .lt (.reg 106) (.op .mul (.const 2) (.reg 37))
def tri := Expr.op .eq (go (go (go (.reg 106)))) (.reg 106)
def inc := Cmd.assign 106 (.op .add (.reg 106) (.const 1))
def body := Cmd.ite tri inc (.seq decideDart Degree.insertProg)
def loop := Cmd.while more body

theorem cond (t : Tables w R s) {i} (atI : s.regs 106 = i) (le : i ≤ 2*m) :
    more.eval w s = some (if i < 2*m then 1 else 0) := by
  have := t.word
  have n : (Expr.reg 37).eval w s = some m := by simp [t.ends.1, show m < 2^w by omega]
  have v : (Expr.reg 106).eval w s = some i := by simp [atI,show i < 2^w by omega]
  have top : (Expr.op .mul (.const 2) (.reg 37)).eval w s = some (2*m) :=
    (eval_op (eval_const (by omega)) n).trans (checkWord_of_lt (by omega))
  exact (eval_op v top).trans (binop_lt (by omega))

theorem test (t : Tables w R s) (start : s.regs 106 = idx a) :
    tri.eval w s = some (if R.step (R.step (R.step a)) = a then 1 else 0) := by
  have := t.word
  have i := reg t start
  have eq := (eval_op (bop:=.eq) (step t (step t (step t i))) i).trans (binop_eq (by omega))
  rw [if_congr (show idx (R.step (R.step (R.step a))) = idx a ↔ R.step (R.step (R.step a)) = a from
    ⟨Add.code_injective,congrArg idx⟩) rfl rfl] at eq
  exact eq

theorem advance (t : Tables w R s) (start : s.regs 106 = idx a)
    (ok : Scan.done R a) :
    Exec w body s (s.setReg 106 (idx a + 1)) 10 := by
  have := t.word
  have := Add.bound a
  have eq := test t start
  unfold Scan.done at ok
  rw [ite_eq_left ok] at eq
  have add := (eval_op (bop:=.add) (reg t start) (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (by omega))
  exact Exec.ite_true eq (by decide) (Exec.assign add)

theorem add (t : Tables w R s) (start : s.regs 106 = idx a)
    (long : ¬ Scan.done R a) (p : R.Diagonal (Cheap.pick R a))
    {M} (cap : Capacity s M) (size : m+1 ≤ M) (word : 2*M+10 < 2^w) :
    ∃ u k, Exec w body s u k ∧ k ≤ 1800+23*Cheap.fee R a ∧
      Tables w (inserted p) u ∧ Capacity u M ∧ u.regs 106 = idx a ∧
      u.arrs inArr = s.arrs inArr := by
  obtain ⟨y,k,ex,tm,ty,ar,cur,atA⟩ := decision t start
  have eq := test t start
  unfold Scan.done at long
  rw [ite_eq_right long] at eq
  have small : Capacity y (m+1) := by
    unfold Capacity;rw [ar];unfold Capacity at cap;omega
  obtain ⟨u,run,en,out,de,len,keep,regs⟩ := ram_insert_degrees p (by omega)
    ty.vn small ty.ends ty.table ty.deg atA
  refine ⟨u,_,Exec.ite_false eq (ex.seq run),?_,⟨by omega,t.vn,en,out,de⟩,?_,
    (regs _ (by decide) (by decide)).trans cur,?_⟩
  · rw [show tri.cost = 6 from rfl];omega
  · unfold Capacity; simp only [len,ar];exact cap
  · rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide),ar]

theorem execute {i k q M g} {A : Rotation n M g}
    (trace : Cheap.Run R i k q A) (word : 2*M+10 < 2^w)
    (t : Tables w R s) (cap : Capacity s M) (start : s.regs 106 = i) :
    ∃ u j, Exec w loop s u j ∧ j ≤ 1810*k + 23*q + 5 ∧
      Tables w A u ∧ Capacity u M ∧ u.arrs inArr = s.arrs inArr := by
  induction trace generalizing s with
  | halt =>
    have eq := cond t start le_rfl
    rw [ite_eq_right (Nat.lt_irrefl _)] at eq
    exact ⟨_,_,Exec.while_false eq,le_rfl,t,cap,rfl⟩
  | skip x ix ok rest ih =>
    subst_vars
    have lt := Scan.bound x
    have eq := cond t start lt.le
    rw [ite_eq_left lt] at eq
    have go := advance t start ok
    obtain ⟨u,j,ex,tm,out,room,input⟩ := ih word (t.set (r:=106) (by decide) (idx x + 1)) cap
      rfl
    exact ⟨u,_,Exec.while_true eq (by decide) go ex,by rw [show more.cost = 5 from rfl];omega,
      out,room,input⟩
  | add x ix long p rest ih =>
    subst_vars
    have lt := Scan.bound x
    have eq := cond t start lt.le
    rw [ite_eq_left lt] at eq
    obtain ⟨_,j,aug,_⟩ := rest.count
    have size := aug.preserves.1
    obtain ⟨v,l,ex,tm,tv,room,cur,input⟩ := add t start long p cap (by omega) word
    obtain ⟨u,k,run,time,out,fin,keep⟩ := ih word tv room cur
    exact ⟨_,_,Exec.while_true eq (by decide) ex run,by rw [show more.cost = 5 from rfl];omega,
      out,fin,keep.trans input⟩

end Complete

def completeProgram := Cmd.seq Degree.init
  (.seq (.assign 106 (.const 0)) Complete.loop)

def triangulateProgram := Cmd.seq (.seq Flex.rotationProgram Reserve.program) completeProgram

/-- Triangulate in place, from the already reserved rotation. -/
theorem ram_completion {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (csr : CSR G x) (input : s.arrs inArr = x)
    (simpR : R.Simple) (sph : R.Spherical) (ord : 4 ≤ n+1)
    (ends : Endpoints s R) (arr : Arrays s R) (cap : Capacity s (3*(n+1)-6))
    (word : 2*(3*(n+1)-6)+10 < 2^w) :
    ∃ t steps, Exec w completeProgram s t steps ∧ steps ≤ 16800*(n+1) ∧
      t.arrs inArr = x ∧ ∃ M g, ∃ A : Rotation n M g, A.Triangulated ∧
        M = 3*(n+1)-6 ∧ R.Augments (3*(n+1)-6-m) A ∧
        Endpoints t A ∧ Arrays t A ∧ Degrees t A := by
  obtain ⟨M,g,A,q,tri,trace,touch,au⟩ := Cheap.linear simpR sph ord
  have sz := tri.size_exact
  have le := simpR.edge_bound sph (by omega)
  obtain ⟨u,j,init,tm,iu,en,ar,cp,de,_⟩ :=
    ram_degrees_layout csr input ends arr cap (by omega) (by omega : 2*(m+1)<2^w)
  have tab : Pick.Tables w R u := ⟨by omega,by omega,en,ar,de⟩
  have zero := Exec.assign (r:=106) (eval_const (s:=u) (show 0 < 2^w by omega))
  obtain ⟨t,k,ex,time,post,_,keep⟩ := Complete.execute trace (by omega)
    (tab.set (r:=106) (by decide) 0) (by rw [sz];exact cp) rfl
  exact ⟨_,_,init.seq (zero.seq ex),by simp only [Expr.cost_const];omega,
    keep.trans iu,M,g,A,tri,sz,au,post.ends,post.table,post.deg⟩

/-- One fixed program, no rotation in the input. Output the actual arrays
of a simple spherical triangulation containing all original edges. -/
theorem ram_triangulate {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (csr : CSR G x) (plane : Planar G) (conn : G.Connected) (ord : 4 ≤ n+1)
    (width : wordSize 42 (n+1) ≤ w) (input : s.arrs inArr = x) :
    ∃ t k, Exec w triangulateProgram s t k ∧ k ≤ 34000*(n+1+1) ∧
      t.arrs inArr = x ∧ ∃ M g, ∃ A : Rotation n M g, A.Triangulated ∧
        M = 3*(n+1)-6 ∧ (∀ i j, G.Adj i j → A.H i j) ∧
        Endpoints t A ∧ Arrays t A ∧ Degrees t A := by
  have : Nontrivial (Fin (n+1)) :=
    ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨u,hu⟩ := conn.preconnected.exists_adj_of_nontrivial 0
  obtain ⟨r,j,init,tm,inp,cap,m,f,R,size,sph,adj,ends,arr⟩ :=
    ram_rotation_reserved csr plane conn ⟨⟨(0,u),hu⟩⟩ (by omega) width input
  have wide := Nat.le_trans (wordSize_mono_left (by decide : 3 ≤ 42) _) width
  have big := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 3) (n+1))
    (Nat.pow_le_pow_right (by decide) wide)
  have low : 36 ≤ (n+1+2)^2 := Nat.pow_le_pow_left (by omega : 6 ≤ n+1+2) 2
  have lim := Nat.mul_le_mul_right (n+1+2) low
  rw [show 3 = 2+1 from rfl,Nat.pow_succ] at big
  obtain ⟨noLoop,unique⟩ := simple_darts size adj
  obtain ⟨t,k,run,time,keep,M,g,A,tri,mm,aug,en,ar,de⟩ :=
    ram_completion (w:=w) csr inp (R:=R) ⟨noLoop,unique⟩ sph ord ends arr cap (by omega)
  exact ⟨_,_,init.seq run,by omega,keep,M,g,A,tri,mm,
    fun a b h => aug.preserves.2.2 a b ((adj _ _).mpr h),en,ar,de⟩

#print axioms ram_triangulate
end DFlat.Ram.Physical
