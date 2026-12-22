import RamCheap
import RamInsert

/-! Compile the local diagonal decision to RAM. The only unbounded
operation in the decision is a single neighbor scan from register 115. -/
namespace DFlat.Ram.Physical.Pick
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Plane.Rotation Plane.Rotation.Insert Sparse Cheap
variable {n m f w : ℕ} {G : Rotation n m f} {s : State} {a : Plane.Dart m}

structure Tables (w : ℕ) (G : Rotation n m f) (s : State) : Prop where
  word : 2*m+10 < 2^w
  vn : n+1 < 2^w
  ends : Endpoints s G
  table : Arrays s G
  deg : ∀ x, (s.arrs 223)[x.val]? = some (degree G x)

theorem Tables.set (t : Tables w G s) {r} (h : r ≠ 37) (v) : Tables w G (s.setReg r v) :=
  ⟨t.word,t.vn,⟨by simp [Ne.symm h,t.ends.1],t.ends.2⟩,t.table,t.deg⟩

def mux (flag a b : Expr) : Expr :=
  .op .add (.op .mul flag a) (.op .mul (.op .sub (.const 1) flag) b)

def go (u : Expr) := Expr.read 221 u
def tip (u : Expr) : Expr :=
  let i := Expr.op .div u (.const 2)
  mux (.op .mod u (.const 2)) (.read 36 i) (.read 37 i)
def score (u : Expr) := Expr.read 223 (tip u)
def cost (u : Expr) : Expr :=
  let v := score u
  .op .sub v (.op .sub v (score (go (go u))))

theorem val_lt {E : Expr} {v} (p : E.eval w s = some v) : v < 2^w := by
  exact Expr.eval_lt p

theorem mux_value {E A B : Expr} {x y} {k : Bool} (big : 1 < 2^w)
    (cond : E.eval w s = some k.toNat) (a : A.eval w s = some x) (b : B.eval w s = some y) :
    (mux E A B).eval w s = some (if k then x else y) := by
  have sx := val_lt a
  have sy := val_lt b
  have one := eval_const (s:=s) big
  unfold mux
  have mul {P Q : Expr} {r u} (p : P.eval w s = some r) (q : Q.eval w s = some u)
      (lim : r*u < 2^w) : (Expr.op .mul P Q).eval w s = some (r*u) :=
    (eval_op p q).trans (checkWord_of_lt lim)
  have bit := Bool.toNat_le k
  have inv : (Expr.op .sub (.const 1) E).eval w s = some (1-k.toNat) :=
    (eval_op one cond).trans (checkWord_of_lt (by omega))
  rw [eval_op (mul cond a (by cases k <;> simp [sx])) (mul inv b (by cases k <;> simp [sy]))]
  cases k <;> simp [BinOp.eval,BinOp.raw,sx,sy]

theorem step (T : Tables w G s) {E : Expr} (h : E.eval w s = some (idx a)) :
    (go E).eval w s = some (idx (G.step a)) := by
  have := T.word
  exact eval_read h (T.table a).2 ((Add.bound _).trans (by omega))

theorem reg (T : Tables w G s) {r} (ha : s.regs r = idx a) :
    (Expr.reg r).eval w s = some (idx a) := by
  have := T.word
  simp [ha,show idx a < 2^w by have := Add.bound a; omega]

theorem tip_ok (T : Tables w G s) {E : Expr} (h : E.eval w s = some (idx a)) :
    (tip E).eval w s = some (G.head a).val := by
  have := T.word
  have v := T.vn
  have two := eval_const (s:=s) (show 2 < 2^w by omega)
  have div : (Expr.op .div E (.const 2)).eval w s = some a.1.val := by
    rw [eval_op h two]
    simp [BinOp.eval,BinOp.raw,Add.half,show a.1.val < 2^w by omega]
  have bit : (Expr.op .mod E (.const 2)).eval w s = some a.2.toNat := by
    rw [eval_op h two]
    simp [BinOp.eval,BinOp.raw,Add.tailBit,Nat.lt_of_le_of_lt (Bool.toNat_le _) (by omega : 1 < 2^w)]
  have u := eval_read div (T.ends.2 (a.1,false)) (by omega)
  have z := eval_read div (T.ends.2 (a.1,true)) (by omega)
  have p := mux_value (by omega) bit u z
  obtain ⟨i,_|_⟩ := a <;> exact p

theorem score_ok (T : Tables w G s) {E : Expr} (h : E.eval w s = some (idx a)) :
    (score E).eval w s = some (degree G (G.head a)) := by
  have := T.word
  have l := Finset.card_le_univ (Finset.univ.filter fun d => G.tail d = G.head a)
  simp only [Plane.Dart,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at l
  exact eval_read (tip_ok T h) (T.deg _) (l.trans_lt (by omega))

theorem cost_ok (T : Tables w G s) {E : Expr} (h : E.eval w s = some (idx a)) :
    (cost E).eval w s = some (testCost G a) := by
  have i := score_ok T h
  have j := score_ok T (step T (step T h))
  have sub {A B : Expr} {x y} (hx : A.eval w s = some x) (hy : B.eval w s = some y) :
      (Expr.op .sub A B).eval w s = some (x-y) := by
    rw [eval_op hx hy]
    exact checkWord_of_lt ((Nat.sub_le _ _).trans_lt (val_lt hx))
  have eq : ∀ x y : ℕ, x-(x-y) = min x y := by intros;omega
  have r := sub i (sub i j)
  rw [eq] at r
  exact r

theorem cmp {E F : Expr} {i j} (w1 : 1 < 2^w) (a : E.eval w s = some i)
    (b : F.eval w s = some j) :
    (Expr.op .le E F).eval w s = some (decide (i ≤ j)).toNat := by
  rw [eval_op a b]
  by_cases hi : i ≤ j <;> simp [BinOp.eval,BinOp.raw,hi,w1]

def start : Expr :=
  let u := Expr.reg 106
  mux (.op .eq (tip u) (tip (go (go (go u))))) (go u) u

def pickExp (wantLower : Bool) : Expr :=
  let u := Expr.reg 107
  mux (.op .le (cost u) (cost (go u)))
    (if wantLower then u else go u) (if wantLower then go u else u)

theorem start_ok (T : Tables w G s) (h : s.regs 106 = idx a) :
    start.eval w s = some (idx (first G a)) := by
  have := T.word
  have i := reg T h
  have t := step T i
  have j := tip_ok T (step T (step T t))
  have eq := (eval_op (bop:=.eq) (tip_ok T i) j).trans (binop_eq (by omega))
  have key : (G.head a).val = (G.head (d G a)).val ↔ G.head a = G.head (d G a) :=
    Fin.ext_iff.symm
  by_cases p : G.head a = G.head (d G a)
  · rw [ite_eq_left (key.mpr p)] at eq
    unfold first
    rw [ite_eq_left p]
    exact mux_value (k:=true) (by omega) eq t i
  · rw [ite_eq_right (mt key.mp p)] at eq
    unfold first
    rw [ite_eq_right p]
    exact mux_value (k:=false) (by omega) eq t i

theorem select_ok (T : Tables w G s) (h : s.regs 107 = idx a) :
    (pickExp true).eval w s = some (idx (lower G a)) ∧
    (pickExp false).eval w s = some (idx (Cheap.other G a)) := by
  have := T.word
  have i := reg T h
  have j := step T i
  have test := cmp (by omega) (cost_ok T i) (cost_ok T j)
  have one := mux_value (by omega) test i j
  have two := mux_value (by omega) test j i
  by_cases p : testCost G a ≤ testCost G (G.step a) <;>
    simp only [lower,Cheap.other,p,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] at * <;>
    exact ⟨one,two⟩

def prepare := Cmd.seq (.assign 107 start)
  (.seq (.assign 108 (pickExp true)) (.assign 109 (pickExp false)))

theorem prep (T : Tables w G s) (h : s.regs 106 = idx a) :
    ∃ t k, Exec w prepare s t k ∧ k ≤ 1000 ∧ Tables w G t ∧
    t.regs 108 = idx (lower G (first G a)) ∧ t.regs 109 = idx (Cheap.other G (first G a)) ∧
    t.arrs = s.arrs ∧ t.regs 106 = idx a := by
  let u := s.setReg 107 (idx (first G a))
  have tu : Tables w G u := T.set (by decide) _
  have lo := (select_ok (a:=first G a) tu rfl).1
  let v := u.setReg 108 (idx (lower G (first G a)))
  have tv : Tables w G v := tu.set (by decide) _
  have hi := (select_ok (a:=first G a) tv rfl).2
  exact ⟨_,_,(Exec.assign (r:=107) (start_ok T h)).seq ((Exec.assign (r:=108) lo).seq
    (Exec.assign (r:=109) hi)),by decide,tv.set (by decide) _,rfl,rfl,rfl,h⟩

def near (G : Rotation n m f) (a : Plane.Dart m) :=
  if degree G (G.head a) ≤ degree G (G.head (c G a)) then a else c G a

def far (G : Rotation n m f) (a : Plane.Dart m) :=
  if degree G (G.head a) ≤ degree G (G.head (c G a)) then c G a else a

def testDir : Expr := .op .le (score (.reg 108)) (score (go (go (.reg 108))))
def src := mux testDir (go (.reg 108)) (go (go (go (.reg 108))))
def dst := mux testDir (tip (go (go (.reg 108)))) (tip (.reg 108))

theorem near_far (G : Rotation n m f) (a : Plane.Dart m) :
    degree G (G.tail (G.step (near G a))) = testCost G a ∧
    (Scan.available G a ↔ G.head (near G a) ≠ G.head (far G a) ∧
      ¬ G.H (G.tail (G.step (near G a))) (G.head (far G a))) := by
  have symm {u v} (p : G.H u v) : G.H v u := by
    obtain ⟨x,rfl,rfl⟩ := p
    exact ⟨rev x,rfl,by rw [rev_rev]⟩
  simp only [G.follows,← show ∀ i, G.head i = G.tail (rev i) from fun _ => rfl]
  unfold near far testCost Scan.available
  split
  · exact ⟨(min_eq_left (by assumption)).symm,Iff.rfl⟩
  · exact ⟨(min_eq_right (by omega)).symm,and_congr ne_comm (not_congr ⟨symm,symm⟩)⟩

theorem args (T : Tables w G s) (ha : s.regs 108 = idx a) :
    src.eval w s = some (idx (G.step (near G a))) ∧
    dst.eval w s = some (G.head (far G a)).val := by
  have := T.word
  have i := reg T ha
  have j := step T (step T i)
  have test := cmp (by omega) (score_ok T i) (score_ok T j)
  have one := mux_value (by omega) test (step T i) (step T j)
  have two := mux_value (by omega) test (tip_ok T j) (tip_ok T i)
  by_cases p : degree G (G.head a) ≤ degree G (G.head (c G a)) <;>
    simp only [near,far,c] at * <;>
    simp only [p,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true] at * <;>
    exact ⟨one,two⟩

def load := Cmd.seq prepare (.seq (.assign 115 src) (.assign 116 dst))
abbrev low (G : Rotation n m f) (a : Plane.Dart m) := lower G (first G a)
abbrev alt (G : Rotation n m f) (a : Plane.Dart m) := Cheap.other G (first G a)

theorem load_spec (T : Tables w G s) (h : s.regs 106 = idx a) :
    ∃ t k, Exec w load s t k ∧ k ≤ 1500 ∧ Tables w G t ∧
    t.regs 108 = idx (low G a) ∧ t.regs 109 = idx (alt G a) ∧
    t.arrs = s.arrs ∧ t.regs 106 = idx a ∧
    t.regs 115 = idx (G.step (near G (low G a))) ∧
    t.regs 116 = (G.head (far G (low G a))).val := by
  obtain ⟨u,k,run,time,TU,lo,hi,same,atA⟩ := prep T h
  let v := u.setReg 115 (idx (G.step (near G (low G a))))
  have tv : Tables w G v := TU.set (by decide) _
  have l := Exec.assign (r:=115) (args TU lo).1
  have r := Exec.assign (r:=116) (args tv (a:=low G a) lo).2
  exact ⟨_,_,run.seq (l.seq r),Nat.add_le_add time (by decide : (src.cost+1)+(dst.cost+1) ≤ 500),
    tv.set (by decide) _,lo,hi,same,atA,rfl,rfl⟩

end DFlat.Ram.Physical.Pick
