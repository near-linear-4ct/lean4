import RamBoardInput
import RamBoardScatter
import RamFinite

/-! The RAM patch for a single face. The five finite templates determine
where to write. Vertex and edge labels stay in the word-RAM expressions. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f w : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} {s : State}

def stable (a : Arr) : Prop := a = 636 ∨ a = 637 ∨ a = 639 ∨ a = 700

def edgeCapacity (e k : Nat) := e+5*k

structure FaceRead (s : State) (o : B.Ordering) (drop : J f → Nat)
    (i : Fin o.rings.length) : Prop where
  packed : PiecePacked s G
  rows : FaceRows s o drop
  atRow : s.regs 705 = i.val
  edgeBase : s.regs 701 = B.edgeBase o i.val
  vertexBase : s.regs 702 = B.vertexBase o i.val

structure AtFace (s : State) (o : B.Ordering) (drop : J f → Nat)
    (i : Fin o.rings.length) : Prop extends FaceRead s o drop i where
  room : ∀ a, a = 36 ∨ a = 37 ∨ a = 640 → (s.arrs a).length = edgeCapacity e o.rings.length
  dartRoom : (s.arrs 221).length = 2*edgeCapacity e o.rings.length

def rimWord : Nat → Expr
  | 0 => recordWord 1
  | i+1 => .read 639 (rimWord i)

def extraEdge (i : Nat) : Expr := .op .add (.reg 701) (.const i)

def dartWord (k : Kind) (d : Nat) : Expr :=
  if d < rim k then rimWord d else
    .op .add (.op .mul (.const 2) (extraEdge (number k d))) (.const (back k d).toNat)

def tailWord (p : Expr) : Expr :=
  let i := Expr.op .div p (.const 2)
  let b := Expr.op .mod p (.const 2)
  .op .add (.op .mul (.op .sub (.const 1) b) (.read 636 i)) (.op .mul b (.read 637 i))

def vertexWord (i : Nat) : Expr :=
  if i = 5 then .reg 702 else tailWord (rimWord i)

def killWord (i : Nat) : Expr := .op .eq (recordWord 2) (.const (i+3))

def stepWrites (k : Kind) : List Write := (List.range (span k)).map fun d =>
  ⟨221,dartWord k d,dartWord k (step k d)⟩

def edgeWrites (k : Kind) : List Write := (List.range (added k)).flatMap fun i =>
  [⟨36,extraEdge i,vertexWord (fromV k (extra k i false))⟩,
   ⟨37,extraEdge i,vertexWord (fromV k (extra k i true))⟩,
   ⟨640,extraEdge i,killWord i⟩]

def faceWrites (k : Kind) : List Write := stepWrites k ++ edgeWrites k

def dartNumber (B : Tile.Board G) (o : B.Ordering) (row : Fin o.rings.length) (d : Nat) : Nat :=
  let j := o.rings.get row
  if d < rim (B.kind j) then idx ((B.poly j).dart d)
  else 2*(B.edgeBase o row.val+number (B.kind j) d)+(back (B.kind j) d).toNat

def vertexNumber (B : Tile.Board G) (o : B.Ordering) (row : Fin o.rings.length) (i : Nat) : Nat :=
  if i = 5 then B.vertexBase o row.val else (G.tail ((B.poly (o.rings.get row)).dart i)).val

def stepEdits (B : Tile.Board G) (o : B.Ordering) (row : Fin o.rings.length) : List Edit :=
  let k := B.kind (o.rings.get row)
  (List.range (span k)).map fun d => ⟨221,dartNumber B o row d,dartNumber B o row (step k d)⟩

def edgeEdits (B : Tile.Board G) (o : B.Ordering) (drop : J f → Nat) (row : Fin o.rings.length) :
    List Edit :=
  let j := o.rings.get row
  let k := B.kind j
  (List.range (added k)).flatMap fun i =>
    let a := B.edgeBase o row.val+i
    [⟨36,a,vertexNumber B o row (fromV k (extra k i false))⟩,
     ⟨37,a,vertexNumber B o row (fromV k (extra k i true))⟩,
     ⟨640,a,(decide (drop j = i+3)).toNat⟩]

def faceEdits (B : Tile.Board G) (o : B.Ordering) (drop : J f → Nat)
    (row : Fin o.rings.length) : List Edit := stepEdits B o row ++ edgeEdits B o drop row

section Read
variable {row : Fin o.rings.length} (h : FaceRead s o drop row)
  (width : WordFit w n e o.rings.length)

include h width in
private theorem rim_eval {d : Nat} (inside : d < rim (B.kind (o.rings.get row))) :
    (rimWord d).eval w s = some (idx ((B.poly (o.rings.get row)).dart d)) := by
  have fit : 2*e < 2^w := by unfold WordFit at width; omega
  induction d with
  | zero => exact record_eval width h.atRow (by decide) ((Physical.Add.bound _).trans fit) (h.rows.first row)
  | succ d ih =>
    have on : d < rim (B.kind (o.rings.get row)) := by omega
    have step := h.packed.steps ((B.poly (o.rings.get row)).dart d)
    rw [(B.poly _).next _ on,successor,Nat.mod_eq_of_lt inside] at step
    exact eval_read (ih on) step ((Physical.Add.bound _).trans fit)

theorem good_edge {a : Nat} (inside : a < added (B.kind (o.rings.get row))) :
    B.edgeBase o row.val+a < edgeCapacity e o.rings.length := by
  have next := B.edgeBase_succ row
  have cap := B.edge_size (o:=o) (row.val+1)
  have := row.isLt
  unfold edgeCapacity
  omega

include h width in
private theorem extra_eval {a : Nat} (inside : a < added (B.kind (o.rings.get row))) :
    (extraEdge a).eval w s = some (B.edgeBase o row.val+a) := by
  have eBound := good_edge (o:=o) inside
  unfold WordFit at width
  unfold edgeCapacity at eBound
  have base : (Expr.reg 701).eval w s = some (B.edgeBase o row.val) := by
    simp [h.edgeBase,show B.edgeBase o row.val < 2^w by omega]
  exact (eval_op base (eval_const (show a < 2^w by omega))).trans (binop_add (by omega))

private theorem add_slot {d : Nat} (inside : d < span (B.kind (o.rings.get row)))
    (extraSlot : ¬d < rim (B.kind (o.rings.get row))) :
    number (B.kind (o.rings.get row)) d < added (B.kind (o.rings.get row)) := by
  unfold number span at *
  omega

theorem dart_number_small {d : Nat} (inside : d < span (B.kind (o.rings.get row))) :
    dartNumber B o row d < 2*edgeCapacity e o.rings.length := by
  unfold dartNumber
  dsimp only
  split
  · have := Physical.Add.bound ((B.poly (o.rings.get row)).dart d)
    unfold edgeCapacity
    omega
  · rename_i extraSlot
    have := good_edge (o:=o) (add_slot inside extraSlot)
    have := Bool.toNat_le (back (B.kind (o.rings.get row)) d)
    omega

include h width in
private theorem dart_eval {d : Nat} (inside : d < span (B.kind (o.rings.get row))) :
    (dartWord (B.kind (o.rings.get row)) d).eval w s = some (dartNumber B o row d) := by
  unfold dartWord dartNumber
  dsimp only
  split
  · rename_i on
    exact rim_eval h width on
  · rename_i off
    have base := extra_eval h width (add_slot inside off)
    have bound := dart_number_small inside
    have half := Bool.toNat_le (back (B.kind (o.rings.get row)) d)
    unfold dartNumber at bound
    simp only [ite_eq_right off] at bound
    unfold edgeCapacity at bound
    unfold WordFit at width
    have left := (eval_op (eval_const (s:=s) (show 2 < 2^w by omega)) base).trans
      (binop_mul (show 2*(B.edgeBase o row.val+number (B.kind (o.rings.get row)) d) < 2^w by omega))
    exact (eval_op left (eval_const (show _ < 2^w by omega))).trans (binop_add (by omega))

include h width in
private theorem vertex_eval {v : Nat} (inside :
    v < rim (B.kind (o.rings.get row)) ∨ v = 5 ∧ hub (B.kind (o.rings.get row)) = true) :
    (vertexWord v).eval w s = some (vertexNumber B o row v) := by
  have vx := B.vertex_size (o:=o) row.val
  have bnd := row.isLt
  have maxRim := (counts (B.kind (o.rings.get row))).2.1
  unfold WordFit at width
  unfold vertexWord vertexNumber
  split
  · rename_i yes
    simp [h.vertexBase,show B.vertexBase o row.val < 2^w by omega]
  · rename_i no
    have rim : v < rim (B.kind (o.rings.get row)) := inside.resolve_right (fun p => no p.1)
    let a := (B.poly (o.rings.get row)).dart v
    have readD := rim_eval h width rim
    have x : (G.tail (a.1,false)).val < 2^w := by have := (G.tail (a.1,false)).isLt; omega
    have y : (G.tail (a.1,true)).val < 2^w := by have := (G.tail (a.1,true)).isLt; omega
    have two := eval_const (s:=s) (show 2 < 2^w by omega)
    have one := eval_const (s:=s) (show 1 < 2^w by omega)
    have idxHalf := Physical.Add.half a
    have idxBit := Physical.Add.tailBit a
    have atEdge := (eval_op readD two).trans (show BinOp.eval w .div (idx a) 2 = some a.1.val by
      simp [BinOp.eval,BinOp.raw,idxHalf,show a.1.val < 2^w by have := a.1.isLt; omega])
    have atBit := (eval_op readD two).trans (show BinOp.eval w .mod (idx a) 2 = some a.2.toNat by
      simp [BinOp.eval,BinOp.raw,idxBit,(Bool.toNat_le _).trans_lt (show 1 < 2^w by omega)])
    have atFalse := eval_read atEdge (h.packed.ends (a.1,false)) x
    have atTrue := eval_read atEdge (h.packed.ends (a.1,true)) y
    have off := (eval_op one atBit).trans (show BinOp.eval w .sub 1 a.2.toNat = some (1-a.2.toNat) by
      cases a.2 <;> simp [BinOp.eval,BinOp.raw,show 1 < 2^w by omega,show 0 < 2^w by omega])
    have l := (eval_op off atFalse).trans (binop_mul (show (1-a.2.toNat)*(G.tail (a.1,false)).val < 2^w by
      cases a.2 <;> simp_all))
    have r := (eval_op atBit atTrue).trans (binop_mul (show a.2.toNat*(G.tail (a.1,true)).val < 2^w by
      cases a.2 <;> simp_all))
    have finish : (1-a.2.toNat)*(G.tail (a.1,false)).val + a.2.toNat*(G.tail (a.1,true)).val =
        (G.tail a).val := by
      rcases a with ⟨_,_|_⟩ <;> simp
    have out := (eval_op l r).trans (binop_add (show _ < 2^w by rw [finish]; have := (G.tail a).isLt; omega))
    unfold tailWord
    exact out.trans (congrArg some finish)

include h width in
private theorem kill_eval {a : Nat} (inside : a < added (B.kind (o.rings.get row))) :
    (killWord a).eval w s = some ((decide (drop (o.rings.get row) = a+3)).toNat) := by
  have max := (counts (B.kind (o.rings.get row))).2.1
  have great : a+3 < 2^w := by
    unfold added at inside
    unfold WordFit at width
    split at inside <;> omega
  have bound : drop (o.rings.get row) < 2^w := by
    unfold WordFit at width
    rcases h.rows.dropValid (o.rings.get row) with zero|⟨_,_,sm⟩ <;> omega
  have r := record_eval width h.atRow (offset:=2) (by decide) bound (h.rows.dropAt row)
  unfold killWord
  rw [eval_op r (eval_const great),binop_eq (w:=w) (by unfold WordFit at width; omega)]
  split <;> rename_i equal
  · rw [decide_eq_true equal]
    rfl
  · rw [decide_eq_false equal]
    rfl

include h in
theorem FaceRead.transport {t : State} (regs : t.regs = s.regs)
    (inputs : ∀ a, stable a → t.arrs a = s.arrs a) :
    FaceRead t o drop row := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,h.rows.dropValid⟩,?_,?_,?_⟩
  · rw [regs]; exact h.packed.order
  · rw [regs]; exact h.packed.edges
  · intro d
    rw [inputs _ (by cases d.2 <;> simp [stable])]
    exact h.packed.ends d
  · intro d
    rw [inputs _ (by simp [stable] : stable 639)]
    exact h.packed.steps d
  · rw [regs]; exact h.rows.count
  · intro i
    rw [inputs _ (by simp [stable] : stable 700)]
    exact h.rows.kind i
  · intro i
    rw [inputs _ (by simp [stable] : stable 700)]
    exact h.rows.first i
  · intro i
    rw [inputs _ (by simp [stable] : stable 700)]
    exact h.rows.dropAt i
  · rw [regs]; exact h.atRow
  · rw [regs]; exact h.edgeBase
  · rw [regs]; exact h.vertexBase

end Read

private theorem map_related {α β γ : Type} {R : β → γ → Prop}
    {l : List α} {f : α → β} {g : α → γ} (ok : ∀ a ∈ l, R (f a) (g a)) :
    List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (ok a List.mem_cons_self) (ih fun b hb => ok b (.tail _ hb))

private theorem append_related {α β : Type} {R : α → β → Prop}
    {xs xz : List α} {ys yz : List β} (first : List.Forall₂ R xs ys)
    (second : List.Forall₂ R xz yz) : List.Forall₂ R (xs++xz) (ys++yz) := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h ih

private theorem flat_related {α β γ : Type} {R : β → γ → Prop}
    {l : List α} {f : α → List β} {g : α → List γ}
    (ok : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact append_related (ok a List.mem_cons_self) (ih fun b hb => ok b (.tail _ hb))

theorem face_scatter (row : Fin o.rings.length) (h : AtFace s o drop row)
    (width : WordFit w n e o.rings.length) :
    Exec w (scatter (faceWrites (B.kind (o.rings.get row)))) s
      (applyEdits s (faceEdits B o drop row)) (scatterCost (faceWrites (B.kind (o.rings.get row)))) := by
  apply scatter_exec stable
  let j := o.rings.get row
  let k := B.kind j
  let R (p : Write) (x : Edit) :=
    p.array = x.array ∧ ¬stable x.array ∧ x.index < (s.arrs x.array).length ∧
    ∀ t : State, t.regs = s.regs → (∀ a, stable a → t.arrs a = s.arrs a) →
      p.index.eval w t = some x.index ∧ p.value.eval w t = some x.value
  have transport (t : State) (regs : t.regs = s.regs) (arr : ∀ a, stable a → t.arrs a = s.arrs a) :
      FaceRead t o drop row := h.toFaceRead.transport regs arr
  have stepData : List.Forall₂ R (stepWrites k) (stepEdits B o row) := by
    apply map_related
    intro d member
    have inside : d < span k := List.mem_range.mp member
    have nxt := (Tile.edge k d inside).1
    refine ⟨rfl,by simp [stable],by rw [h.dartRoom]; exact dart_number_small inside,?_⟩
    intro t regs arr
    exact ⟨dart_eval (transport t regs arr) width inside,
      dart_eval (transport t regs arr) width nxt⟩
  have edgeData : List.Forall₂ R (edgeWrites k) (edgeEdits B o drop row) := by
    apply flat_related
    intro a member
    have good : a < added k := List.mem_range.mp member
    have fit : B.edgeBase o row.val+a < edgeCapacity e o.rings.length := good_edge good
    have off (d : Bool) := ((extra_ok k a d).2.1).mpr good
    have tailAt (d : Bool) := (Tile.edge k _ (off d)).2.2.2.2.2.1
    refine .cons ⟨rfl,by simp [stable],by rw [h.room _ (.inl rfl)]; exact fit,?_⟩
      (.cons ⟨rfl,by simp [stable],by rw [h.room _ (.inr (.inl rfl))]; exact fit,?_⟩
        (.cons ⟨rfl,by simp [stable],by rw [h.room _ (.inr (.inr rfl))]; exact fit,?_⟩ .nil))
    · intro t regs arr
      exact ⟨extra_eval (transport t regs arr) width good,vertex_eval (transport t regs arr) width (tailAt false)⟩
    · intro t regs arr
      exact ⟨extra_eval (transport t regs arr) width good,vertex_eval (transport t regs arr) width (tailAt true)⟩
    · intro t regs arr
      exact ⟨extra_eval (transport t regs arr) width good,kill_eval (transport t regs arr) width good⟩
  exact append_related stepData edgeData

end DFlat.Ram.Board
