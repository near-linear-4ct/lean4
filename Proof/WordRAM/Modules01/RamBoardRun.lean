import RamBoardRecord

/-! Run bounded patches in incident-face order, keeping the next
available edge and vertex label in registers. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f w : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} {s : State}

def faceBody (k : Kind) : Cmd :=
  .seq (scatter (faceWrites k))
    (.seq (.assign 701 (extraEdge (added k)))
      (.assign 702 (.op .add (.reg 702) (.const (hub k).toNat))))

def outFace (s : State) (B : Tile.Board G) (o : B.Ordering) (drop : J f → Nat)
    (i : Fin o.rings.length) : State :=
  ((applyEdits s (faceEdits B o drop i)).setReg 701 (B.edgeBase o (i.val+1))).setReg
    702 (B.vertexBase o (i.val+1))

theorem faceBody_exec (i : Fin o.rings.length) (h : AtFace s o drop i)
    (width : WordFit w n e o.rings.length) :
    Exec w (faceBody (B.kind (o.rings.get i))) s (outFace s B o drop i)
      (scatterCost (faceWrites (B.kind (o.rings.get i)))+8) := by
  let k := B.kind (o.rings.get i)
  let a := applyEdits s (faceEdits B o drop i)
  let b := a.setReg 701 (B.edgeBase o (i.val+1))
  have len := i.isLt
  have ecap := B.edge_size (o:=o) (i.val+1)
  have vcap := B.vertex_size (o:=o) (i.val+1)
  have ecur := B.edge_size (o:=o) i.val
  have vcur := B.vertex_size (o:=o) i.val
  have es := B.edgeBase_succ i
  have vs := B.vertexBase_succ i
  have fitE : B.edgeBase o (i.val+1) < 2^w := by unfold WordFit at width; omega
  have fitV : B.vertexBase o (i.val+1) < 2^w := by unfold WordFit at width; omega
  have wide : 1 < 2^w := by unfold WordFit at width; omega
  have oldE : (Expr.reg 701).eval w a = some (B.edgeBase o i.val) := by
    simp [a,edits_regs,h.edgeBase,show B.edgeBase o i.val < 2^w by omega]
  have oldV : (Expr.reg 702).eval w b = some (B.vertexBase o i.val) := by
    simp [b,a,edits_regs,h.vertexBase,show B.vertexBase o i.val < 2^w by omega]
  have stepE : Exec w (.assign 701 (extraEdge (added k))) a b 4 := by
    refine .assign ?_
    unfold extraEdge
    have good : added k < 2^w := Nat.lt_of_le_of_lt
      (show added (B.kind (o.rings.get i)) ≤ B.edgeBase o (i.val+1) by rw [es]; omega) fitE
    rw [es]
    exact (eval_op oldE (eval_const good)).trans (binop_add (es ▸ fitE))
  have stepV : Exec w (.assign 702 (.op .add (.reg 702) (.const (hub k).toNat))) b
      (outFace s B o drop i) 4 := by
    unfold outFace
    refine .assign ?_
    rw [vs]
    exact (eval_op oldV (eval_const ((Bool.toNat_le _).trans_lt wide))).trans
      (binop_add (vs ▸ fitV))
  exact (face_scatter i h width).seq (stepE.seq stepV)

def dispatch : List Kind → Cmd
  | [] => .skip
  | k::ks => .ite (.op .eq (recordWord 0) (.const k.val)) (faceBody k) (dispatch ks)

def fee : List Kind → Nat
  | [] => 1
  | k::ks => (Expr.op .eq (recordWord 0) (.const k.val)).cost +
    max (scatterCost (faceWrites k)+8) (fee ks)

theorem dispatch_exec (ks : List Kind) (i : Fin o.rings.length)
    (member : B.kind (o.rings.get i) ∈ ks) (h : AtFace s o drop i)
    (width : WordFit w n e o.rings.length) :
    ∃ time, Exec w (dispatch ks) s (outFace s B o drop i) time ∧ time ≤ fee ks := by
  have wide : 5 < 2^w := by unfold WordFit at width; omega
  let k := B.kind (o.rings.get i)
  have kindRead := record_eval width h.atRow (offset:=0) (by decide) (k.isLt.trans wide) (h.rows.kind i)
  induction ks with
  | nil => cases member
  | cons a as ih =>
    have expr := (eval_op kindRead (eval_const (a.isLt.trans wide))).trans
      (binop_eq (show 1 < 2^w by omega))
    by_cases which : k = a
    · have q : (Expr.op .eq (recordWord 0) (.const a.val)).eval w s = some 1 := by
        rw [which] at expr
        exact expr.trans (congrArg some (ite_eq_left (show a.val = a.val from rfl)))
      have run := faceBody_exec i h width
      change Exec w (faceBody k) s (outFace s B o drop i) (scatterCost (faceWrites k)+8) at run
      rw [which] at run
      exact ⟨_,.ite_true q (by decide) run,by simp [fee]⟩
    · have ne : k.val ≠ a.val := fun same => which (Fin.ext same)
      have q : (Expr.op .eq (recordWord 0) (.const a.val)).eval w s = some 0 := by
        simpa only [ite_eq_right ne] using expr
      obtain ⟨time,run,le⟩ := ih ((List.mem_cons.mp member).resolve_left which)
      refine ⟨_,.ite_false q run,?_⟩
      simp only [fee]
      exact Nat.add_le_add_left (le.trans (Nat.le_max_right _ _)) _

def runFaces : Cmd := forUp 705 (.reg 700) (dispatch (List.finRange 5))

def entered (B : Tile.Board G) (o : B.Ordering) (drop : J f → Nat) (k : Nat) : List Edit :=
  ((List.finRange o.rings.length).take k).flatMap (faceEdits B o drop)

theorem entered_succ (i : Fin o.rings.length) :
    entered B o drop (i.val+1) = entered B o drop i.val ++ faceEdits B o drop i := by
  have lt : i.val < (List.finRange o.rings.length).length := by simp
  rw [entered,List.take_succ_eq_append_getElem lt,List.getElem_finRange,List.flatMap_append]
  have eq : Fin.cast List.length_finRange ⟨i.val,lt⟩ = i := Fin.ext rfl
  rw [eq]
  simp [entered]

theorem faceEdit_targets (i : Fin o.rings.length) (x : Edit)
    (hx : x ∈ faceEdits B o drop i) :
    x.array = 221 ∨ x.array = 36 ∨ x.array = 37 ∨ x.array = 640 := by
  rcases List.mem_append.mp hx with ha|ha
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact .inl rfl
  · obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

theorem entered_targets {k : Nat} (x : Edit) (hx : x ∈ entered B o drop k) :
    x.array = 221 ∨ x.array = 36 ∨ x.array = 37 ∨ x.array = 640 := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
  exact faceEdit_targets i x h

theorem faceEdit_frame (s : State) (i : Fin o.rings.length) {a : Arr}
    (other : a ≠ 221 ∧ a ≠ 36 ∧ a ≠ 37 ∧ a ≠ 640) :
    ((outFace s B o drop i).arrs a) = s.arrs a := by
  apply edits_frame
  intro x hx hi
  rcases faceEdit_targets i x hx with h|h|h|h
  · exact other.1 (hi.trans h)
  · exact other.2.1 (hi.trans h)
  · exact other.2.2.1 (hi.trans h)
  · exact other.2.2.2 (hi.trans h)

structure Initialized (s : State) (o : B.Ordering) (drop : J f → Nat) : Prop where
  packed : PiecePacked s G
  rows : FaceRows s o drop
  cursor : s.regs 705 = 0
  firstEdge : s.regs 701 = e
  firstVertex : s.regs 702 = n+1
  room : ∀ a, a = 36 ∨ a = 37 ∨ a = 640 → (s.arrs a).length = edgeCapacity e o.rings.length
  dartRoom : (s.arrs 221).length = 2*edgeCapacity e o.rings.length

private theorem edits_arr_eq {a b : State} (same : a.arrs = b.arrs) (xs : List Edit) :
    (applyEdits a xs).arrs = (applyEdits b xs).arrs := by
  induction xs generalizing a b with
  | nil => exact same
  | cons x xs ih =>
    apply ih
    funext i
    by_cases h : i = x.array <;> simp [h,same]

theorem runFaces_exec (init : Initialized s o drop) (width : WordFit w n e o.rings.length) :
    ∃ t time, Exec w runFaces s t time ∧
      time ≤ 3+(7+fee (List.finRange 5))*o.rings.length ∧
      t.arrs = (applyEdits s (entered B o drop o.rings.length)).arrs ∧
      t.regs 701 = B.edges.length ∧ t.regs 702 = B.vertices.length-1+1 ∧
      ∀ r, r ≠ 701 → r ≠ 702 → r ≠ 705 → t.regs r = s.regs r := by
  let I (k : Nat) (u : State) :=
    u.regs 705 = k ∧ u.arrs = (applyEdits s (entered B o drop k)).arrs ∧
      u.regs 701 = B.edgeBase o k ∧ u.regs 702 = B.vertexBase o k ∧
      ∀ r, r ≠ 701 → r ≠ 702 → r ≠ 705 → u.regs r = s.regs r
  have wide : 1 < 2^w := by unfold WordFit at width; omega
  have fit : o.rings.length < 2^w := by unfold WordFit at width; omega
  have test (x) (_ : x ≤ o.rings.length) (u : State) (h : I x u) :
      u.regs 705 = x ∧ (Expr.reg 700).eval w u = some o.rings.length := by
    refine ⟨h.1,?_⟩
    simp [h.2.2.2.2 700 (by decide) (by decide) (by decide),init.rows.count,fit]
  have body : ∀ x < o.rings.length, ⦃I x⦄[w] dispatch (List.finRange 5)
      ⦃fun u => I (x+1) (u.setReg 705 (x+1)) ∧ u.regs 705 = x⦄ ≤ fun _ => fee (List.finRange 5) := by
    rintro x hx u ⟨cur,arr,edge,vertex,regs⟩
    let i : Fin o.rings.length := ⟨x,hx⟩
    have keep (a : Arr) (ok : stable a) : u.arrs a = s.arrs a := by
      rw [arr]
      refine edits_frame _ _ _ fun y hy eq => ?_
      rcases entered_targets y hy with t|t|t|t <;> rw [eq,t] at ok <;> simp [stable] at ok
    have size (a : Arr) : (u.arrs a).length = (s.arrs a).length := by rw [arr,edits_length]
    have h : AtFace u o drop i := by
      refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,init.rows.dropValid⟩,cur,edge,vertex⟩,?_,?_⟩
      · rw [regs _ (by decide) (by decide) (by decide)]; exact init.packed.order
      · rw [regs _ (by decide) (by decide) (by decide)]; exact init.packed.edges
      · intro d
        rw [keep _ (by cases d.2 <;> simp [stable])]
        exact init.packed.ends d
      · intro d
        rw [keep _ (by simp [stable] : stable 639)]
        exact init.packed.steps d
      · rw [regs _ (by decide) (by decide) (by decide)]; exact init.rows.count
      · intro j
        rw [keep _ (by simp [stable] : stable 700)]
        exact init.rows.kind j
      · intro j
        rw [keep _ (by simp [stable] : stable 700)]
        exact init.rows.first j
      · intro j
        rw [keep _ (by simp [stable] : stable 700)]
        exact init.rows.dropAt j
      · intro a ha; rw [size]; exact init.room a ha
      · rw [size]; exact init.dartRoom
    obtain ⟨time,run,tm⟩ := dispatch_exec (List.finRange 5) i (List.mem_finRange _) h width
    refine ⟨_,time,run,tm,⟨rfl,?_,rfl,rfl,?_⟩,?_⟩
    · change (applyEdits u (faceEdits B o drop i)).arrs =
        (applyEdits s (entered B o drop (i.val+1))).arrs
      rw [entered_succ i]
      unfold applyEdits
      rw [List.foldl_append]
      exact edits_arr_eq arr _
    · intro r f g j
      simp [outFace,edits_regs,f,g,j,regs r f g j]
    · simp [outFace,edits_regs,cur]
  have start : I 0 s := ⟨init.cursor,rfl,by simpa [Tile.Board.edgeBase,Tile.Board.edgePrefix] using init.firstEdge,
    by simpa [Tile.Board.vertexBase,Tile.Board.vertexPrefix] using init.firstVertex,fun _ _ _ _ => rfl⟩
  obtain ⟨t,time,run,tm,_,arr,en,vs,r⟩ :=
    Triple.forUp_const I o.rings.length (fee (List.finRange 5)) wide fit test body s start
  exact ⟨t,time,run,by simpa [Nat.mul_comm] using tm,arr,en.trans B.edgeBase_end,
    vs.trans B.vertexBase_end,r⟩

end DFlat.Ram.Board
