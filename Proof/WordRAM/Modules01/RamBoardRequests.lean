import RamIncidentRows
import DFlat.Plane.CellReply

/-! The request bank stores one request per completed child ring.
The current cell receives a cap on its incoming ring. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Plane.Rotation
  Plane.Rotation.Laminar Plane.Rotation.Laminar.CellModes Plane.Tile Physical

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s u : State} {o : Ordered G ds s}

def capKind (len : ℕ) : Kind := if len = 3 then 0 else if len = 4 then 3 else 4

def requestDrop (x : Option (Fin (n+1))) : ℕ := x.elim 0 (fun y => y.val+1)

def initialRingRequest (p : PieceLookup o w) (i : Fin ds.length) : RingRequest (Fin (n+1)) :=
  ⟨capKind (ds.get i).length,G.tail (TreeEdges.firstDart ds (TreeEdges.firstPositive p.obstructing) i),none⟩

theorem cap_valid (p : PieceLookup o w) (i : Fin ds.length) :
    (initialRingRequest p i).Valid G (ds.get i) := by
  have obs := p.obstructing _ (ds.get_mem i)
  have low : 3 ≤ (ds.get i).length := obs.1.length
  have high := obs.2.1
  have cases : (ds.get i).length = 3 ∨ (ds.get i).length = 4 ∨ (ds.get i).length = 5 := by omega
  refine ⟨?_,List.mem_map_of_mem (List.get_mem _ _),by simp [initialRingRequest]⟩
  change rim (capKind (ds.get i).length) = (ds.get i).length
  rcases cases with a|a|a <;> rw [a] <;> decide

private theorem cap_hub {len : ℕ} (lower : 4 ≤ len) (upper : len ≤ 5) : hub (capKind len) = true := by
  have cases : len = 4 ∨ len = 5 := by omega
  rcases cases with rfl|rfl <;> decide

def RequestAt (plans : Plans n ds) (s : State) (i : Fin ds.length) : Prop :=
  let q := plans (ringAt ds i)
  (s.arrs 685)[i.val]? = some q.kind.val ∧
  (s.arrs 686)[i.val]? = some q.start.val ∧
  (s.arrs 687)[i.val]? = some (requestDrop q.drop)

private theorem ring_index (i : Label ds) : ∃ j : Fin ds.length, ringAt ds j = i := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp i.property
  exact ⟨⟨j,hj⟩,Subtype.ext eq⟩

theorem cell_install (p : PieceLookup o w) (plans : Plans n ds)
    (unique : Function.Injective (ringAt ds))
    (valid : ∀ i ∈ p.cell.kids, (plans i).Valid G i.val)
    (childHub : ∀ i ∈ p.cell.kids, hub (plans i).kind = true → i.val.length = 5) :
    ∃ place : Placement G p.cell, ∃ requests : Requests place,
      (∀ i ∈ p.cell.kids, ofRequests requests i = plans i) ∧
      (∀ i : Fin ds.length, p.cell.key = some (ringAt ds i) →
        ofRequests requests (ringAt ds i) = initialRingRequest p i) ∧
      (∀ i, p.cell.key = some i → requests.drop i = none ∧ (4 ≤ i.val.length → hub (place.kind i) = true)) ∧
      (∀ i ∈ p.cell.kids, hub (place.kind i) = true → i.val.length = 5) := by
  classical
  let fallback (i : Label ds) := initialRingRequest p (ring_index i).choose
  have good (i : Label ds) : (fallback i).Valid G i.val := by
    have hit := congrArg Subtype.val (ring_index i).choose_spec
    exact hit ▸ cap_valid p (ring_index i).choose
  let chosen (i : Label ds) := if i ∈ p.cell.kids then plans i else fallback i
  have chosenValid (i : Label ds) : (chosen i).Valid G i.val := by
    by_cases kid : i ∈ p.cell.kids
    · simpa [chosen,kid] using valid i kid
    · simpa [chosen,kid] using good i
  let place : Placement G p.cell := ⟨fun i => (chosen i).kind,fun i => (chosen i).start,
    fun i _ => (chosenValid i).size,fun i _ => (chosenValid i).start_on⟩
  let requests : Requests place := ⟨fun i => (chosen i).drop,by
    intro i y eq
    have kid : i ∈ p.cell.kids := by
      by_contra h
      simp [chosen,h,fallback,initialRingRequest] at eq
    exact ⟨.inr kid,(chosenValid i).drop_ok y eq⟩⟩
  have notKid (i : Label ds) (h : p.cell.key = some i) : i ∉ p.cell.kids := by
    intro kid
    have below := ((o.decomposition.direct p.cell p.cellMem).1 i).mp kid |>.1
    rw [h] at below
    exact o.domains.irrefl _ below
  refine ⟨place,requests,?_,?_,?_,?_⟩
  · intro i kid
    change chosen i = plans i
    simp [chosen,kid]
  · intro i parent
    change chosen (ringAt ds i) = initialRingRequest p i
    have eq := unique (ring_index (ringAt ds i)).choose_spec
    simp [chosen,notKid _ parent,fallback,eq]
  · intro i parent
    have fit := (p.obstructing _ i.property).2.1
    have eq : ((ringAt ds (ring_index i).choose).val).length = i.val.length :=
      congrArg (fun i : Label ds => i.val.length) (ring_index i).choose_spec
    refine ⟨by simp [requests,chosen,notKid _ parent,fallback,initialRingRequest],?_⟩
    intro lo
    have len : (ds.get (ring_index i).choose).length = i.val.length := eq
    change hub (chosen i).kind = true
    rw [show chosen i = fallback i from ite_eq_right (notKid _ parent)]
    change hub (capKind (ds.get (ring_index i).choose).length) = true
    rw [len]
    exact cap_hub lo fit
  · intro i kid star
    exact childHub i kid (by simpa [place,chosen,kid] using star)

private def capShape : Cmd :=
  .ite (.op .eq (.reg 668) (.const 3)) (.assign 667 (.const 0))
    (.ite (.op .eq (.reg 668) (.const 4)) (.assign 667 (.const 3)) (.assign 667 (.const 4)))

private def readCap : Cmd :=
  .seq (.assign 668 (.read 600 (.reg 663)))
    (.seq capShape
      (.seq (.assign 662 (.read 601 (.op .mul (.const 5) (.reg 663))))
        (.seq (readTailAt 36 37 662 665) (.assign 666 (.const 0)))))

private def readChild : Cmd :=
  .seq (.assign 667 (.read 685 (.reg 663)))
    (.seq (.assign 665 (.read 686 (.reg 663))) (.assign 666 (.read 687 (.reg 663))))

def readBoardRequest : Cmd := .ite (.op .lt (.reg 673) (.reg 676)) readCap readChild

private theorem ram_cap_shape {len : ℕ} (fit : len+10 < 2^w) (atR : u.regs 668 = len) :
    ∃ time ≤ 8, Exec w capShape u (u.setReg 667 (capKind len).val) time := by
  have reg := LookupEval.reg (w:=w) atR (by omega)
  have eq (x : ℕ) (xFit : x < 2^w) :=
    (eval_op (bop:=.eq) reg (eval_const xFit)).trans (binop_eq (show 1 < 2^w by omega))
  have three := eq 3 (by omega)
  have four := eq 4 (by omega)
  by_cases h : len = 3
  · rw [ite_eq_left h] at three
    have act : Exec w (.assign 667 (.const 0)) u (u.setReg 667 (capKind len).val) 2 := by
      simpa [capKind,h] using exec_setc (s:=u) (dst:=667) (show 0 < 2^w by omega)
    exact ⟨5,by decide,.ite_true three (by decide) act⟩
  · rw [ite_eq_right h] at three
    by_cases h' : len = 4
    · rw [ite_eq_left h'] at four
      have act : Exec w (.assign 667 (.const 3)) u (u.setReg 667 (capKind len).val) 2 := by
        simpa [capKind,h,h'] using exec_setc (s:=u) (dst:=667) (show 3 < 2^w by omega)
      exact ⟨8,by decide,.ite_false three (.ite_true four (by decide) act)⟩
    · rw [ite_eq_right h'] at four
      have act : Exec w (.assign 667 (.const 4)) u (u.setReg 667 (capKind len).val) 2 := by
        simpa [capKind,h,h'] using exec_setc (s:=u) (dst:=667) (show 4 < 2^w by omega)
      exact ⟨8,by decide,.ite_false three (.ite_false four act)⟩

theorem ram_read_board_request (p : PieceLookup o w) (plans : Plans n ds) (i : Fin ds.length)
    {j : ℕ} (parent : PieceParentFrame s u) (cursor : u.regs 663 = i.val)
    (parentCount : u.regs 676 = p.incomingRing.toList.length) (atRow : u.regs 673 = j)
    (jFit : j < ds.length) (child : ¬ j < p.incomingRing.toList.length → RequestAt plans u i) :
    let req := if j < p.incomingRing.toList.length then initialRingRequest p i else plans (ringAt ds i)
    ∃ t time, Exec w readBoardRequest u t time ∧ time ≤ 35 ∧ t.regs 667 = req.kind.val ∧
      t.regs 665 = req.start.val ∧ t.regs 666 = requestDrop req.drop ∧ t.arrs = u.arrs ∧
      ∀ k : ℕ, k ≠ 662 → k ≠ 665 → k ≠ 666 → k ≠ 667 → k ≠ 668 → t.regs k = u.regs k := by
  dsimp only
  have fit := p.fit
  have preSmall : p.incomingRing.toList.length ≤ 1 := by cases p.incomingRing <;> simp
  have test := (eval_op (bop:=.lt) (LookupEval.reg (w:=w) atRow (by omega))
    (LookupEval.reg parentCount (by omega))).trans (binop_lt (show 1 < 2^w by omega))
  have iFit : i.val < 2^w := i.isLt.trans (by omega)
  by_cases early : j < p.incomingRing.toList.length
  · rw [ite_eq_left early] at test ⊢
    let len := (ds.get i).length
    let a := u.setReg 668 len
    let b := a.setReg 667 (capKind len).val
    let d := TreeEdges.firstDart ds (TreeEdges.firstPositive p.obstructing) i
    let c := b.setReg 662 (idx d)
    let t := (c.setReg 665 (G.tail d).val).setReg 666 0
    have small : len ≤ 5 := (p.obstructing _ (ds.get_mem i)).2.1
    have length : (u.arrs 600)[i.val]? = some len := by rw [parent.1 600 (by decide)]; exact o.rings.lengths i
    have readL : Exec w (.assign 668 (.read 600 (.reg 663))) u a 3 :=
      .assign (eval_read (LookupEval.reg cursor iFit) length (by omega))
    obtain ⟨time,tm,shape⟩ := ram_cap_shape (u:=a) (by omega : len+10 < 2^w) (by simp [a])
    have word : (b.arrs 601)[5*i.val]? = some (idx d) := by
      rw [show b.arrs = u.arrs from rfl,parent.1 601 (by decide)]
      simpa only [Nat.add_zero,d,TreeEdges.firstDart] using
        o.rings.darts i ⟨0,TreeEdges.firstPositive p.obstructing i⟩
    have fetch : Exec w (.assign 662 (.read 601 (.op .mul (.const 5) (.reg 663)))) b c 5 :=
      .assign (eval_read (LookupEval.mul (eval_const (by omega)) (LookupEval.reg cursor iFit)
        (by have := i.isLt; omega)) word ((Add.bound d).trans (by omega)))
    have tail : (c.arrs (if d.2 then 37 else 36))[d.1.val]? = some (G.tail d).val := by
      rw [show c.arrs = u.arrs from rfl,parent.1 _ (by cases d.2 <;> decide)]
      exact p.endpoints.2 _
    have root := read_tail_at (w:=w) (src:=662) (dst:=665) (by omega) (show c.regs 662 = idx d by simp [c]) tail
    have stop : Exec w (.assign 666 (.const 0)) (c.setReg 665 (G.tail d).val) t 2 :=
      exec_setc (by omega)
    exact ⟨t,3+(3+(time+(5+(8+2)))),.ite_true test (by decide) (readL.seq (shape.seq (fetch.seq (root.seq stop)))),
      by omega,by simp [t,c,b,initialRingRequest,len],by simp [t,d,initialRingRequest],by simp [t,requestDrop,initialRingRequest],rfl,
      fun k n662 n665 n666 n667 n668 => by simp [t,c,b,a,n662,n665,n666,n667,n668]⟩
  · rw [ite_eq_right early] at test ⊢
    let q := plans (ringAt ds i)
    let a := u.setReg 667 q.kind.val
    let b := a.setReg 665 q.start.val
    let t := b.setReg 666 (requestDrop q.drop)
    have read := child early
    have kind : q.kind.val < 2^w := q.kind.isLt.trans (by omega)
    have start : q.start.val < 2^w := q.start.isLt.trans (by omega)
    have drop : requestDrop q.drop < 2^w := by
      cases h : q.drop with
      | none => simp [requestDrop]
      | some x => simp [requestDrop]; have := x.isLt; omega
    have loadKind : Exec w (.assign 667 (.read 685 (.reg 663))) u a 3 :=
      .assign (eval_read (LookupEval.reg cursor iFit) read.1 kind)
    have loadStart : Exec w (.assign 665 (.read 686 (.reg 663))) a b 3 :=
      .assign (eval_read (LookupEval.reg cursor iFit) read.2.1 start)
    have loadDrop : Exec w (.assign 666 (.read 687 (.reg 663))) b t 3 :=
      .assign (eval_read (LookupEval.reg cursor iFit) read.2.2 drop)
    exact ⟨t,12,.ite_false test (loadKind.seq (loadStart.seq loadDrop)),by decide,by simp [t,b,a,q],
      by simp [t,b,q],by simp [t,q],rfl,fun k _ n665 n666 n667 _ => by simp [t,b,a,n665,n666,n667]⟩

end DFlat.Ram.Peel
