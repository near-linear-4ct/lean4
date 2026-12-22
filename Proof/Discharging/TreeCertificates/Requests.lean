import ChargeColumns
namespace DFlat.Cartwheel.Tree.Packet
open Minor

/-- Request zero denotes a charge leaf. Other request indices identify
catalogue clauses or residual boxes according to the certificate family. -/
inductive RequestTree where
  | leaf (request : Nat)
  | fork (split : Nat) (l r : RequestTree)

def RequestTree.shape : RequestTree → Shape
  | .leaf _ => .charge
  | .fork id l r => .fork id l.shape r.shape

def RequestTree.requestAt (lane : Nat) : RequestTree → Nat
  | .leaf q => q
  | .fork _ l r =>
    if lane < l.shape.count then l.requestAt lane else r.requestAt (lane-l.shape.count)

def RequestTree.emitRequests (start : Nat) (requests : Columns) : RequestTree → Nat × Columns
  | .leaf q => (start+1, addColumn requests q (1 <<< start))
  | .fork _ l r =>
    let (middle,ls) := l.emitRequests start requests
    r.emitRequests middle ls

theorem RequestTree.emitRequests_count (tree : RequestTree) (start : Nat) (requests : Columns) :
    (tree.emitRequests start requests).1 = start + tree.shape.count := by
  induction tree generalizing start requests with
  | leaf => rfl
  | fork id l r il ir =>
    simp only [RequestTree.emitRequests,RequestTree.shape,Shape.count]
    rw [ir,il,Nat.add_assoc]

theorem RequestTree.emitRequests_bit (tree : RequestTree) (start : Nat) (requests : Columns)
    (idx lane : Nat) :
    (column (tree.emitRequests start requests).2 idx).testBit lane =
      ((column requests idx).testBit lane ||
        if start ≤ lane ∧ lane < start + tree.shape.count then
          decide (tree.requestAt (lane-start) = idx) else false) := by
  induction tree generalizing start requests with
  | leaf q =>
    simp only [RequestTree.emitRequests,RequestTree.shape,Shape.count,RequestTree.requestAt,addColumn_eq,
      Nat.testBit_or]
    by_cases e : q=idx
    · subst idx
      have h : (start ≤ lane ∧ lane < start + 1) ↔ start = lane := by omega
      simp [h,Nat.one_shiftLeft, Nat.testBit_two_pow]
    · simp [e]
  | fork id l r il ir =>
    simp only [RequestTree.emitRequests,RequestTree.shape,Shape.count,RequestTree.requestAt]
    rw [ir,il,l.emitRequests_count]
    by_cases h0 : start ≤ lane
    · by_cases h1 : lane < start+l.shape.count
      · have hl : lane - start < l.shape.count := by omega
        have h2 : lane < start + (l.shape.count+r.shape.count) := by omega
        have e : ¬ start + l.shape.count ≤ lane := by omega
        simp [h0,h1,hl,h2,e]
      · have e : start + l.shape.count ≤ lane := by omega
        have el : ¬ lane - start < l.shape.count := by omega
        have sub : lane - start - l.shape.count = lane - (start + l.shape.count) := by omega
        by_cases h2 : lane < start + (l.shape.count+r.shape.count)
        · simp [h0,h1,h2,e,el,Nat.add_assoc,sub]
        · have h3 : ¬ lane < start+l.shape.count+r.shape.count := by omega
          simp [h0,h1,h2,h3,e]
    · have h1 : ¬ start + l.shape.count ≤ lane := by omega
      simp [h0,h1]

def RequestTree.selected (tree : RequestTree) (q : Nat) := column (tree.emitRequests 0 .nil).2 q

theorem RequestTree.selected_bit (tree : RequestTree) (q lane : Nat) (hl : lane < tree.shape.count) :
    (tree.selected q).testBit lane = decide (tree.requestAt lane = q) := by
  rw [RequestTree.selected,tree.emitRequests_bit]
  simp [column,Index.get,hl]

/-- The requested lanes are a subset of the lanes where the condition holds. -/
def includes (valid requests : Nat) : Bool := valid &&& requests == requests

theorem includes_lane {valid requests lane : Nat}
    (h : includes valid requests = true) (hr : requests.testBit lane = true) :
    valid.testBit lane = true := by
  have e := congrArg (fun n : Nat => n.testBit lane) (beq_iff_eq.mp h)
  simpa [includes,Nat.testBit_and,hr] using e

def degreeMask (width : Nat) (cols : Nat → Nat) (q : Nat) :=
  let k := q%10
  let i := q/10
  let lo := if k == 5 then width else if 5<k then cols (20*i+2*(k-1)+1) else 0
  let hi := if k == 9 then width else cols (20*i+2*k)
  lo &&& hi

theorem degreeMask_lane (width lane s : Nat) (cols : Nat → Nat) (q : Nat)
    (w : width.testBit lane = true) (h : ∀ p, (cols p).testBit lane = s.testBit p) :
    (degreeMask width cols q).testBit lane = has s q := by
  unfold degreeMask has
  dsimp only
  by_cases h5 : q%10 == 5 <;> by_cases h9 : q%10 == 9 <;> by_cases hgt : 5<q%10 <;>
    simp [h5,h9,hgt,Nat.testBit_and,w,h]

def clauseMask (width : Nat) (cols : Nat → Nat) (cs : List Nat) : Nat :=
  cs.foldr (fun q acc => degreeMask width cols q &&& acc) width

theorem clauseMask_lane (width lane s : Nat) (cols : Nat → Nat) (cs : List Nat)
    (w : width.testBit lane = true) (h : ∀ p, (cols p).testBit lane = s.testBit p) :
    (clauseMask width cols cs).testBit lane = cs.all (has s) := by
  induction cs with
  | nil => simp [clauseMask,w]
  | cons p cs ih =>
    change (degreeMask width cols p &&& clauseMask width cols cs).testBit lane = _
    rw [Nat.testBit_and, degreeMask_lane _ _ _ _ _ w h, ih]
    rfl

def checkSelectors {α : Type} (allowed : α → Nat) (req : Nat → Nat) : Nat → List α → Bool
  | _, [] => true
  | q, c::cs =>
    let ask := req q
    (ask == 0 || includes (allowed c) ask) &&
      checkSelectors allowed req (q+1) cs

theorem checkSelectors_at {α : Type} {allowed : α → Nat} {req : Nat → Nat} {q i : Nat}
    {cs : List α} {c : α} (mem : cs[i]? = some c)
    (ok : checkSelectors allowed req q cs = true) :
    includes (allowed c) (req (q+i)) = true := by
  induction cs generalizing q i with
  | nil => contradiction
  | cons x cs ih =>
    simp only [checkSelectors,Bool.and_eq_true] at ok
    cases i with
    | zero =>
      cases mem
      rcases Bool.or_eq_true_iff.mp ok.1 with e|h
      · simp [includes,beq_iff_eq.mp e]
      · exact h
    | succ i =>
      have e := ih mem ok.2
      rw [show q+1+i=q+(i+1) by omega] at e
      exact e

abbrev checkClauses (width : Nat) (cols : Nat → Nat) :=
  checkSelectors (clauseMask width cols)

theorem checkClauses_at {width : Nat} {cols req : Nat → Nat} {q i : Nat}
    {cs : Clauses} {c : List Nat} (mem : cs[i]? = some c)
    (ok : checkClauses width cols req q cs = true) :
    includes (clauseMask width cols c) (req (q+i)) = true := checkSelectors_at mem ok

end DFlat.Cartwheel.Tree.Packet
