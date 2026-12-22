import TenRequests
import DFlat.Flat.SingleSuite

namespace DFlat.Flat.Single
open Cartwheel Tree Tree.Packet
set_option maxRecDepth 20000

def constraintsMask (width : Nat) (cols : Nat → Nat) (i b : Nat) :=
  let lo := 5 + b%4
  let hi := 5 + (b >>> 2)%4
  (if lo == 5 then width else cols (20*i+2*(lo-1)+1)) &&&
  (if hi == 8 then width else cols (20*i+2*hi))

theorem constraintsMask_lane (width lane s : Nat) (cols : Nat → Nat) (i b : Nat)
    (w : width.testBit lane = true) (h : ∀ p, (cols p).testBit lane = s.testBit p) :
    (constraintsMask width cols i b).testBit lane = constraints s i b := by
  unfold constraintsMask constraints
  dsimp only
  by_cases hl : 5 + b%4 == 5 <;> by_cases hh : 5 + (b >>> 2)%4 == 8 <;>
    simp [hl,hh,Nat.testBit_and,w,h]

def boxMask (width : Nat) (cols : Nat → Nat) (d b : Nat) : Nat → Nat
  | 0 => width
  | j+1 => constraintsMask width cols (d+1+j) (b >>> (4*j)) &&& boxMask width cols d b j

theorem boxMask_lane (width lane s : Nat) (cols : Nat → Nat) (d b n : Nat)
    (w : width.testBit lane = true) (h : ∀ p, (cols p).testBit lane = s.testBit p) :
    (boxMask width cols d b n).testBit lane = covers s d b n := by
  induction n with
  | zero => exact w
  | succ n ih =>
    rw [boxMask,covers,Nat.testBit_and,constraintsMask_lane _ _ _ _ _ _ w h,ih]

def decodeSingle (clauses boxes : Nat) : Nat → Nat → Option (Nat × RequestTree)
  | 0, _ => none
  | fuel+1, code =>
    let tag := code%256
    let tail := code/256
    if tag = 0 then some (tail,.leaf 0)
    else if tag ≤ 164 then
      match decodeSingle clauses boxes fuel tail with
      | none => none
      | some (more,l) =>
        match decodeSingle clauses boxes fuel more with
        | none => none
        | some (stop,r) => some (stop,.fork (tag-1) l r)
    else if tag < 252 then
      let q := tag-165
      if q < clauses then some (tail,.leaf (q+1)) else none
    else if tag < 255 then
      let q := (tag-252)*256+tail%256
      if q < clauses then some (tail/256,.leaf (q+1)) else none
    else
      let q := tail%65536
      if q < boxes then some (tail/65536,.leaf (clauses+q+1)) else none

private theorem decodeSingle_range {clauses boxes fuel code stop : Nat} {tree : RequestTree}
    (h : decodeSingle clauses boxes fuel code = some (stop,tree)) :
    ∀ lane < tree.shape.count, tree.requestAt lane ≤ clauses+boxes := by
  induction fuel generalizing code stop tree with
  | zero => contradiction
  | succ fuel ih =>
    rw [decodeSingle] at h
    dsimp only at h
    split at h
    · cases h
      simp [RequestTree.requestAt]
    split at h
    · split at h
      · contradiction
      next rest l hl =>
        split at h
        · contradiction
        next last r hr =>
          cases h
          intro lane hi
          simp only [RequestTree.shape,Shape.count] at hi
          rw [RequestTree.requestAt]
          split
          · exact ih hl lane (by assumption)
          · exact ih hr _ (by omega)
    split at h
    · split at h <;> try contradiction
      cases h
      intro lane hl
      simp only [RequestTree.requestAt]
      omega
    split at h <;> split at h <;> try contradiction
    all_goals cases h <;> intro lane hl <;> simp only [RequestTree.requestAt] <;> omega

def validSingleRequests (rows : Ledger) (d : Nat) (cs : Clauses) (boxes : List Nat)
    (s : Nat) (tree : RequestTree) :=
  ∀ lane < tree.shape.count,
    let st := tree.shape.state s lane
    match tree.requestAt lane with
    | 0 => net st rows < ((10*d : Nat) - (60 : Int))
    | q+1 =>
      if q < cs.length then killed cs st q = true
      else ∃ b, boxes[q-cs.length]? = some b ∧ covers st d b (4*d) = true

private theorem blockedSingleRequest {rows : Ledger} {d : Nat} {cs : Clauses} {boxes : List Nat} {s : Nat}
    (q : Nat) (hit : killed cs s q = true) : Single.Valid rows d cs boxes s := by
  intro f lo hi ok alive
  unfold killed at hit
  split at hit
  · contradiction
  · next xs m =>
    exact False.elim (alive xs (List.mem_of_getElem? m)
      (fun x hx => has_sound lo (fun i => Nat.le_trans (hi i) (by decide)) ok
        (List.all_eq_true.mp hit _ hx)))

private theorem validSingleRequests_sound {rows : Ledger} {d : Nat} {cs : Clauses} {boxes : List Nat}
    {s : Nat} {tree : RequestTree} (h : validSingleRequests rows d cs boxes s tree) :
    Single.Valid rows d cs boxes s := by
  induction tree generalizing s with
  | leaf q =>
    have cert := h 0 (show 0 < 1 by decide)
    cases q with
    | zero => exact fun _ _ _ p _ => .inl ⟨s,p,cert⟩
    | succ q =>
      change (if q < cs.length then killed cs s q = true
        else ∃ b, boxes[q-cs.length]? = some b ∧ covers s d b (4*d) = true) at cert
      split at cert
      · exact blockedSingleRequest q cert
      · obtain ⟨b,mem,hit⟩ := cert
        exact fun f lo hi op _ => .inr ⟨b,List.mem_of_getElem? mem,covers_sound lo hi op hit⟩
  | fork id l r il ir =>
    apply Single.join id
    · apply il
      intro lane hi
      have e := h lane (by simp [RequestTree.shape,Shape.count]; omega)
      simpa [RequestTree.shape,Shape.state,RequestTree.requestAt,hi] using e
    · apply ir
      intro lane hi
      have e := h (l.shape.count+lane) (by simp [RequestTree.shape,Shape.count]; omega)
      simpa [RequestTree.shape,Shape.state,RequestTree.requestAt,
        show ¬l.shape.count+lane < l.shape.count by omega,Nat.add_sub_cancel_left] using e

def checkSingleRequests (rows : Ledger) (d : Nat) (cs : Clauses) (boxes : List Nat)
    (s : Nat) (tree : RequestTree) :=
  let shape := tree.shape
  let w := widthMask shape
  let cols := treeColumn shape (shape.emitMatrix shape.count 0 0).2 s
  let requests := (tree.emitRequests 0 .nil).2
  let charge := column requests 0
  let goal : Int := (10*d : Nat) - (60 : Int)
  ((charge == 0 || includes (limit w goal (totals w (stillLive w cols) (canPay w cols) rows)) charge) &&
    checkClauses w cols (fun q => column requests (q+1)) 0 cs) &&
    checkSelectors (fun b => boxMask w cols d b (4*d)) (fun q => column requests (cs.length+q+1)) 0 boxes

private theorem checkSingleRequests_sound {rows : Ledger} {d : Nat} {cs : Clauses} {boxes : List Nat} {s : Nat}
    {tree : RequestTree} (ok : checkSingleRequests rows d cs boxes s tree = true)
    (hr : ∀ lane < tree.shape.count, tree.requestAt lane ≤ cs.length+boxes.length) :
    validSingleRequests rows d cs boxes s tree := by
  intro lane hl
  let shape := tree.shape
  let w := widthMask shape
  let cols := treeColumn shape (shape.emitMatrix shape.count 0 0).2 s
  let req := tree.selected
  let st := shape.state s lane
  let goal : Int := (10*d : Nat) - (60 : Int)
  have hw := widthMask_lane shape lane hl
  have hc := fun p => treeColumn_lane shape s p lane hl
  have eq := fun q => tree.selected_bit q lane hl
  simp only [checkSingleRequests,Bool.and_eq_true] at ok
  obtain ⟨⟨charge,clause⟩,box⟩ := ok
  generalize e : tree.requestAt lane = kind
  cases kind with
  | zero =>
    change net st rows < goal
    have needed := eq 0
    simp [e] at needed
    have h : includes (limit w goal (totals w (stillLive w cols) (canPay w cols) rows)) (req 0) = true := by
      rcases Bool.or_eq_true_iff.mp charge with a | b
      · have empty : req 0 = 0 := beq_iff_eq.mp a
        change (req 0).testBit lane = true at needed
        simp [empty] at needed
      · exact b
    have positive := includes_lane h needed
    rw [limit_lane _ _ _ _ hw,
      totals_lane w lane st (stillLive w cols) (canPay w cols) rows hw
        (fun m => live_lane _ _ _ _ _ hw hc) (fun m => pay_lane _ _ _ _ _ hw hc)] at positive
    exact decide_eq_true_eq.mp positive
  | succ q =>
    have bound := hr lane hl
    simp [e] at bound
    have needed := eq (q+1)
    simp [e] at needed
    change if q < cs.length then killed cs st q = true
      else ∃ b, boxes[q-cs.length]? = some b ∧ covers st d b (4*d) = true
    split
    · next bnd =>
      have mem : cs[q]? = some cs[q] := List.getElem?_eq_getElem bnd
      have hit := checkClauses_at (q := 0) (req := fun q => req (q+1)) mem clause
      simp only [Nat.zero_add] at hit
      have all := includes_lane hit needed
      rw [clauseMask_lane w lane st cols _ hw hc] at all
      simpa [killed,mem] using all
    · next bnd =>
      have valid : q-cs.length < boxes.length := by omega
      have mem : boxes[q-cs.length]? = some boxes[q-cs.length] := List.getElem?_eq_getElem valid
      refine ⟨_,mem,?_⟩
      have hit := checkSelectors_at (q := 0) (req := fun i => req (cs.length+i+1)) mem box
      have eq : cs.length+(0+(q-cs.length))+1 = q+1 := by omega
      change includes (boxMask w cols d boxes[q-cs.length] (4*d))
        (req (cs.length+(0+(q-cs.length))+1)) = true at hit
      rw [eq] at hit
      have all := includes_lane hit needed
      rw [boxMask_lane w lane st cols _ _ _ hw hc] at all
      exact all

def passSingleRequests (rows : Ledger) (d : Nat) (cs : Clauses) (boxes : List Nat) (s code : Nat) :=
  match decodeSingle cs.length boxes.length 64 code with
  | none => false
  | some (_,tree) => checkSingleRequests rows d cs boxes s tree

theorem treeSingleRequests {rows : Ledger} {d : Nat} {cs : Clauses} {boxes : List Nat} {s : Nat}
    (code : Nat) (ok : passSingleRequests rows d cs boxes s code = true) : Single.Valid rows d cs boxes s := by
  unfold passSingleRequests at ok
  split at ok
  · contradiction
  · next stop tree h =>
    exact validSingleRequests_sound (checkSingleRequests_sound ok (decodeSingle_range h))

def inspectRequests (xs : Items) (codes : List Nat) :=
  (xs.zip codes).all fun t =>
    let p := t.1
    passSingleRequests (ledger p.1) p.1.length p.2.1 p.2.2 (seed 41) t.2

theorem advanceRequests {xs : Items} {codes : List Nat}
    (h : inspectRequests xs codes = true)
    (tail : Checked (xs.drop codes.length)) : Checked xs := by
  induction codes generalizing xs with
  | nil => exact tail
  | cons c codes ih =>
    cases xs with
    | nil => exact stop
    | cons p xs =>
      simp only [inspectRequests,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact treeSingleRequests c h.1
      · exact ih h.2 tail q m

end DFlat.Flat.Single
