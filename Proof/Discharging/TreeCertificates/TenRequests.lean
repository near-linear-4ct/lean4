import Requests
import DFlat.Cartwheel.TenLedger
namespace DFlat.Cartwheel.Tree.Packet
set_option maxRecDepth 20000

def decodeTen (clauses : Nat) : Nat → Nat → Option (Nat × RequestTree)
  | 0, _ => none
  | fuel+1, code =>
    let tag := code%256
    let tail := code/256
    if tag = 0 then some (tail,.leaf 0)
    else if tag ≤ 164 then
      match decodeTen clauses fuel tail with
      | none => none
      | some (more,l) =>
        match decodeTen clauses fuel more with
        | none => none
        | some (stop,r) => some (stop,.fork (tag-1) l r)
    else if tag < 253 then
      let q := tag-165
      if q < clauses then some (tail,.leaf (q+1)) else none
    else
      let q := (tag-253)*256+tail%256
      if q < clauses then some (tail/256,.leaf (q+1)) else none

private theorem decodeTen_range {clauses fuel code stop : Nat} {tree : RequestTree}
    (h : decodeTen clauses fuel code = some (stop,tree)) :
    ∀ lane < tree.shape.count, tree.requestAt lane ≤ clauses := by
  induction fuel generalizing code stop tree with
  | zero => contradiction
  | succ fuel ih =>
    rw [decodeTen] at h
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
    split at h <;> split at h <;> try contradiction
    all_goals cases h <;> intro lane hl <;> simp only [RequestTree.requestAt] <;> omega

def validRequests (rows : Ledger) (goal : Int) (cs : Clauses) (s : Nat)
    (tree : RequestTree) :=
  ∀ lane < tree.shape.count,
    let st := tree.shape.state s lane
    match tree.requestAt lane with
    | 0 => net st rows < goal
    | q+1 => killed cs st q = true

private theorem blockedTenRequest {rows : Ledger} {goal : Int} {cs : Clauses} {s : Nat} (q : Nat)
    (hit : killed cs s q = true) : Tree.Valid rows goal cs s := by
  intro f lo hi ok alive
  unfold killed at hit
  split at hit
  · contradiction
  · next xs m =>
    exact False.elim (alive xs (List.mem_of_getElem? m)
      (fun x hx => has_sound lo hi ok (List.all_eq_true.mp hit _ hx)))

private theorem validRequests_sound {rows : Ledger} {goal : Int} {cs : Clauses} {s : Nat}
    {tree : RequestTree} (h : validRequests rows goal cs s tree) : Tree.Valid rows goal cs s := by
  induction tree generalizing s with
  | leaf q =>
    have cert := h 0 (show 0 < 1 by decide)
    cases q with
    | zero => exact fun _ _ _ p _ => ⟨s,p,cert⟩
    | succ q => exact blockedTenRequest q cert
  | fork id l r il ir =>
    apply Tree.join id
    · apply il
      intro lane hi
      have e := h lane (by simp [RequestTree.shape,Shape.count]; omega)
      simpa [RequestTree.shape,Shape.state,RequestTree.requestAt,hi] using e
    · apply ir
      intro lane hi
      have e := h (l.shape.count+lane) (by simp [RequestTree.shape,Shape.count]; omega)
      simpa [RequestTree.shape,Shape.state,RequestTree.requestAt,
        show ¬l.shape.count+lane < l.shape.count by omega,Nat.add_sub_cancel_left] using e

def checkRequests (rows : Ledger) (goal : Int) (cs : Clauses) (s : Nat) (tree : RequestTree) :=
  let shape := tree.shape
  let w := widthMask shape
  let cols := treeColumn shape (shape.emitMatrix shape.count 0 0).2 s
  let requests := (tree.emitRequests 0 .nil).2
  let charge := column requests 0
  (charge == 0 || includes (limit w goal (totals w (stillLive w cols) (canPay w cols) rows)) charge) &&
    checkClauses w cols (fun q => column requests (q+1)) 0 cs

private theorem checkRequests_sound {rows : Ledger} {goal : Int} {cs : Clauses} {s : Nat}
    {tree : RequestTree} (ok : checkRequests rows goal cs s tree = true)
    (hr : ∀ lane < tree.shape.count, tree.requestAt lane ≤ cs.length) :
    validRequests rows goal cs s tree := by
  intro lane hl
  let shape := tree.shape
  let w := widthMask shape
  let cols := treeColumn shape (shape.emitMatrix shape.count 0 0).2 s
  let req := tree.selected
  let st := shape.state s lane
  have hw := widthMask_lane shape lane hl
  have hc := fun p => treeColumn_lane shape s p lane hl
  have eq := fun q => tree.selected_bit q lane hl
  obtain ⟨charge,clause⟩ := Bool.and_eq_true_iff.mp ok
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
    change killed cs st q = true
    have hq := hr lane hl
    rw [e] at hq
    have bnd : q < cs.length := by omega
    have mem : cs[q]? = some cs[q] := List.getElem?_eq_getElem bnd
    have hit := checkClauses_at (q := 0) (req := fun q => req (q+1)) mem clause
    have needed := eq (q+1)
    simp [e] at needed
    simp only [Nat.zero_add] at hit
    have all := includes_lane hit needed
    rw [clauseMask_lane w lane st cols _ hw hc] at all
    simpa [killed,mem] using all

def passTenRequests (rows : Ledger) (goal : Int) (cs : Clauses) (s code : Nat) :=
  match decodeTen cs.length 64 code with
  | none => false
  | some (_,tree) => checkRequests rows goal cs s tree

theorem treeTenRequests {rows : Ledger} {goal : Int} {cs : Clauses} {s : Nat}
    (code : Nat) (ok : passTenRequests rows goal cs s code = true) : Tree.Valid rows goal cs s := by
  unfold passTenRequests at ok
  split at ok
  · contradiction
  · next stop tree h =>
    exact validRequests_sound (checkRequests_sound ok (decodeTen_range h))

def manyTenRequests (make : Build) (xs : List Entry) (codes : List Nat) :=
  (xs.zip codes).all fun p => passTenRequests (make p.1.1) (target p.1.1) p.1.2 0 p.2

theorem severalTenRequests {make : Build} {xs : List Entry} {codes : List Nat}
    (h : manyTenRequests make xs codes = true)
    (tail : Complete make (xs.drop codes.length)) : Complete make xs := by
  induction codes generalizing xs with
  | nil => exact tail
  | cons c codes ih =>
    cases xs with
    | nil => exact endOf _
    | cons p xs =>
      simp only [manyTenRequests,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact treeTenRequests c h.1
      · exact ih h.2 tail q m

end DFlat.Cartwheel.Tree.Packet
