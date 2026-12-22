import DFlat.Cartwheel.NineFan
import DFlat.Rules.Transfer

/-! A short sequence of turns suffices to read the degree conditions of
a rule in the two-ring chart. Program locations are stack offsets: initially
the sender is on top of the center. Every instruction pushes one location.
If a corner is missing we conservatively stop and discard the remaining
constraints, never the possible transfer. -/
namespace DFlat.Cartwheel.Flow
open Plane Rules Rules.Rotation Rules.Wheel

structure Requirement where
  label : Nat
  lo : Nat
  hi : Nat

structure Charge where
  weight : Nat
  req : List Requirement

def accepts (f : Nat → Nat) (r : Requirement) :=
  r.lo ≤ f r.label ∧ f r.label ≤ r.hi

instance (f : Nat → Nat) (r : Requirement) : Decidable (accepts f r) := by
  unfold accepts; infer_instance

def score (f : Nat → Nat) : List Charge → Nat
  | [] => 0
  | c::cs => (if ∀ p ∈ c.req, accepts f p then c.weight else 0) + score f cs

structure Op where
  a : Nat
  b : Nat
  back : Bool
  lo : Nat
  hi : Nat

structure Trial where
  weight : Nat
  lo : Nat
  hi : Nat
  ops : List Op

def upper (r : Rules.Row) := if r.hi = 0 then 9 else r.hi

def test (r : Rule) (l h i : Nat) :=
  let q := r.row i
  l == q.lo && h == upper q && l ≤ 9 && h ≤ 9 && 5 ≤ h

def legal (r : Rule) (reg : List Nat) : List Op → Bool
  | [] => true
  | op::rest =>
    let a := (reg[op.a]?).getD 0
    let b := (reg[op.b]?).getD 0
    let j := r.spin op.back a b
    a != 0 && b != 0 && j != 0 && test r op.lo op.hi j && legal r (j::reg) rest

def verified : List Rule → List (Option Trial) → Bool
  | [], [] => true
  | r::rs, none::ps => ((r.row 2).hi != 0 && (r.row 2).hi < 9) && verified rs ps
  | r::rs, some q::ps =>
      ((r.amount == q.weight && test r q.lo q.hi 1) && legal r [1,2] q.ops) && verified rs ps
  | _,_ => false

def corner (tri : Triples) (a b : Nat) (back : Bool) : Option Nat :=
  tri.findSome? fun p =>
    if p.1 == a then
      if back then if p.2.2 == b then some p.2.1 else none
      else if p.2.1 == b then some p.2.2 else none
    else none

/-- The hub is known to have degree at least nine. A full interval adds
no useful restriction to the completion of the second ring. -/
def attach (d : List Nat) (i lo hi : Nat) (tail : Option (List Requirement)) :=
  if i < d.length then
    let k := (d[i]?).getD 0
    if lo ≤ k && k ≤ hi then tail else none
  else if lo ≤ 5 && hi == 9 then tail
  else tail.map (⟨i,lo,hi⟩ :: ·)

def run (d : List Nat) (tri : Triples) (st : List Nat) : List Op → Option (List Requirement)
  | [] => some []
  | op::rest =>
    match corner tri ((st[op.a]?).getD 0) ((st[op.b]?).getD 0) op.back with
    | none => some []
    | some i => attach d i op.lo op.hi (run d tri (i::st) rest)

def project (d : List Nat) (tri : Triples) (i : Nat) (q : Trial) : Option Charge :=
  let k := (d[i]?).getD 0
  if q.lo ≤ k && k ≤ q.hi then (run d tri [i,0] q.ops).map (Charge.mk q.weight)
  else none

def rows (d : List Nat) (tri : Triples) (i : Nat) : List (Option Trial) → List Charge
  | [] => []
  | none::ps => rows d tri i ps
  | some q::ps => match project d tri i q with
    | none => rows d tri i ps
    | some c => c :: rows d tri i ps

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {F : Nat → Fin (n+1)} {d : List Nat} {tri : Triples}
    {i x y : Nat} {r : Rule} {g : Nat → Fin (n+1)}

structure Chart (t : G.Triangulated) (d : List Nat) (tri : Triples) (F : Nat → Fin (n+1)) : Prop where
  small : ∀ i, i < d.length → (d[i]?).getD 0 = stamp t (F i)
  high : 9 ≤ t.graph.degree (F 0)
  angles : ∀ p ∈ tri, Turn G (F p.1) (F p.2.1) (F p.2.2)

private theorem test_ok {l h j} (fit : test r l h j = true)
    {v : Fin (n+1)} (ok : (r.row j).allows (t.graph.degree v)) :
    l ≤ stamp t v ∧ stamp t v ≤ h := by
  simp only [test,upper,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
  unfold Row.allows at ok
  unfold stamp
  split at fit <;> omega

private theorem observed {back : Bool} {a b c : Nat}
    (spin : ∀ p ∈ tri, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (seen : corner tri a b back = some c) : (frame t).step back (F a) (F b) (F c) := by
  obtain ⟨p,hp,eq⟩ := List.exists_of_findSome?_eq_some seen
  have current := spin p hp
  cases back <;> simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq] at eq
  all_goals unfold Frame.step; simp only [frame,Bool.false_eq_true,↓reduceIte]; grind


variable {α : Nat → Nat} (fits : ∀ i lo hi, 5 ≤ hi →
  lo ≤ stamp t (F i) ∧ stamp t (F i) ≤ hi → lo ≤ α i ∧ α i ≤ hi)
include fits

private theorem attach_ok {lo hi : Nat} (hi5 : 5 ≤ hi) {tail : Option (List Requirement)}
    (chart : Chart t d tri F) (h : lo ≤ stamp t (F i) ∧ stamp t (F i) ≤ hi)
    (ok : ∃ l, tail = some l ∧ ∀ p ∈ l, accepts α p) :
    ∃ l, attach d i lo hi tail = some l ∧ ∀ p ∈ l, accepts α p := by
  obtain ⟨l,rfl,m⟩ := ok
  unfold attach
  split
  · next lt =>
    rw [chart.small _ lt]
    simp [h]; exact m
  split
  · exact ⟨l,rfl,m⟩
  · refine ⟨_,rfl,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact fits i lo hi hi5 h
    · exact m _ mem

private theorem run_ok {reg st : List Nat} {ops : List Op}
    (chart : Chart t d tri F) (m : Match (frame t) (F i) (F 0) r g)
    (check : legal r reg ops = true)
    (agree : ∀ k : Nat, (reg[k]?).getD 0 ≠ 0 → g ((reg[k]?).getD 0) = F ((st[k]?).getD 0)) :
    ∃ l, run d tri st ops = some l ∧ ∀ p ∈ l, accepts α p := by
  induction ops generalizing reg st with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons op rest ih =>
    simp only [legal,Bool.and_eq_true,bne_iff_ne] at check
    obtain ⟨⟨⟨⟨na,nb⟩,nj⟩,ok⟩,h⟩ := check
    rw [run]
    split
    · exact ⟨[],rfl,by simp⟩
    next i' eq =>
      have enforced := m.face op.back _ _ nb nj
      rw [agree _ na,agree _ nb] at enforced
      have forced := Frame.forced enforced (observed chart.angles eq)
      have lo := test_ok ok (m.degree _)
      rw [forced] at lo
      have hi5 : 5 ≤ op.hi := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
      apply attach_ok fits hi5 chart lo
      refine ih h ?_
      intro k nz
      cases k with
      | zero => exact forced
      | succ k => exact agree k nz

private theorem project_ok {q : Trial} (chart : Chart t d tri F) (hi : i < d.length)
    (m : Match (frame t) (F i) (F 0) r g) (source : test r q.lo q.hi 1 = true)
    (check : legal r [1,2] q.ops = true) :
    ∃ l, project d tri i q = some ⟨q.weight,l⟩ ∧ ∀ p ∈ l, accepts α p := by
  have lo := test_ok source (m.degree 1)
  rw [m.source] at lo
  obtain ⟨l,eq,h⟩ := run_ok (st:=[i,0]) fits chart m check (by
    intro k nz
    cases k with
    | zero => exact m.source
    | succ k =>
      cases k with
      | zero => exact m.target
      | succ => exact False.elim (nz rfl))
  exact ⟨l,by simp [project,chart.small _ hi,lo,eq],h⟩

private theorem upper_bound (chart : Chart t d tri F) (hi : i < d.length)
    {rs : List Rule} {ps : List (Option Trial)} (valid : verified rs ps = true) :
    transfer rs (Applies (frame t) (F i) (F 0)) ≤ score α (rows d tri i ps) := by
  induction ps generalizing rs with
  | nil =>
    cases rs
    · exact Nat.le_refl _
    · contradiction
  | cons q ps ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
    let P := Applies (frame t) (F i) (F 0)
    change sent P r + transfer rs P ≤ _
    cases q with
    | none =>
      simp only [verified,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at valid
      have no : ¬ P r := by
        rintro ⟨g,m⟩
        have le := (m.degree 2).2.resolve_left valid.1.1
        rw [m.target] at le
        exact Nat.not_lt_of_ge chart.high (Nat.lt_of_le_of_lt le valid.1.2)
      rw [sent,ite_eq_right no,Nat.zero_add]
      exact ih valid.2
    | some q =>
      simp only [verified,Bool.and_eq_true,beq_iff_eq] at valid
      obtain ⟨⟨⟨wt,src⟩,ok⟩,tail⟩ := valid
      have le := ih tail
      by_cases app : P r
      · obtain ⟨g,m⟩ := app
        obtain ⟨l,e,h⟩ := project_ok fits chart hi m src ok
        rw [rows,e,score,ite_eq_left h,sent,ite_eq_left (show P r from ⟨g,m⟩),wt]
        exact Nat.add_le_add_left le _
      · rw [sent,ite_eq_right app,Nat.zero_add,rows]
        cases project d tri i q with
        | none => exact le
        | some a => exact Nat.le_trans le (Nat.le_add_left _ _)

omit fits

/-- The optional entries correspond in order to the 84 directed rules.
Omissions are justified by the degree of the recipient. -/
def programs : List (Option Trial) := [
  some ⟨2,5,5,[]⟩,
  some ⟨1,5,6,[⟨0,1,false,5,5⟩]⟩,
  some ⟨1,5,6,[⟨0,1,true,5,5⟩]⟩,
  some ⟨1,5,6,[⟨0,1,true,5,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,5,6,[⟨0,1,false,5,6⟩, ⟨1,0,false,5,5⟩]⟩,
  some ⟨1,5,6,[⟨0,1,true,5,6⟩, ⟨1,0,true,5,6⟩, ⟨1,0,false,5,5⟩]⟩,
  some ⟨1,5,6,[⟨0,1,false,5,6⟩, ⟨1,0,false,5,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,6,6,[⟨0,1,false,6,6⟩, ⟨1,0,false,5,6⟩, ⟨1,0,true,5,6⟩, ⟨2,0,true,5,5⟩]⟩,
  some ⟨1,6,6,[⟨0,1,true,6,6⟩, ⟨1,0,true,5,6⟩, ⟨1,0,false,5,6⟩, ⟨2,0,false,5,5⟩]⟩,
  some ⟨1,6,6,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨3,1,false,5,5⟩, ⟨1,2,true,5,6⟩]⟩,
  some ⟨1,6,6,[⟨0,1,false,5,5⟩, ⟨1,0,false,6,6⟩, ⟨3,1,true,5,5⟩, ⟨1,2,false,5,6⟩]⟩,
  some ⟨1,6,6,[⟨0,1,true,6,6⟩, ⟨1,0,true,6,6⟩, ⟨3,1,false,5,5⟩, ⟨2,1,false,5,6⟩, ⟨3,0,false,5,6⟩]⟩,
  some ⟨1,6,6,[⟨0,1,false,6,6⟩, ⟨1,0,false,6,6⟩, ⟨3,1,true,5,5⟩, ⟨2,0,false,5,6⟩, ⟨3,0,false,5,6⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,6⟩, ⟨1,0,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,6⟩, ⟨1,0,true,5,6⟩, ⟨2,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,6⟩, ⟨1,0,false,5,6⟩, ⟨2,0,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,6⟩, ⟨1,0,true,5,6⟩, ⟨2,3,false,5,5⟩, ⟨2,1,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,2,false,5,6⟩, ⟨2,0,false,5,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,5,5⟩, ⟨2,1,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,2,false,7,7⟩, ⟨2,0,false,5,5⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,3,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨3,2,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,5,5⟩, ⟨3,0,false,6,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,7,7⟩, ⟨2,3,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨3,2,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,5,5⟩, ⟨3,0,false,7,7⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩, ⟨3,0,true,5,5⟩, ⟨3,2,false,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,6,6⟩, ⟨1,0,false,6,6⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨3,2,true,6,9⟩]⟩,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,5,5⟩, ⟨3,0,true,6,6⟩, ⟨4,0,true,5,5⟩, ⟨4,3,false,7,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,6,6⟩, ⟨1,0,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,6,6⟩, ⟨4,0,false,5,5⟩, ⟨4,3,true,7,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,6,6⟩, ⟨3,0,true,5,5⟩, ⟨4,5,false,6,9⟩, ⟨6,4,false,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,6,9⟩, ⟨1,2,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,6,6⟩, ⟨4,0,false,5,5⟩, ⟨6,3,true,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩, ⟨4,2,false,5,5⟩, ⟨3,2,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,5⟩, ⟨1,0,false,6,6⟩, ⟨2,0,false,5,5⟩, ⟨4,2,true,5,5⟩, ⟨3,0,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,6,6⟩, ⟨3,0,true,5,5⟩, ⟨4,0,true,6,6⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,6,6⟩, ⟨1,0,false,5,5⟩, ⟨2,0,false,6,6⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,6,6⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,6,6⟩, ⟨3,0,true,5,5⟩, ⟨4,0,true,5,5⟩, ⟨4,3,false,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,6,6⟩, ⟨1,0,false,6,6⟩, ⟨2,0,false,6,6⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,5,5⟩, ⟨4,3,true,6,9⟩]⟩,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,2,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,7,9⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,5,5⟩, ⟨5,0,false,6,6⟩, ⟨6,0,false,6,9⟩, ⟨5,6,false,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,2,false,6,6⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,7,9⟩, ⟨5,0,false,5,5⟩, ⟨4,3,true,6,6⟩, ⟨5,0,true,6,9⟩, ⟨2,7,true,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,5,5⟩, ⟨2,1,false,7,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,5⟩, ⟨1,0,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨2,1,true,7,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,6,6⟩, ⟨3,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,5⟩, ⟨1,0,false,6,6⟩, ⟨2,0,false,6,6⟩, ⟨3,0,false,5,5⟩]⟩,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩, ⟨3,0,true,5,5⟩, ⟨4,0,true,7,9⟩, ⟨4,3,false,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,false,5,5⟩, ⟨1,0,false,6,6⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,7,9⟩, ⟨4,3,true,6,9⟩]⟩,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,5,5⟩, ⟨2,1,false,6,6⟩, ⟨3,0,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,2,false,7,7⟩, ⟨2,0,false,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩]⟩,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,0,true,6,6⟩, ⟨2,3,false,5,5⟩, ⟨2,1,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,5,5⟩, ⟨1,2,false,7,7⟩, ⟨2,0,false,6,6⟩, ⟨1,0,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,2,false,6,6⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,6,6⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,5,5⟩, ⟨7,5,false,6,9⟩, ⟨6,1,false,6,6⟩, ⟨7,0,false,6,6⟩, ⟨8,0,false,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,6,6⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,7,7⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,6,6⟩, ⟨7,3,true,6,9⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,6,6⟩, ⟨6,0,false,6,6⟩]⟩,
  none,
  none,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩, ⟨3,4,false,7,7⟩, ⟨4,0,false,5,5⟩, ⟨4,3,false,5,5⟩, ⟨5,0,false,6,9⟩, ⟨3,2,true,5,5⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,7,7⟩, ⟨3,0,false,6,6⟩, ⟨4,0,false,5,5⟩, ⟨2,1,true,5,5⟩, ⟨3,0,true,6,9⟩, ⟨6,5,false,5,5⟩]⟩,
  none,
  none,
  none,
  none,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,2,false,7,7⟩, ⟨2,0,false,6,6⟩, ⟨3,0,false,6,6⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,6,6⟩, ⟨5,0,false,5,5⟩, ⟨6,0,false,6,9⟩, ⟨6,5,true,5,5⟩, ⟨7,0,true,6,9⟩]⟩,
  some ⟨1,7,7,[⟨0,1,true,7,7⟩, ⟨1,2,false,7,7⟩, ⟨2,0,false,6,6⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,6,6⟩, ⟨5,0,false,6,6⟩, ⟨5,0,false,5,5⟩, ⟨6,0,false,6,9⟩, ⟨6,5,true,5,5⟩, ⟨7,0,true,6,9⟩]⟩,
  none,
  none,
  none,
  none,
  some ⟨1,8,8,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,3,false,5,5⟩, ⟨3,0,false,5,5⟩]⟩,
  some ⟨1,8,8,[⟨0,1,true,5,5⟩, ⟨1,0,true,6,6⟩, ⟨2,0,true,5,5⟩, ⟨3,4,false,5,5⟩, ⟨4,0,false,5,5⟩, ⟨5,0,false,7,9⟩, ⟨7,5,false,6,9⟩, ⟨6,5,false,5,5⟩, ⟨4,3,true,6,9⟩]⟩,
  some ⟨1,8,8,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,7,9⟩, ⟨3,4,false,5,5⟩, ⟨4,0,false,6,6⟩, ⟨5,0,false,5,5⟩, ⟨7,2,true,6,9⟩, ⟨3,0,false,5,5⟩, ⟨7,6,false,6,9⟩]⟩,
  some ⟨1,8,8,[⟨0,1,true,6,6⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,5,5⟩, ⟨3,0,true,5,5⟩, ⟨4,0,true,5,5⟩]⟩,
  some ⟨1,8,8,[⟨0,1,false,6,6⟩, ⟨1,0,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,5,5⟩]⟩,
  some ⟨1,8,8,[⟨0,1,true,5,5⟩, ⟨1,0,true,5,5⟩, ⟨2,0,true,5,5⟩, ⟨3,0,true,5,5⟩, ⟨4,0,true,7,9⟩, ⟨5,0,true,5,5⟩, ⟨7,5,false,6,9⟩]⟩,
  some ⟨1,8,8,[⟨0,1,false,5,5⟩, ⟨1,0,false,5,5⟩, ⟨2,0,false,5,5⟩, ⟨3,0,false,5,5⟩, ⟨4,0,false,7,9⟩, ⟨5,0,false,5,5⟩, ⟨7,5,true,6,9⟩]⟩]

set_option maxRecDepth 10000 in
private theorem table : verified rules programs = true := by decide +kernel

def flow (word : List Nat) (i : Nat) :=
  rows (9::word) (Fan.triangles word) i programs

theorem estimate {word : List Nat} (t : G.Triangulated)
    (high : 9 ≤ t.graph.degree (F 0))
    (letters : (rim word.length).map (stamp t ∘ F) = word)
    (spins : ∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (hi : i ≤ word.length) :
    phi t (F i) (F 0) ≤ (score (stamp t ∘ F) (flow word i) : Int) := by
  have chart : Chart t (9::word) (Fan.triangles word) F := by
    refine ⟨?_,high,spins⟩
    intro j hj
    cases j with
    | zero => exact (Nat.min_eq_right high).symm
    | succ j =>
      rw [List.getElem?_cons_succ]
      have lt : j < word.length := Nat.lt_of_succ_lt_succ hj
      have ht : j < (rim word.length).length := by simpa [rim] using lt
      have key := congrArg (fun l : List Nat => l[j]?) letters
      simp only [List.getElem?_map,List.getElem?_eq_getElem ht,Option.map_some,
        Function.comp_apply] at key
      rw [← key]
      simp [rim,Nat.add_comm]
  exact Int.ofNat_le.mpr (upper_bound (fun _ _ _ _ h => h) chart (show i < (9::word).length by simp; omega) table)

theorem estimate_max {word : List Nat} (t : G.Triangulated)
    (high : 9 ≤ t.graph.degree (F 0))
    (letters : (rim word.length).map (stamp t ∘ F) = word)
    (spins : ∀ p ∈ Fan.triangles word, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (hi : i ≤ word.length) :
    phi t (F i) (F 0) ≤ (score (fun i => max 5 (stamp t (F i))) (flow word i) : Int) := by
  have chart : Chart t (9::word) (Fan.triangles word) F := by
    refine ⟨?_,high,spins⟩
    intro j hj
    cases j with
    | zero => exact (Nat.min_eq_right high).symm
    | succ j =>
      rw [List.getElem?_cons_succ]
      have lt : j < word.length := Nat.lt_of_succ_lt_succ hj
      have ht : j < (rim word.length).length := by simpa [rim] using lt
      have key := congrArg (fun l : List Nat => l[j]?) letters
      simp only [List.getElem?_map,List.getElem?_eq_getElem ht,Option.map_some,
        Function.comp_apply] at key
      rw [← key]
      simp [rim,Nat.add_comm]
  exact Int.ofNat_le.mpr (upper_bound (fun i _ _ _ h => by change _ ≤ max 5 (stamp t (F i)) ∧ max 5 (stamp t (F i)) ≤ _; omega) chart (show i < (9::word).length by simp; omega) table)

end DFlat.Cartwheel.Flow
