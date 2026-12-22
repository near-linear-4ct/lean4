import DFlat.Generic.Exact
namespace DFlat.Slice
open Probe Trace

/-- Parallel Boolean columns, most significant bit first.
A valid entry 1 = 01 is fixed, 2 = 10 and 3 = 11 are active. -/
abbrev Pair := Nat × Nat
abbrev Planes := List Pair

def digit (q : Nat) (c : Pair) :=
  (if c.1.testBit q then 2 else 0) + (if c.2.testBit q then 1 else 0)

def read (cols : Planes) (q : Nat) : Word := cols.map (digit q)

def agrees (dom x y : Nat) := (x &&& dom) == (y &&& dom)

theorem agrees_at {dom x y q : Nat} (h : agrees dom x y = true)
    (hd : dom.testBit q = true) : x.testBit q = y.testBit q := by
  have := congrArg (fun n : Nat => n.testBit q) (beq_iff_eq.mp h : x &&& dom = y &&& dom)
  simpa [hd] using this

/-- A conditional bitwise move. -/
def blend (mask a b : Nat) := b ^^^ ((a ^^^ b) &&& mask)

@[simp] theorem blend_at (x a b q : Nat) :
    (blend x a b).testBit q = if x.testBit q then a.testBit q else b.testBit q := by
  simp only [blend,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit q <;> cases a.testBit q <;> cases b.testBit q <;> rfl

def shiftIf (mask : Nat) : Planes → Planes
  | [] => []
  | (a,b)::xs =>
    let next := xs.headD (0,0)
    (blend mask next.1 a, blend mask next.2 b)::shiftIf mask xs

def signal (regs : Planes) (i : Nat) := regs[i]?.getD (0,0)

theorem signal_shift (x : Nat) (rs : Planes) (i : Nat) :
    signal (shiftIf x rs) i =
      (blend x (signal rs (i+1)).1 (signal rs i).1,
       blend x (signal rs (i+1)).2 (signal rs i).2) := by
  induction rs generalizing i with
  | nil => simp [signal,shiftIf,blend]
  | cons a rs ih =>
    obtain ⟨a,b⟩ := a
    cases i with
    | zero => cases rs <;> rfl
    | succ i => simpa [shiftIf,signal] using ih i

/-- At row q the unconsumed register pairs are
(present, value) for the remaining bits of the row. -/
def Stream (regs : Planes) (q m k : Nat) (bits : Row) :=
  ∀ i, ((signal regs i).1.testBit q = true ↔ k+i < m) ∧
    (k+i < m → (signal regs i).2.testBit q = bits (k+i))

theorem Stream.consume {regs : Planes} {q m k : Nat} {bits : Row}
    (h : Stream regs q m k bits) (x : Nat) :
    Stream (shiftIf x regs) q m (if x.testBit q then k+1 else k) bits := by
  intro i
  rw [signal_shift]
  cases e : x.testBit q
  · simpa only [blend_at,e,Bool.false_eq_true,ite_false] using h i
  · have hz := h (i+1)
    simpa only [blend_at,e,ite_true,show k+1+i=k+(i+1) by omega] using hz

variable {b l d m : Nat}

def rankBit (b d i : Nat) := selector b d i <<< (b <<< (i-1))

/-- XOR the explicit ranks with the ring-length parity to recover rank 0. -/
def parityPlane (b d : Nat) (odd : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => parityPlane b d odd k ^^^
    (if k=0 then (if odd then low (b <<< d) else 0) else rankBit b d k)

theorem parity_read (hl : l < b) (s : Row) (odd : Bool) (k : Nat) (hk : k≤d+1) :
    (parityPlane b d odd k).testBit (addr b l d s) =
      phase (fun i => if i=0 then odd else s i) k := by
  induction k with
  | zero => simp [parityPlane,phase]
  | succ k ih =>
    rw [parityPlane,phase,Nat.testBit_xor,ih (by omega)]
    by_cases h : k=0
    · cases odd <;> simp [h,addr_lt hl]
    · simp only [ite_eq_right h,rankBit,mask_high hl (by omega : 0<k) (by omega : k≤d)]

def registers (b m : Nat) (odd : Bool) : Planes :=
  let d := m-1
  let all := low (b <<< d)
  (List.range m).map fun i =>
    (all, if i=0 then parityPlane b d odd m else rankBit b d i)

theorem start_stream (hl : l < b) (s : Row) (odd : Bool) (m : Nat) :
    Stream (registers b m odd) (addr b l (m-1) s) m 0 (restore m odd s) := by
  intro i
  rw [Nat.zero_add]
  by_cases hm : i<m
  · have hi : i < (List.range m).length := by simpa
    simp only [signal, registers,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,
      Option.getD_some,List.getElem_range,bit_low,addr_lt hl,decide_true]
    refine ⟨iff_of_true trivial hm,fun _ => ?_⟩
    by_cases h : i=0
    · simp only [restore,ite_eq_left h, parity_read (d:=m-1) hl s odd m (by omega)]
    · simp only [restore,ite_eq_right h,rankBit,mask_high hl (by omega : 0<i) (by omega : i≤m-1)]
  · have hi : (registers b m odd).length ≤ i := by simp [registers];omega
    simp [signal,List.getElem?_eq_none hi,hm]

end DFlat.Slice
