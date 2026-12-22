import RamDiskQuery
import RamLinearProbe
import RamFinite
import DFlat.Cycles.FiveReplay

/-! State interface for bounded local menu schedules. Each saved palette
has one word per vertex of the simple quotient. -/
namespace DFlat.Ram.Disk
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Physical Physical.KempeGraph
open DFlat.Cycles.Five Outside DFlat.Ram.Probe

structure Context where
  n : Nat
  e : Nat
  f : Nat
  R : Rotation n e f
  active : Fin (n+1) → Bool
  ring : Fin 5 → Fin (n+1)
  w : Nat
  simple : R.Simple
  sparse : e ≤ 3*(n+1)
  width : wordSize 4 (n+1) ≤ w
  fit : n+1+2*e+100 < 2^w

def Context.graph (c : Context) := activeAdj c.R c.active

def paletteAt (slot : Nat) : Arr := 720+slot

structure Memory (c : Context) (s : State) : Prop where
  order : s.regs 30 = c.n+1
  ends : Endpoints s c.R
  active : ∀ x : Fin (c.n+1), (s.arrs 400)[x.val]? = some (c.active x).toNat
  ring : ∀ x : Fin 5, (s.arrs 727)[x.val]? = some (c.ring x).val

structure Values (c : Context) where
  bank : Replay.Bank (Fin (c.n+1))
  mask : Fin (c.n+1) → Bool
  alt : Fin (c.n+1) → Color

structure Stored (c : Context) (s : State) (a : Values c) : Prop where
  mem : Memory c s
  palettes : ∀ slot < 7, ∀ x : Fin (c.n+1), (s.arrs (paletteAt slot))[x.val]? = some (a.bank slot x).val
  mask : ∀ x : Fin (c.n+1), (s.arrs 414)[x.val]? = some (a.mask x).toNat
  alt : ∀ x : Fin (c.n+1), (s.arrs 714)[x.val]? = some (a.alt x).val
  proper : ∀ slot < 7, Coloring c.graph (a.bank slot)
  altProper : Coloring c.graph a.alt

structure Instance where
  c : Context
  s : State
  values : Values c

def valid (i : Instance) : Prop := Stored i.c i.s i.values

def probeModel : Model Instance where
  s := Instance.s
  w i := i.c.w
  wide i := by have := i.c.fit; omega

def ringWord (x : Fin 5) : Expr := .read 727 (.const x.val)

theorem ring_eval {i : Instance} (h : valid i) (x : Fin 5) :
    Has probeModel i (ringWord x) (i.c.ring x).val := by
  change (ringWord x).eval i.c.w i.s = _
  have fit := i.c.fit
  exact eval_read (eval_const (x.isLt.trans (by omega))) (h.mem.ring x)
    ((i.c.ring x).isLt.trans (by omega))

def atColor (slot : Nat) (a : Fin 5) (i : Instance) := i.values.bank slot (i.c.ring a)

theorem color_fixed (slot : Nat) (idx : Fin 5) (room : slot < 7) :
    Fixed probeModel valid (atColor slot idx) := by
  have word : Word probeModel valid (fun i => (atColor slot idx i).val) := by
    refine .leaf (.read (paletteAt slot) (ringWord idx)) fun i h => ?_
    change (Expr.read (paletteAt slot) (ringWord idx)).eval i.c.w i.s = _
    have fit := i.c.fit
    exact eval_read (ring_eval h idx) (h.palettes slot room (i.c.ring idx))
      ((atColor slot idx i).isLt.trans (by omega))
  exact ((word.finite (k:=3) (fun i _ => Nat.le_of_lt_succ (atColor slot idx i).isLt)
    (fun i _ => by change 3 < 2^i.c.w; have := i.c.fit; omega)).map
      (fun val => (Fin.ofNat 4 val : Color))).congr
      fun i _ => Fin.ext (Nat.mod_eq_of_lt (atColor slot idx i).isLt)

def colorArg (arg : QueryColor (Fin 5)) (i : Instance) : Color :=
  Replay.QueryColor.eval i.values.bank (Replay.mapColor i.c.ring arg)

theorem arg_fixed (arg : QueryColor (Fin 5)) (ok : Replay.validColor arg) :
    Fixed probeModel valid (colorArg arg) := by
  cases arg with
  | «at» slot a => exact color_fixed slot a ok
  | unused slot a b c =>
    exact ((color_fixed slot a ok).op (color_fixed slot b ok) (fun x y => (x,y))).op
      (color_fixed slot c ok) (fun p z => unusedColor p.1 p.2 z)
  | swapped slot p x =>
    exact (color_fixed slot x ok).map (DFlat.Cycles.Four.pair p)

theorem Memory.of_frame {c : Context} {s t : State} (safe : Memory c s)
    (a36 : t.arrs 36 = s.arrs 36) (a37 : t.arrs 37 = s.arrs 37)
    (a400 : t.arrs 400 = s.arrs 400) (a727 : t.arrs 727 = s.arrs 727)
    (r30 : t.regs 30 = s.regs 30) (r37 : t.regs 37 = s.regs 37) :
    Memory c t := by
  refine ⟨r30.trans safe.order,⟨r37.trans safe.ends.1,?_⟩,?_,?_⟩
  · rintro ⟨i,_|_⟩
    · change (t.arrs 36)[i.val]? = some (c.R.tail (i,false)).val
      rw [a36]; exact safe.ends.2 (i,false)
    · change (t.arrs 37)[i.val]? = some (c.R.tail (i,true)).val
      rw [a37]; exact safe.ends.2 (i,true)
  · intro x; rw [a400]; exact safe.active x
  · intro x; rw [a727]; exact safe.ring x

theorem copy_palette {c : Context} {s : State} (src dst : Arr) (ne : src ≠ dst)
    (order : s.regs 30 = c.n+1) (colors : Fin (c.n+1) → Color)
    (before : ∀ x, (s.arrs src)[x.val]? = some (colors x).val) :
    ∃ t time, Exec c.w (writeArray 30 dst (.read src (.reg 94))) s t time ∧
      time ≤ 30*(c.n+2) ∧ (∀ x, (t.arrs dst)[x.val]? = some (colors x).val) ∧
      (∀ a, a ≠ dst → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  have bound := c.fit
  obtain ⟨t,k,run,cost,_,out,frame,regs⟩ := ram_write_array
    (w:=c.w) (dst:=dst) (count:=30) (value:=.read src (.reg 94))
    (fun x => (colors x).val) (by decide) order (by omega) (by omega)
    (by change (4 : Nat) ≤ 14; decide) (by
      intro x u cursor keep _
      have h : (Expr.reg 94).eval c.w u = some x.val := by
        simp [cursor,show x.val < 2^c.w by have := x.isLt; omega]
      exact eval_read h (by rw [keep src ne]; exact before x)
        (show (colors x).val < 2^c.w by have := (colors x).isLt; omega))
  exact ⟨t,k,run,cost,out,frame,regs⟩

end DFlat.Ram.Disk
