import RamUnpackPackets
import RamUnpackFormat

/-! Decode the four decimal digits and write the fixed row header. The
ring length is compiled from the fixed descriptor book. -/

namespace DFlat.Ram.Unpack
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local DFlat.Ram.Probe

variable {w d n : ℕ} {s : State}

private def digit (d : Arr) (j : ℕ) : Expr := .read d (.op .add (.reg 491) (.const j))
private def scale (d : Arr) (j k : ℕ) : Expr := .op .mul (.const k) (digit d j)
private def decimal (d : Arr) : Expr :=
  .op .add (scale d 1 1000) (.op .add (scale d 3 100) (.op .add (scale d 5 10) (digit d 7)))

def readId (d : Arr) : Cmd := .assign 493 (decimal d)

theorem drop_id (B : Book) (p : MatchAt n) :
    (packet (encodeAt B p)).drop 8 = packet (record (B p.1).g p.2) := rfl

theorem read_id (B : Book) (p : MatchAt n) (rest : List ℕ)
    (data : (s.arrs d).drop (s.regs 491) = packet (encodeAt B p) ++ rest)
    (fit : s.regs 491+8 < 2^w) (large : 8202 < 2^w) :
    Exec w (readId d) s (s.setReg 493 p.1.val) 26 := by
  let a := p.1.val/10/10/10
  let b := p.1.val/10/10%10
  let c := p.1.val/10%10
  let e := p.1.val%10
  have value : 1000*a+100*b+10*c+e = p.1.val := by dsimp [a,b,c,e]; omega
  have pFit : p.1.val < 2^w := p.1.isLt.trans large
  have read (j x : ℕ) (h : j < 8) (word : (packet (encodeAt B p))[j]? = some x)
      (xFit : x < 2^w) : (digit d j).eval w s = some x := by
    have room : j < (packet (encodeAt B p)).length := by
      rw [Mask.packet_size, encodeAt, List.length_append, tag_size]
      omega
    exact eval_read ((eval_op (eval_reg (show s.regs 491 < 2^w by omega))
      (eval_const (show j < 2^w by omega))).trans (binop_add (by omega)))
        ((drop_word data j room).trans word) xFit
  have d₁ := read 1 a (by decide) rfl (by omega)
  have d₂ := read 3 b (by decide) rfl (by omega)
  have d₃ := read 5 c (by decide) rfl (by omega)
  have d₄ := read 7 e (by decide) rfl (by omega)
  have a₁ := (eval_op (bop := .mul) (eval_const (show 1000 < 2^w by omega)) d₁).trans
    (checkWord_of_lt (show 1000*a < 2^w by omega))
  have b₁ := (eval_op (bop := .mul) (eval_const (show 100 < 2^w by omega)) d₂).trans
    (checkWord_of_lt (show 100*b < 2^w by omega))
  have c₁ := (eval_op (bop := .mul) (eval_const (show 10 < 2^w by omega)) d₃).trans
    (checkWord_of_lt (show 10*c < 2^w by omega))
  have right := (eval_op (bop := .add) c₁ d₄).trans (binop_add (show 10*c+e < 2^w by omega))
  have middle := (eval_op (bop := .add) b₁ right).trans
    (binop_add (show 100*b+(10*c+e) < 2^w by omega))
  have total := (eval_op (bop := .add) a₁ middle).trans
    (binop_add (show 1000*a+(100*b+(10*c+e)) < 2^w by omega))
  have eq : 1000*a+(100*b+(10*c+e)) = p.1.val := by omega
  rw [eq] at total
  exact Exec.assign total

private structure RingView where
  s : State
  w : ℕ
  id : Fin 8202
  code : s.regs 493 = id.val
  fit : 8202 < 2^w

private def ringModel : Model RingView := ⟨RingView.s,RingView.w,fun i => by have := i.fit; omega⟩

theorem ring_program (B : Book) (small : ∀ i, Structure.Size (B i).g) :
    ∃ prog C, ∀ (s : State) (w : ℕ) (id : Fin 8202), s.regs 493 = id.val → 8202 < 2^w →
      ∃ time, Exec w prog s (s.setReg 494 (B id).g.ring) time ∧ time ≤ C := by
  have read : Word ringModel (fun _ => True) (fun i => i.id.val) :=
    .leaf (.reg 493) fun i _ => by
      change (Expr.reg 493).eval i.w i.s = _
      simp [i.code, i.id.isLt.trans i.fit]
  let ring (k : ℕ) := if h : k < 8202 then (B ⟨k,h⟩).g.ring else 0
  have bounded := read.finite (k := 8201) (fun i _ => Nat.le_of_lt_succ i.id.isLt)
    (fun i _ => (by decide : 8201 < 8202).trans i.fit)
  have fixed : Fixed ringModel (fun _ => True) (fun i => (B i.id).g.ring) :=
    (bounded.map ring).congr fun i _ => by simp [ring, i.id.isLt]
  have words : Word ringModel (fun _ => True) (fun i => (B i.id).g.ring) := by
    apply fixed.word
    intro i _
    have bound := (small i.id).2
    have big := i.fit
    change (B i.id).g.ring < 2^i.w
    omega
  obtain ⟨prog,C,run⟩ := words.store 494
  refine ⟨prog,C,fun s w id code fit => ?_⟩
  obtain ⟨_,time,exec,cost,rfl⟩ := run ⟨s,w,id,code,fit⟩ trivial
  exact ⟨time,exec,cost⟩

def writeHeader : Cmd :=
  .seq (.assign 492 (.op .mul (.const 40) (.reg 490)))
    (.seq (.write 403 (.reg 492) (.reg 493))
      (.seq (.write 403 (.op .add (.reg 492) (.const 1)) (.reg 494))
        (.assign 492 (.op .add (.reg 492) (.const 2)))))

def headerState (s : State) (i id ring : ℕ) : State :=
  ((s.writeArr 403 (40*i) id).writeArr 403 (40*i+1) ring).setReg 492 (40*i+2)

theorem write_header {i id ring : ℕ} (index : s.regs 490 = i)
    (idAt : s.regs 493 = id) (ringAt : s.regs 494 = ring)
    (room : 40*i+40 ≤ (s.arrs 403).length)
    (fit : 40*i+40+id+ring < 2^w) :
    Exec w writeHeader s (headerState s i id ring) 16 := by
  have ix : (Expr.reg 490).eval w s = some i := by simp [index,show i < 2^w by omega]
  have calcBase := (eval_op (bop := .mul) (eval_const (show 40 < 2^w by omega)) ix).trans
    (checkWord_of_lt (show 40*i < 2^w by omega))
  let a := s.setReg 492 (40*i)
  have base : (Expr.reg 492).eval w a = some (40*i) := by simp [a,show 40*i < 2^w by omega]
  have readId : (Expr.reg 493).eval w a = some id := by simp [a,idAt,show id < 2^w by omega]
  let b := a.writeArr 403 (40*i) id
  have first : Exec w (.write 403 (.reg 492) (.reg 493)) a b 3 :=
    .write base readId (by change 40*i < (s.arrs 403).length; omega)
  have atB : (Expr.reg 492).eval w b = some (40*i) := base
  have next := (eval_op (bop := .add) atB (eval_const (show 1 < 2^w by omega))).trans
    (binop_add (show 40*i+1 < 2^w by omega))
  have readRing : (Expr.reg 494).eval w b = some ring :=
    by simp [b,a,ringAt,show ring < 2^w by omega]
  let c := b.writeArr 403 (40*i+1) ring
  have second : Exec w (.write 403 (.op .add (.reg 492) (.const 1)) (.reg 494)) b c 5 :=
    .write next readRing (by simp [b,a]; omega)
  have atC : (Expr.reg 492).eval w c = some (40*i) := base
  have finish := (eval_op (bop := .add) atC (eval_const (show 2 < 2^w by omega))).trans
    (binop_add (show 40*i+2 < 2^w by omega))
  have eq : c.setReg 492 (40*i+2) = headerState s i id ring := by
    ext r j <;> simp [headerState,c,b,a,State.writeArr,State.setArr,State.setReg,Function.update_apply]
  rw [← eq]
  exact (Exec.assign calcBase).seq (first.seq (second.seq (Exec.assign finish)))

end DFlat.Ram.Unpack
