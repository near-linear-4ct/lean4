import RamBoardOutput
import RamWriteArray

/-! Fill all incident ring faces of a local cell in linear time. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f w : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} {s : State} (F : B.OrderedFilling o)

def flippedWord : Expr :=
  .op .sub (.op .add (.reg 94) (.const 1))
    (.op .mul (.const 2) (.op .mod (.reg 94) (.const 2)))

def publish : Cmd := .seq (.assign 30 (.reg 702))
  (.seq (.assign 37 (.reg 701))
    (.seq (.assign 707 (.op .mul (.const 2) (.reg 701)))
      (writeArray 707 220 (.read 221 flippedWord))))

def program : Cmd := .seq seed (.seq runFaces publish)

def linearConstant : Nat := 1000+fee (List.finRange 5)

private theorem flipped_eval {m : Nat} (a : Plane.Dart m) (cur : s.regs 94 = idx a)
    (width : 2*m+2 < 2^w) : flippedWord.eval w s = some (idx (rev a)) := by
  have cap := Physical.Add.bound a
  have revCap := Physical.Add.bound (rev a)
  have bit := Physical.Add.tailBit a
  have bitSmall := Bool.toNat_le a.2
  have read : (Expr.reg 94).eval w s = some (idx a) := by
    simp [cur,show idx a < 2^w by omega]
  have one := eval_const (s:=s) (show 1 < 2^w by omega)
  have two := eval_const (s:=s) (show 2 < 2^w by omega)
  have sum := (eval_op read one).trans (binop_add (show idx a+1 < 2^w by omega))
  have parity := (eval_op read two).trans
    (show BinOp.eval w .mod (idx a) 2 = some a.2.toNat by
      simp [BinOp.eval,BinOp.raw,bit,show a.2.toNat < 2^w by omega])
  have twice := (eval_op two parity).trans (binop_mul (show 2*a.2.toNat < 2^w by omega))
  have eq : idx a+1-2*a.2.toNat = idx (rev a) := by
    rcases a with ⟨i,_|_⟩ <;> simp [idx,rev]
  have diff : BinOp.eval w .sub (idx a+1) (2*a.2.toNat) = some (idx (rev a)) := by
    simp [BinOp.eval,BinOp.raw,eq,show idx (rev a) < 2^w by omega]
  exact (eval_op sum twice).trans diff

private theorem publish_exec (eCount : s.regs 701 = B.edges.length)
    (vCount : s.regs 702 = B.vertices.length-1+1)
    (steps : ∀ d : Plane.Dart B.edges.length,
      (s.arrs 221)[idx d]? = some (idx (F.result.step d)))
    (eFit : 2*B.edges.length+2 < 2^w) (vFit : B.vertices.length-1+1 < 2^w) :
    ∃ t time, Exec w publish s t time ∧ time ≤ 60*B.edges.length+38 ∧ Arrays t F.result ∧
      t.regs 30 = B.vertices.length-1+1 ∧ t.regs 37 = B.edges.length ∧
      (∀ a, a ≠ 220 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 30 → r ≠ 37 → r ≠ 94 → r ≠ 707 → t.regs r = s.regs r := by
  let a := s.setReg 30 (B.vertices.length-1+1)
  let b := a.setReg 37 B.edges.length
  let c := b.setReg 707 (2*B.edges.length)
  have p : Exec w (.assign 30 (.reg 702)) s a 2 := .assign (by simp [vCount,vFit])
  have q : Exec w (.assign 37 (.reg 701)) a b 2 :=
    .assign (by simp [a,eCount,show B.edges.length < 2^w by omega])
  have r : Exec w (.assign 707 (.op .mul (.const 2) (.reg 701))) b c 4 := by
    refine .assign ((eval_op (eval_const (show 2 < 2^w by omega)) ?_).trans (binop_mul (by omega)))
    simp [a,b,eCount,show B.edges.length < 2^w by omega]
  let words (i : Fin (2*B.edges.length)) := idx (F.result.step (rev (Primary.decode i)))
  obtain ⟨t,tm,run,cost,_,filled,arr,regs⟩ := ram_write_array
    (w:=w) (s:=c) (count:=707) (dst:=220) (value:=.read 221 flippedWord)
    words (by decide) rfl (by omega) (by omega) (by decide) (by
      intro i u cur frame _
      let d := Primary.decode i
      have rd := flipped_eval (s:=u) d (cur.trans (Primary.idx_decode i).symm) eFit
      exact eval_read rd (by rw [frame 221 (by decide)]; exact steps (rev d))
        ((Physical.Add.bound _).trans (by omega)))
  refine ⟨t,8+tm,?_,by omega,?_,?_,?_,arr,?_⟩
  · unfold publish
    rw [show 8 + tm = 2+(2+(4+tm)) by omega]
    exact p.seq (q.seq (r.seq run))
  · intro d
    have byIdx := filled (Primary.number d)
    rw [show words (Primary.number d) = idx (F.result.step (rev d)) by simp [words]] at byIdx
    exact ⟨byIdx,by rw [arr 221 (by decide)]; exact steps d⟩
  · rw [regs _ (by decide)]; rfl
  · rw [regs _ (by decide)]; rfl
  · intro j x y z k
    simp [regs _ z,c,b,a,x,y,k]

theorem ram_board (packed : PiecePacked s G) (rows : FaceRows s o drop)
    (width : WordFit w n e o.rings.length) :
    ∃ t time, Exec w program s t time ∧ time ≤ linearConstant*(e+o.rings.length+1) ∧
      t.regs 30 = B.vertices.length-1+1 ∧ Endpoints t F.result ∧ Arrays t F.result ∧
      (∀ a : Fin B.edges.length, (t.arrs 640)[a.val]? = some (kill (drop:=drop) F a).toNat) ∧
      (∀ a, a ≠ 36 → a ≠ 37 → a ≠ 220 → a ≠ 221 → a ≠ 640 → t.arrs a = s.arrs a) ∧
      ∀ r, r ≠ 30 → r ≠ 37 → r ≠ 94 → r < 701 ∨ 707 < r → t.regs r = s.regs r := by
  obtain ⟨a,x,init,initTime,seeded⟩ := seed_exec packed rows width
  obtain ⟨b,y,run,runTime,ba,edgeCount,vertexCount,regs⟩ := runFaces_exec seeded.toInitialized width
  obtain ⟨ends,steps,mask⟩ := final_tables F seeded
  have stepB (d) : (b.arrs 221)[idx d]? = some (idx (F.result.step d)) := by rw [ba]; exact steps d
  have sizeE : B.edges.length ≤ e+5*o.rings.length := by
    rw [← B.edgeBase_end (o:=o)]
    exact B.edge_size _
  have sizeV : B.vertices.length-1+1 ≤ n+1+o.rings.length := by
    rw [← B.vertexBase_end (o:=o)]
    exact B.vertex_size _
  have fitE : 2*B.edges.length+2 < 2^w := by unfold WordFit at width; omega
  have fitV : B.vertices.length-1+1 < 2^w := by unfold WordFit at width; omega
  obtain ⟨t,z,emit,publishTime,tables,countV,countE,keep,keepR⟩ :=
    publish_exec F edgeCount vertexCount stepB fitE fitV
  refine ⟨t,_,init.seq (run.seq emit),?_,countV,⟨countE,?_⟩,tables,?_,?_,?_⟩
  · unfold linearConstant
    simp only [Nat.add_mul] at *
    have bound := Nat.le_mul_of_pos_right (fee (List.finRange 5))
      (show 0 < e+o.rings.length+1 by omega)
    have small := Nat.mul_le_mul_left (fee (List.finRange 5))
      (show o.rings.length ≤ e+o.rings.length+1 by omega)
    omega
  · intro d
    rw [keep _ (by cases d.2 <;> decide),ba]
    exact ends d
  · intro d; rw [keep _ (by decide),ba]; exact mask d
  · intro j a0 a1 a2 a3 a4
    rw [keep j a2,ba,edits_frame _ _ _ ?_]
    · exact seeded.frame j a0 a1 a3 a4
    · intro edit mem clash
      rcases entered_targets edit mem with h|h|h|h
      · exact a3 (clash.trans h)
      · exact a0 (clash.trans h)
      · exact a1 (clash.trans h)
      · exact a4 (clash.trans h)
  · intro r a0 a1 a2 out
    have ne (j : Nat) (lo : 701 ≤ j) (hi : j ≤ 707) : r ≠ j :=
      out.elim (fun lt => (Nat.lt_of_lt_of_le lt lo).ne)
        (fun lt => (Nat.lt_of_le_of_lt hi lt).ne.symm)
    exact (keepR r a0 a1 a2 (ne _ (by decide) (by decide))).trans
      ((regs r (ne _ (by decide) (by decide)) (ne _ (by decide) (by decide)) (ne _ (by decide) (by decide))).trans
        (seeded.registers r a2 (out.imp id (fun h => Nat.lt_trans (by decide) h))))

#print axioms ram_board
end DFlat.Ram.Board
