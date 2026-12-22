import RamBoardChild

/-! Pull back each quotient coloring to the original vertices of the
cell. The compact vertex map is read once per output word. -/

namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane

private def paletteAddress (j : Nat) : Expr :=
  .op .add (.op .mul (.const j) (.reg 650)) (.reg 94)

private def pullOne (j : Nat) : Cmd :=
  Parts.transfer (.reg 650) (paletteAddress j) (.read (720+j) (.read 708 (.reg 94))) 695

private def pullSlots : Nat → Cmd
  | 0 => .skip
  | j+1 => .seq (pullSlots j) (.ite (.op .lt (.const j) (.reg 695)) (pullOne j) .skip)

def boardPull : Cmd :=
  .seq (.alloc 695 (.op .mul (.reg 695) (.reg 650))) (pullSlots 7)

private theorem ram_pull_one {N M c w : Nat} {s : State} (j : Fin c)
    (key : Fin N → Fin M) (color : Fin M → Fin 4)
    (part : s.regs 650 = N) (len : (s.arrs 695).length = c*N) (count : c ≤ 7)
    (names : ∀ i, (s.arrs 708)[i.val]? = some (key i).val)
    (source : ∀ i, (s.arrs (720+j.val))[i.val]? = some (color i).val)
    (fit : 8*N+M+20 < 2^w) :
    ∃ t time, Exec w (pullOne j.val) s t time ∧ time ≤ 28*N+12 ∧
      Parts.Frame 695 s t ∧ (∀ i : Fin N, (t.arrs 695)[j.val*N+i.val]? = some (color (key i)).val) ∧
      ∀ i, (∀ x : Fin N, j.val*N+x.val ≠ i) → (t.arrs 695)[i]? = (s.arrs 695)[i]? := by
  have total : c*N ≤ 7*N := Nat.mul_le_mul_right _ count
  have room (i : Fin N) : j.val*N+i.val < c*N := by
    have less : j.val*N+N ≤ c*N := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ j.isLt
    have := i.isLt
    omega
  have srcNe : 720+j.val ≠ 695 := by omega
  have width : N < 2^w := by omega
  have args (i : Fin N) (u : State) (forU : Parts.Frame 695 s u) (atI : u.regs 94 = i.val) :
      (paletteAddress j.val).eval w u = some (j.val*N+i.val) ∧
        (Expr.read (720+j.val) (.read 708 (.reg 94))).eval w u = some (color (key i)).val := by
    have idx : (Expr.reg 94).eval w u = some i.val := by simp [atI,i.isLt.trans width]
    have size : (Expr.reg 650).eval w u = some N := by simp [forU.2.2 650 (by decide),part,width]
    have atSlot : (Expr.const j.val).eval w u = some j.val := eval_const
      ((j.isLt.trans_le count).trans (by omega))
    have offset : (Expr.op .mul (.const j.val) (.reg 650)).eval w u = some (j.val*N) :=
      (eval_op atSlot size).trans (binop_mul (by
        have lower := Nat.mul_le_mul_right N (j.isLt.le)
        omega))
    have name := eval_read (a := 708) idx (by rw [forU.1 708 (by decide)]; exact names i)
      ((key i).isLt.trans (by omega))
    exact ⟨(eval_op offset idx).trans (binop_add ((room i).trans (by omega))),
      eval_read name (by rw [forU.1 _ srcNe]; exact source (key i)) ((color (key i)).isLt.trans (by omega))⟩
  exact Parts.transfer_spec (a := s) (target := 695) (count := .reg 650)
    (index := paletteAddress j.val) (value := .read (720+j.val) (.read 708 (.reg 94)))
    (fun i => j.val*N+i.val) (fun i => (color (key i)).val) width (by omega)
    (fun i => len.symm ▸ room i) (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
    (by decide) (by change (9 : Nat) ≤ 14; decide)
    (fun u f => by simp [f.2.2 650 (by decide),part,width]) args

private theorem frame_trans {a b c : State} (left : Parts.Frame 695 a b)
    (right : Parts.Frame 695 b c) : Parts.Frame 695 a c :=
  ⟨fun i h => (right.1 i h).trans (left.1 i h),right.2.1.trans left.2.1,
    fun r h => (right.2.2 r h).trans (left.2.2 r h)⟩

theorem ram_board_pull {N M c w : Nat} {s : State}
    (key : Fin N → Fin M) (paint : Fin c → Fin M → Fin 4)
    (part : s.regs 650 = N) (countReg : s.regs 695 = c) (count : c ≤ 7)
    (names : ∀ i, (s.arrs 708)[i.val]? = some (key i).val)
    (source : ∀ j : Fin c, ∀ i, (s.arrs (720+j.val))[i.val]? = some (paint j i).val)
    (fit : 8*N+M+20 < 2^w) :
    ∃ t time, Exec w boardPull s t time ∧ time ≤ 220*(N+1) ∧
      (t.arrs 695).length = c*N ∧
      (∀ (j : Fin c) (i : Fin N), (t.arrs 695)[j.val*N+i.val]? = some (paint j (key i)).val) ∧
      (∀ a, a ≠ 695 → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  let a := s.setArr 695 (List.replicate (c*N) 0)
  have width : N < 2^w := by omega
  have countFit : c < 2^w := by omega
  have total : c*N ≤ 7*N := Nat.mul_le_mul_right _ count
  have size : (Expr.op .mul (.reg 695) (.reg 650)).eval w s = some (c*N) :=
    (eval_op (show (Expr.reg 695).eval w s = some c by simp [countReg,countFit])
      (show (Expr.reg 650).eval w s = some N by simp [part,width])).trans (binop_mul (by omega))
  have init : Exec w (.alloc 695 (.op .mul (.reg 695) (.reg 650))) s a (3+c*N) := .alloc size
  have aLen : (a.arrs 695).length = c*N := by simp [a]
  have loop (q : Nat) (few : q ≤ 7) :
      ∃ t k, Exec w (pullSlots q) a t k ∧ k ≤ 1+q*(28*N+16) ∧
        Parts.Frame 695 a t ∧
        ∀ j : Fin c, j.val < q → ∀ i : Fin N,
          (t.arrs 695)[j.val*N+i.val]? = some (paint j (key i)).val := by
    induction q with
    | zero =>
      exact ⟨a,1,.skip _,by simp,⟨fun _ _ => rfl,rfl,fun _ _ => rfl⟩,fun j impossible _ => by omega⟩
    | succ q ih =>
      obtain ⟨u,ku,run,cost,frame,cells⟩ := ih (by omega)
      have expr : (Expr.op .lt (.const q) (.reg 695)).eval w u =
          some (if q < c then 1 else 0) :=
        (eval_op (eval_const (show q < 2^w by omega))
          (show (Expr.reg 695).eval w u = some c by simp [frame.2.2 695 (by decide),a,countReg,countFit])).trans
          (binop_lt (by omega))
      by_cases live : q < c
      · let j : Fin c := ⟨q,live⟩
        obtain ⟨t,kt,go,fee,frameT,owned,other⟩ := ram_pull_one (w := w) j key (paint j)
          (by simpa [a] using (frame.2.2 650 (by decide)).trans part)
          (frame.2.1.trans aLen) count
          (fun x => by rw [frame.1 708 (by decide),State.setArr_arrs_ne _ _ (by decide : 708 ≠ 695)]; exact names x)
          (fun x => by
            have different : 720+j.val ≠ 695 := by omega
            rw [frame.1 _ different,State.setArr_arrs_ne _ _ different]
            exact source j x) fit
        have step : Exec w (.ite (.op .lt (.const q) (.reg 695)) (pullOne q) .skip) u t (3+kt) :=
          .ite_true (by simpa [live] using expr) (by decide) go
        refine ⟨t,ku+(3+kt),run.seq step,?_,frame_trans frame frameT,?_⟩
        · rw [Nat.succ_mul]; omega
        · intro l hl i
          by_cases same : l = j
          · subst l; exact owned i
          · have diff : l.val ≠ q := fun e => same (Fin.ext e)
            have prior : l.val < q := by omega
            rw [other _ (fun x => ?_)]
            · exact cells l prior i
            have upper := Nat.mul_le_mul_right N (show l.val+1 ≤ q by omega)
            rw [Nat.succ_mul] at upper
            have iBound := i.isLt
            change q*N+x.val ≠ l.val*N+i.val
            omega
      · have step : Exec w (.ite (.op .lt (.const q) (.reg 695)) (pullOne q) .skip) u u 4 :=
          .ite_false (by simpa [live] using expr) (.skip _)
        refine ⟨u,ku+4,run.seq step,?_,frame,fun j _ i => cells j (by have := j.isLt; omega) i⟩
        rw [Nat.succ_mul]; omega
  obtain ⟨t,k,run,fee,frame,cells⟩ := loop 7 (by decide)
  refine ⟨t,_,init.seq run,by omega,frame.2.1.trans aLen,
    fun j i => cells j (j.isLt.trans_le count) i,?_,frame.2.2⟩
  exact fun j ne => (frame.1 j ne).trans (State.setArr_arrs_ne _ _ ne)

end DFlat.Ram.Board
