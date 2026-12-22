import RamBoardRun
import RamReserve

/-! Seed the output at a capacity computed from the number of records.
The original cell's endpoint and face-step tables remain available. -/
namespace DFlat.Ram.Board
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam
open Plane Tile Physical
variable {n e f w : Nat} {G : Rotation n e f} {B : Tile.Board G} {o : B.Ordering}
  {drop : J f → Nat} {s : State}

def seedRegs : Cmd :=
  .seq (.assign 701 (.reg 651))
    (.seq (.assign 702 (.reg 650))
      (.seq (.assign 703 (.op .add (.reg 651) (.op .mul (.const 5) (.reg 700))))
        (.seq (.assign 704 (.op .mul (.const 2) (.reg 703)))
          (.seq (.assign 705 (.const 0)) (.assign 706 (.op .mul (.const 2) (.reg 651)))))))

def seedCopy (src dst cnt lim : Nat) : Cmd :=
  .seq (.alloc dst (.reg lim)) (Reserve.copy src dst cnt)

def seed : Cmd := .seq seedRegs (.seq (seedCopy 636 36 651 703)
  (.seq (seedCopy 637 37 651 703) (.seq (seedCopy 639 221 706 704) (.alloc 640 (.reg 703)))))

structure Seeded (s t : State) (o : B.Ordering) (drop : J f → Nat) : Prop
    extends Initialized t o drop where
  oldEnds : ∀ a : Plane.Dart e,
    (t.arrs (if a.2 then 37 else 36))[a.1.val]? = some (G.tail a).val
  oldSteps : ∀ a : Plane.Dart e, (t.arrs 221)[idx a]? = some (idx (G.step a))
  unmarked : ∀ j < edgeCapacity e o.rings.length, (t.arrs 640)[j]? = some 0
  frame : ∀ a, a ≠ 36 → a ≠ 37 → a ≠ 221 → a ≠ 640 → t.arrs a = s.arrs a
  registers : ∀ r, r ≠ 94 → r < 701 ∨ 706 < r → t.regs r = s.regs r

private theorem seedRegs_exec (packed : PiecePacked s G) (rows : FaceRows s o drop)
    (width : WordFit w n e o.rings.length) :
    ∃ t, Exec w seedRegs s t 20 ∧ t.arrs = s.arrs ∧
      t.regs 701 = e ∧ t.regs 702 = n+1 ∧ t.regs 703 = edgeCapacity e o.rings.length ∧
      t.regs 704 = 2*edgeCapacity e o.rings.length ∧ t.regs 705 = 0 ∧ t.regs 706 = 2*e ∧
      ∀ r, r < 701 ∨ 706 < r → t.regs r = s.regs r := by
  let k := o.rings.length
  let cap := edgeCapacity e k
  have h : n+1+12*(e+k)+100 < 2^w := width
  have hc : cap = e+5*k := rfl
  let a := s.setReg 701 e
  let b := a.setReg 702 (n+1)
  let c := b.setReg 703 cap
  let d := c.setReg 704 (2*cap)
  let z := d.setReg 705 0
  let t := z.setReg 706 (2*e)
  have ed : (Expr.reg 651).eval w s = some e := by simp [packed.edges,show e < 2^w by omega]
  have no : (Expr.reg 650).eval w a = some (n+1) := by
    simp [a,packed.order,show n+1 < 2^w by omega]
  have br : (Expr.reg 700).eval w b = some k := by
    simp [b,a,rows.count,show k < 2^w by omega,k]
  have be : (Expr.reg 651).eval w b = some e := by
    simp [b,a,packed.edges,show e < 2^w by omega]
  have cr : (Expr.reg 703).eval w c = some cap := by simp [c,show cap < 2^w by omega]
  have ze : (Expr.reg 651).eval w z = some e := by
    simp [z,d,c,b,a,packed.edges,show e < 2^w by omega]
  have p : Exec w (.assign 701 (.reg 651)) s a 2 := .assign ed
  have q : Exec w (.assign 702 (.reg 650)) a b 2 := .assign no
  have rc : Exec w (.assign 703 (.op .add (.reg 651) (.op .mul (.const 5) (.reg 700)))) b c 6 := by
    refine .assign ?_
    have v := (eval_op (eval_const (s:=b) (show 5 < 2^w by omega)) br).trans
      (binop_mul (show 5*k < 2^w by omega))
    exact (eval_op be v).trans (binop_add (show e+5*k < 2^w by omega))
  have rd : Exec w (.assign 704 (.op .mul (.const 2) (.reg 703))) c d 4 :=
    .assign ((eval_op (eval_const (show 2 < 2^w by omega)) cr).trans (binop_mul (by omega)))
  have rz : Exec w (.assign 705 (.const 0)) d z 2 := exec_setc (by omega)
  have rt : Exec w (.assign 706 (.op .mul (.const 2) (.reg 651))) z t 4 :=
    .assign ((eval_op (eval_const (show 2 < 2^w by omega)) ze).trans (binop_mul (by omega)))
  refine ⟨t,p.seq (q.seq (rc.seq (rd.seq (rz.seq rt)))),rfl,?_,?_,?_,?_,?_,rfl,?_⟩ <;>
    try simp [t,z,d,c,b,a,cap,k]
  intro r out
  have no (j : Nat) (lo : 701 ≤ j) (hi : j ≤ 706) : r ≠ j :=
    out.elim (fun lt => (Nat.lt_of_lt_of_le lt lo).ne)
      (fun lt => (Nat.lt_of_le_of_lt hi lt).ne.symm)
  simp [t,z,d,c,b,a,no 701 (by decide) (by decide),no 702 (by decide) (by decide),
    no 703 (by decide) (by decide),no 704 (by decide) (by decide),
    no 705 (by decide) (by decide),no 706 (by decide) (by decide)]

private theorem seedCopy_exec {src dst cnt lim live room : Nat}
    (ne : src ≠ dst) (counter : cnt ≠ 94) (limit : s.regs lim = room) (count : s.regs cnt = live)
    (cap : live ≤ room) (fit : room < 2^w) (wide : 1 < 2^w)
    (readable : Reserve.Readable w live (s.arrs src)) :
    ∃ t time, Exec w (seedCopy src dst cnt lim) s t time ∧ time ≤ room+28*live+13 ∧
      (t.arrs dst).length = room ∧ (∀ i < live, (t.arrs dst)[i]? = (s.arrs src)[i]?) ∧
      (∀ a, a ≠ dst → t.arrs a = s.arrs a) ∧ ∀ r, r ≠ 94 → t.regs r = s.regs r := by
  let u := s.setArr dst (List.replicate room 0)
  have alloc : Exec w (.alloc dst (.reg lim)) s u (1+room) :=
    .alloc (by simp [limit,fit])
  obtain ⟨t,tm,run,work,frame,fill⟩ := Reserve.copy_spec (s:=u) ne counter count wide
    (cap.trans_lt fit) (by simpa [u,ne] using readable) (by simpa [u])
  exact ⟨t,_,alloc.seq run,by omega,by simpa [u] using frame.2.1,
    fun i h => by simpa [u,ne] using fill i h,fun a ha => by simpa [u,ha] using frame.1 a ha,
    frame.2.2⟩

theorem seed_exec (packed : PiecePacked s G) (rows : FaceRows s o drop)
    (width : WordFit w n e o.rings.length) :
    ∃ t time, Exec w seed s t time ∧ time ≤ 400*(e+o.rings.length+1) ∧ Seeded s t o drop := by
  let k := o.rings.length
  let cap := edgeCapacity e k
  have hcap : cap = e+5*k := rfl
  have hwide : n+1+12*(e+k)+100 < 2^w := width
  have space : edgeCapacity e o.rings.length = e+5*k := rfl
  have kEq : k = o.rings.length := rfl
  have wide : 1 < 2^w := by omega
  obtain ⟨a,boot,same,ae,av,ac,ad,az,aa,regs⟩ := seedRegs_exec packed rows width
  have readable (b : Bool) : Reserve.Readable w e (a.arrs (if b then 637 else 636)) := by
    intro i hi
    let z : Plane.Dart e := (⟨i,hi⟩,b)
    rw [same]
    exact ⟨_,packed.ends z,by have := (G.tail z).isLt; omega⟩
  have readSteps : Reserve.Readable w (2*e) (a.arrs 639) := by
    intro i hi
    let d := Primary.decode (⟨i,hi⟩ : Fin (2*e))
    have word := packed.steps d
    rw [same,← (show idx d = i from Primary.idx_decode ⟨i,hi⟩)]
    exact ⟨_,word,(Physical.Add.bound _).trans (by omega)⟩
  have order : a.regs 651 = e := (regs _ (.inl (by decide))).trans packed.edges
  obtain ⟨b,l,copy₀,t₀,cap₀,ends₀,arrays₀,regs₀⟩ := seedCopy_exec (s:=a) (src:=636)
    (dst:=36) (cnt:=651) (lim:=703) (by decide) (by decide) ac order
    (by rw [space]; omega) (by rw [space]; omega) wide (readable false)
  obtain ⟨c,m,copy₁,t₁,cap₁,ends₁,arrays₁,regs₁⟩ := seedCopy_exec (s:=b) (src:=637)
    (dst:=37) (cnt:=651) (lim:=703) (by decide) (by decide)
    ((regs₀ _ (by decide)).trans ac) ((regs₀ _ (by decide)).trans order)
    (by rw [space]; omega) (by rw [space]; omega) wide (by rw [arrays₀ 637 (by decide)]; exact readable true)
  obtain ⟨d,h,copy₂,t₂,cap₂,steps,arrays₂,regs₂⟩ := seedCopy_exec (s:=c) (src:=639)
    (dst:=221) (cnt:=706) (lim:=704) (by decide) (by decide)
    ((regs₁ _ (by decide)).trans ((regs₀ _ (by decide)).trans ad))
    ((regs₁ _ (by decide)).trans ((regs₀ _ (by decide)).trans aa))
    (by rw [space]; omega) (by rw [space]; omega) wide
    (by rw [arrays₁ 639 (by decide),arrays₀ 639 (by decide)]; exact readSteps)
  let t := d.setArr 640 (List.replicate cap 0)
  have chainReg (r : Reg) (no : r ≠ 94) : t.regs r = a.regs r :=
    (regs₂ r no).trans ((regs₁ r no).trans (regs₀ r no))
  have alloc : Exec w (.alloc 640 (.reg 703)) d t (1+cap) :=
    .alloc (by simp [show d.regs 703 = cap from (chainReg _ (by decide)).trans ac,show cap < 2^w by omega])
  have frame (a' : Arr) (n₀ : a' ≠ 36) (n₁ : a' ≠ 37) (n₂ : a' ≠ 221) (n₃ : a' ≠ 640) :
      t.arrs a' = s.arrs a' := by simp [t,n₃,arrays₂ _ n₂,arrays₁ _ n₁,arrays₀ _ n₀,same]
  have registers (r : Reg) (non : r ≠ 94) (outside : r < 701 ∨ 706 < r) :
      t.regs r = s.regs r := (chainReg _ non).trans (regs _ outside)
  refine ⟨t,_,boot.seq (copy₀.seq (copy₁.seq (copy₂.seq alloc))),?_,?_⟩
  · rw [space] at t₀ t₁ t₂
    rw [← kEq]
    omega
  refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,rows.dropValid⟩,
    (chainReg _ (by decide)).trans az,(chainReg _ (by decide)).trans ae,
    (chainReg _ (by decide)).trans av,?_,?_⟩,?_,?_,?_,frame,registers⟩
  · rw [registers _ (by decide) (.inl (by decide))]; exact packed.order
  · rw [registers _ (by decide) (.inl (by decide))]; exact packed.edges
  · intro z
    rcases z with ⟨i,_|_⟩
    · change (t.arrs 636)[i.val]? = some (G.tail (i,false)).val
      rw [frame 636 (by decide) (by decide) (by decide) (by decide)]
      exact packed.ends (i,false)
    · change (t.arrs 637)[i.val]? = some (G.tail (i,true)).val
      rw [frame 637 (by decide) (by decide) (by decide) (by decide)]
      exact packed.ends (i,true)
  · intro z
    rw [frame 639 (by decide) (by decide) (by decide) (by decide)]
    exact packed.steps z
  · rw [registers _ (by decide) (.inl (by decide))]; exact rows.count
  · intro i; rw [frame 700 (by decide) (by decide) (by decide) (by decide)]; exact rows.kind i
  · intro i; rw [frame 700 (by decide) (by decide) (by decide) (by decide)]; exact rows.first i
  · intro i; rw [frame 700 (by decide) (by decide) (by decide) (by decide)]; exact rows.dropAt i
  · rintro _ (rfl|rfl|rfl)
    · simpa [t,arrays₂ 36 (by decide),arrays₁ 36 (by decide)] using cap₀
    · simpa [t,arrays₂ 37 (by decide)] using cap₁
    · change (List.replicate cap (0 : Nat)).length = cap
      simp
  · simpa [t] using cap₂
  · rintro ⟨i,_|_⟩
    · change (t.arrs 36)[i.val]? = some (G.tail (i,false)).val
      rw [show t.arrs 36 = b.arrs 36 by simp [t,arrays₂ 36 (by decide),arrays₁ 36 (by decide)],
        ends₀ _ i.isLt,same]
      exact packed.ends (i,false)
    · change (t.arrs 37)[i.val]? = some (G.tail (i,true)).val
      rw [show t.arrs 37 = c.arrs 37 by simp [t,arrays₂ 37 (by decide)],ends₁ _ i.isLt,
        arrays₀ 637 (by decide),same]
      exact packed.ends (i,true)
  · intro z
    rw [show t.arrs 221 = d.arrs 221 by simp [t],steps _ (Physical.Add.bound z),
      arrays₁ 639 (by decide),arrays₀ 639 (by decide),same]
    exact packed.steps z
  · intro i hi; simp [t,show i < cap from hi]

end DFlat.Ram.Board
