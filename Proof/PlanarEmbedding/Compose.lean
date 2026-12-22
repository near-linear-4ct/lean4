module

public import Subroutine

/-! Uniform composition. The connected algorithm may use arbitrary
scratch storage and alter its input. The parent copies exactly the
selected component's CSR words, then scatters its colors into their
original positions. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

variable {n : ℕ} {G : SimpleGraph (Fin n)} {R : Fin n → Fin n}
  {r : Rows n} {w C c : ℕ} {a t : State} {P : Cmd}

theorem budget_sum (R : Fin n → Fin n) :
    (∑ b, fourColoringTimeScale (size R b)) ≤ 2 * fourColoringTimeScale n := by
  have total := base_total R
  rw [base,sum_all] at total
  have le (b : Fin n) : fourColoringTimeScale (size R b) ≤
      (size R b+1)*(Nat.log 2 (n+2)+1) := by
    unfold fourColoringTimeScale
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right
      (show size R b ≤ n from count_bound R n b) 2)) _
  apply Nat.le_trans (Finset.sum_le_sum (fun i _ => le i))
  rw [← Finset.sum_mul,Finset.sum_add_distrib,total]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  unfold fourColoringTimeScale
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem budget_ge (n : ℕ) : n+1 ≤ fourColoringTimeScale n := by
  rw [fourColoringTimeScale,Nat.mul_succ];omega

theorem fee_bound (R : Fin n → Fin n) (r : Rows n) :
    (∑ b, (29*(block R r b).length + 28*size R b + C * fourColoringTimeScale (size R b) + 33)) ≤
      29*(4*n+(entries r).length)+61*n + (2*C)*fourColoringTimeScale n := by
  have total := base_total R
  rw [base,sum_all] at total
  have data := start_bound R r (Nat.le_refl _)
  rw [start,sum_all] at data
  have cost := Nat.mul_le_mul_left C (budget_sum R)
  rw [← Nat.mul_assoc,Nat.mul_comm C 2] at cost
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,total,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  omega

theorem each_output (lab : Labels G R a) {A : List ℕ} (len : A.length = n)
    (doneParts : Each G R n A) : IsFourColoringOutput G A := by
  classical
  have f (v : Fin n) : ∃ color : Fin 4, A[v.val]? = some color.val := by
    obtain ⟨g,e⟩ := doneParts _ (R v).isLt (block_active R v)
    exact ⟨_,by simpa only [vertex_index] using e ⟨index R v,local_lt R v⟩⟩
  choose paint eq using f
  have proper (u v : Fin n) (e : G.Adj u v) : paint u ≠ paint v := by
    let b := R u
    have same : R v = b := (lab.component _ _).mpr e.reachable.symm
    have lift (x) (hx : R x = b) : ∃ i, vertex R b i = x := by
      rw [← hx]
      exact ⟨_,vertex_index R x⟩
    obtain ⟨i,hi⟩ := lift u rfl
    obtain ⟨j,hj⟩ := lift v same
    obtain ⟨g,m⟩ := doneParts _ b.isLt (block_active R u)
    have a : paint u = g i := Fin.ext (Option.some.inj ((eq u).symm.trans (by rw [← hi];exact m i)))
    have d : paint v = g j := Fin.ext (Option.some.inj ((eq v).symm.trans (by rw [← hj];exact m j)))
    rw [a,d]
    apply g.valid
    change G.Adj (vertex R b i) (vertex R b j)
    rwa [hi,hj]
  refine ⟨paint,?_,proper⟩
  apply List.ext_getElem (by simp [len])
  intro i h _
  have hi : i < n := by omega
  rw [List.getElem_ofFn]
  exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (eq ⟨i,hi⟩))

def joinProgram (P : Cmd) :=
  Cmd.seq (.alloc outArr header)
    (.seq (.assign 90 (.const 0)) (forUp 90 header (paintPart P)))

theorem join_spec (solve : Solves P C c) (plane : Planar G) (d : Data G R r a)
    (room : Room w r) (hw : wordSize 2 n ≤ w) (hc : wordSize c n ≤ w) :
    ∃ t k, Exec w (joinProgram P) a t k ∧
      k ≤ 29*(4*n+(entries r).length)+70*n + (2*C)*fourColoringTimeScale n+8 ∧
      IsFourColoringOutput G (t.arrs outArr) := by
  have := room.large
  let I := fun i (z : State) => Core a z ∧ z.regs 90 = i ∧ (z.arrs outArr).length = n ∧
    Each G R i (z.arrs outArr)
  let amount := fun b : Fin n => 29*(block R r b).length + 28*size R b + C * fourColoringTimeScale (size R b) + 33
  let fee := fun j => if h : j < n then amount ⟨j,h⟩ else 0
  have loop := Triple.forUp_sum I n fee (hi := header) (r_i := 90) (body := paintPart P)
    (show 1 < 2^w by omega) (by omega) (by
      intro i _ s h
      exact ⟨h.2.1,readN room ((h.1 inArr (by decide) (by decide)).trans d.layout.state.input)⟩)
  have step : ∀ i < n, ⦃I i⦄[w] paintPart P
      ⦃fun u => I (i+1) (u.setReg 90 (i+1)) ∧ u.regs 90 = i⦄ ≤ fun _ => fee i := by
    rintro i hi u ⟨m,reg,cap,done⟩
    obtain ⟨t,k,run,tm,parts,j,len,all⟩ :=
      runPart (b := ⟨i,hi⟩) solve plane d m reg room hw hc cap done
    exact ⟨_,_,run,by simpa [fee,hi,amount] using tm,⟨parts,rfl,len,all⟩,j⟩
  let s := a.setArr outArr (List.replicate n 0)
  have init : I 0 (s.setReg 90 0) := by
    refine ⟨fun i _ ne => ?_,rfl,by simp [s],by simp [Each]⟩
    exact State.setArr_arrs_ne _ _ ne
  obtain ⟨u,k,ex,tm,_,_,len,all⟩ := loop step _ init
  have alloc := Exec.alloc (a := outArr) (readN room d.layout.state.input)
  have boot := exec_setc (s := s) (dst := 90) (show 0 < 2^w by omega)
  refine ⟨_,_,alloc.seq (boot.seq ex),?_,each_output d.layout.state.label len all⟩
  have lim : ∑ i ∈ Finset.range n, fee i ≤
      29*(4*n+(entries r).length)+61*n + (2*C)*fourColoringTimeScale n := by
    rw [Finset.sum_range]
    simpa [fee,amount] using fee_bound (C := C) R r
  simp only [header,Expr.cost_read,Expr.cost_const,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,smul_eq_mul] at tm ⊢
  omega

def onComponents (P : Cmd) := Cmd.seq splitProgram (joinProgram P)

theorem compose (solve : Solves P C c) {x : List ℕ} (plane : Planar G) (h : CSR G x)
    (width : wordSize (c+6) n ≤ w) (input : a.arrs inArr = x) :
    ∃ t k, Exec w (onComponents P) a t k ∧ k ≤ (5200+2*C)*fourColoringTimeScale n ∧
      IsFourColoringOutput G (t.arrs outArr) := by
  have large := Nat.le_trans (wordSize_mono_left (show 6 ≤ c+6 by omega) _) width
  have bound := Nat.le_trans (wordSize_mono_left (show c ≤ c+6 by omega) _) width
  have two := Nat.le_trans (wordSize_mono_left (show 2 ≤ 6 by decide) _) large
  obtain ⟨s,l,ex,tm,R,r,adj,_,layout,all⟩ := split_spec h large input
  have room : Room w r := by
    have big := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 6) n)
      (Nat.pow_le_pow_right (by decide) large)
    have sparse := planar_sparse plane
    have low : 32 ≤ (n+2)^5 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 5
    have lim : 32*(n+2) ≤ (n+2)^6 := by
      rw [show 6 = 5+1 from rfl,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ low
    constructor
    rw [entries_length adj]
    omega
  obtain ⟨t,k,run,cost,out⟩ := join_spec solve plane ⟨adj,layout,all⟩ room two bound
  have := budget_ge n
  have := planar_sparse plane
  rw [entries_length adj] at cost
  exact ⟨_,_,ex.seq run,by rw [Nat.add_mul];omega,out⟩

theorem of_connected : ConnectedTarget → HasNLogNFourColoringAlgorithm := by
  rintro ⟨P,C,c,_,_,solve⟩
  refine ⟨onComponents P,5200+2*C,c+6,by omega,by omega,?_⟩
  rintro ⟨n,G,x,planar,valid⟩ a input
  exact compose solve planar valid (Nat.le_refl _) input

/-- A subroutine is only required for connected graphs with an edge. -/
def EdgeTarget : Prop :=
  ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : List ℕ), Planar G →
    G.Connected → Nonempty (Dart G) → CSR G x →
    ∀ w, wordSize c n ≤ w → ∀ a : State, a.arrs inArr = x →
    ∃ t k, Exec w P a t k ∧ k ≤ C*fourColoringTimeScale n ∧ IsFourColoringOutput G (t.arrs outArr)

def handleSmall (P : Cmd) :=
  Cmd.ite (.op .lt (.const 1) header) P (.alloc outArr header)

theorem small_cases : EdgeTarget → ConnectedTarget := by
  rintro ⟨P,C,c,_,hc,solve⟩
  refine ⟨handleSmall P,C+7,c,by omega,hc,?_⟩
  intro n G x plane conn csr w width a input
  have word := Nat.lt_of_lt_of_le (lt_two_pow_wordSize_of_le hc
    (show n ≤ n+1 by omega)) (Nat.pow_le_pow_right (by decide) width)
  have large := Nat.lt_of_lt_of_le (lt_two_pow_wordSize_of_le hc
    (show 1 ≤ n+1 by omega)) (Nat.pow_le_pow_right (by decide) width)
  have head : header.eval w a = some n :=
    eval_read (eval_const (show 0 < 2^w by omega))
      ((congrArg (fun l => l[0]?) input).trans csr.order) word
  have cond := (eval_op (bop := .lt) (eval_const large) head).trans (binop_lt large)
  have bound := budget_ge n
  by_cases big : 1 < n
  · have edge : Nonempty (Dart G) := by
      let x : Fin n := ⟨0,by omega⟩
      let y : Fin n := ⟨1,big⟩
      obtain ⟨p⟩ := conn.preconnected x y
      have step {u v : Fin n} (w : G.Walk u v) (ne : u ≠ v) : Nonempty (Dart G) := by
        cases w with
        | nil => contradiction
        | @cons u y v h _ => exact ⟨⟨(u,y),h⟩⟩
      exact step p (by intro h; have e : 0 = 1 := congrArg Fin.val h; contradiction)
    obtain ⟨t,k,run,time,out⟩ := solve n G x plane conn edge csr w width a input
    rw [ite_eq_left big] at cond
    exact ⟨_,_,Exec.ite_true cond (by decide) run,by rw [Nat.add_mul];simp [header];omega,out⟩
  · rw [ite_eq_right big] at cond
    refine ⟨_,_,Exec.ite_false cond (Exec.alloc (a := outArr) head),?_,fun _ => 0,?_,?_⟩
    · rw [Nat.add_mul];simp [header];omega
    · simp [List.ofFn_const]
    · intro u v e
      have := e.ne
      omega

theorem target_iff_edge : HasNLogNFourColoringAlgorithm ↔ EdgeTarget := by
  constructor
  · intro h
    obtain ⟨P,C,c,hC,hc,run⟩ := four_coloring_algorithm_iff_exec.mp h
    refine ⟨P,C,c,hC,hc,?_⟩
    intro n G x plane _ _ valid w width a input
    obtain ⟨t,k,exec,time,out⟩ := run n G x plane valid w width a input
    exact ⟨_,_,exec,by simpa only [fourColoringTimeScale,Nat.mul_assoc] using time,out⟩
  · exact fun h => of_connected (small_cases h)

end DFlat.Ram.Parts
