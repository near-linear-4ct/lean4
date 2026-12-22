import RamBits
import RamMajority
import RamIncidence
import RamClassify
import DFlat.Simultaneous.Lookup

namespace DFlat.Ram.Vote
open Simultaneous GraphMinor.Compute Physical.KempeGraph

variable {M N : ℕ} (q : Fin M → Request)

def elected := majority q (List.finRange M)
def picked (N : ℕ) := prefixBits q (elected q) N
def accepted (N : ℕ) :=
  (groupAt q (elected q)).filter (fun a => accepts (q a) (picked q N))

theorem achieved (valid : Valid N q) : M ≤ Simultaneous.factor * (accepted q N).length :=
  survivors_bound q valid

theorem meets {a : Fin M} (h : a ∈ accepted q N) :
    (q a).partition = elected q ∧ ∀ x ∈ (q a).scope, picked q N x = (q a).want x := by
  obtain ⟨m,ok⟩ := List.mem_filter.mp h
  exact ⟨beq_iff_eq.mp (List.mem_filter.mp m).2,
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp ok i hi)⟩

def decideProgram (a b : Cmd) :=
  Cmd.seq majorityProgram (.seq Incidence.incidenceProgram (schedule a b))

def Maintains (s t : State) :=
  (∀ j : ℕ, j < 451 ∨ 454 < j → t.arrs j = s.arrs j) ∧
  ∀ j : ℕ, j < 450 ∨ j = 455 ∨ 475 < j → t.regs j = s.regs j

theorem choose_all :
    ∃ cmd : Cmd, ∃ C : ℕ, ∀ {M N w : ℕ} (q : Fin M → Request) (s : State),
      Fits w N M → s.regs 30 = N → s.regs 455 = M → Valid N q →
      (∀ i, Fields s (38*i.val) (q i)) →
      ∃ u k, Exec w cmd s u k ∧ k ≤ C*(N+M+1) ∧ Maintains s u ∧
        u.regs 469 = (elected q).val ∧
        (∀ i < N, (u.arrs 451)[i]? = some (picked q N i).toNat) ∧
        M ≤ Simultaneous.factor * (accepted q N).length := by
  obtain ⟨a,A,no⟩ := ram_vote false
  obtain ⟨b,B,yes⟩ := ram_vote true
  refine ⟨decideProgram a b,800+18*(A+B+62),?_⟩
  intro M N w q s fit size count h req
  have room := fit
  unfold Fits at room
  obtain ⟨u,k,part,tm,choice,arrays,keep⟩ := ram_majority q count req (by omega : 38*M+50 < 2^w)
  have fields (i) : Fields u (38*i.val) (q i) := by unfold Fields;rw [arrays];exact req i
  obtain ⟨v,j,index,time,links,other,regs⟩ := Incidence.ram_incidence q
    ((keep 30 (by decide)).trans size) ((keep 455 (by decide)).trans count) fields
    h.short h.nd h.labels (by omega : N+38*M+50 < 2^w)
  have requests (i) : Fields v (38*i.val) (q i) := by
    unfold Fields;rw [other 450 (by decide) (by decide) (by decide)];exact fields i
  have order := (regs 30 (by decide)).trans ((keep 30 (by decide)).trans size)
  have win : v.regs 469 = (elected q).val := (regs _ (by decide)).trans choice
  obtain ⟨z,l,choose,fee,safe,results⟩ := schedule_spec (a:=a) (b:=b) (C₀:=A) (C₁:=B) no yes fit order win h requests links
  refine ⟨_,_,part.seq (index.seq choose),?_,⟨?_,?_⟩,(safe.2 _ (by decide) (by decide)).trans win,
    results,achieved q h⟩
  · have lim := Nat.mul_le_mul_left (A+B+62) (show 18*M ≤ 18*(N+M+1) by omega)
    rw [Nat.add_mul 800, Nat.mul_comm 18 (A+B+62),Nat.mul_assoc]
    omega
  · intro i hi
    have s1 : i ≠ 452 := by omega
    have s2 : i ≠ 453 := by omega
    have s3 : i ≠ 454 := by omega
    exact (safe.1 _ (by omega)).trans ((other _ s1 s2 s3).trans (congrFun arrays i))
  · intro i hi
    exact (safe.2 i (by omega) (by omega)).trans ((regs i (by omega : i < 456 ∨ 461 < i)).trans
      (keep i (by omega : i < 469 ∨ 475 < i)))

theorem run_round :
    ∃ cmd : Cmd, ∃ C : ℕ, ∀ {M N w : ℕ} (q : Fin M → Request) (s : State)
      {H : Fin N → Fin N → Prop} {c : Fin N → Outside.Color}
      (T : Tags H c) (border : Fin M → List (Fin N)) (test : Fin M → List Outside.Color → Bool),
      Fits w N M → s.regs 30 = N → s.regs 455 = M → Valid N q →
      (∀ i, Fields s (38*i.val) (q i)) →
      (∀ i, (s.arrs 401)[i.val]? = some (c i).val) →
      (∀ t x, (s.arrs (tagArray t))[x.val]? = some (T.label t x) ∧ T.label t x < N) →
      Outside.Coloring H c →
      (∀ i, (q i).scope = tagsOn T (border i) (q i).partition ∧ passes T (border i) (test i) (q i) = true) →
      ∃ u k, Exec w cmd s u k ∧ k ≤ C*(N+M+1) ∧
        (∀ j : ℕ, j ≠ 401 → j < 451 ∨ 454 < j → u.arrs j = s.arrs j) ∧
        (∀ j : ℕ, j < 450 ∨ j = 455 ∨ 477 < j → u.regs j = s.regs j) ∧
        (∀ x < N, (u.arrs 451)[x]? = some (picked q N x).toNat) ∧
        u.regs 469 = (elected q).val ∧
        M ≤ Simultaneous.factor * (accepted q N).length ∧
        ∃ d, Outside.Kempe H c d ∧ Outside.Coloring H d ∧
          (∀ i : Fin N, (u.arrs 401)[i.val]? = some (d i).val) ∧
          ∀ i ∈ accepted q N, test i ((border i).map d) = true := by
  obtain ⟨cmd,C,run⟩ := choose_all
  obtain ⟨update,A,applyMove⟩ := Switch.ram_switch
  refine ⟨.seq cmd update,C+A,?_⟩
  intro M N w q s H c T border test fit size count valid req paint tags proper good
  obtain ⟨u,k,ex,tm,safe,mode,bits,amount⟩ := run q s fit size count valid req
  have lim := fit;unfold Fits at lim
  obtain ⟨v,j,change,time,result,ar,reg⟩ := applyMove T (elected q) (picked q N) (s:=u)
    (by omega : N+10 < 2^w) ((safe.2 30 (by decide)).trans size) mode
    (fun i => by rw [safe.1 401 (by decide)];exact paint i)
    (fun t i => by rw [safe.1 _ (by unfold tagArray;omega)];exact tags t i) bits
  have legal := move_legal T (elected q) (picked q N) proper
  refine ⟨v,_,ex.seq change,?_,fun i ne h => (ar i ne).trans (safe.1 i h),?_,?_,
    (reg _ (by decide) (by decide)).trans mode,amount,_,legal.1,legal.2,result,?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add tm (time.trans (Nat.mul_le_mul_left A (by omega)))
  · intro i hi
    exact (reg i (by omega) (by omega)).trans (safe.2 i (by omega))
  · rw [ar 451 (by decide)];exact bits
  · intro i hi
    obtain ⟨eq,agree⟩ := meets q hi
    obtain ⟨scope,pass⟩ := good i
    unfold passes at pass
    rw [eq] at scope pass
    rw [on_border T (elected q) (border i) (picked q N) (q i).want (fun x hx =>
      agree x (by rw [scope];exact mem_distinct.mpr hx))]
    exact pass

#print axioms choose_all
#print axioms run_round
end DFlat.Ram.Vote
