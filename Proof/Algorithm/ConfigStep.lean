import Removed
import RamRestriction

/-! Executing the configuration branch down to the recursive call.
Three or fewer remaining vertices are colored by their new identifiers.
Otherwise the child is already a triangulation in the solver layout. -/
namespace DFlat.Ram.Local
open Plane Structure Structure.Restore Physical GraphMinor.Compute GraphMinor.Compute.PlanarityRam
noncomputable section
variable {n e f m w d : ℕ} {G : Rotation n e f} {s : State} {r : G.Rows}
    {xs : List (PlacementData n)}

def paintSmall : Cmd := .seq (.assign 30 (.reg 151))
  (.seq (.alloc outArr (.reg 151)) (Parts.transfer (.reg 151) (.reg 94) (.reg 94) outArr))

theorem base_case {l k} {R : Rotation m k l} (packed : Child.Packed s R)
    (simple : R.Simple) (short : m+1 ≤ 3) (big : 3 < 2^w) :
    ∃ t j, Exec w paintSmall s t j ∧ j ≤ 30*(m+1)+16 ∧ t.regs 30 = m+1 ∧
      (∀ j : ℕ, 226 ≤ j → t.arrs j = s.arrs j) ∧
      ∃ c : Fin (m+1) → Fin 4, t.arrs outArr = List.ofFn (fun i => (c i).val) ∧ Outside.Coloring R.H c := by
  let u := s.setReg 30 (m+1)
  let a := u.setArr outArr (List.replicate (m+1) 0)
  have N : (Expr.reg 151).eval w s = some (m+1) :=
    by simp [packed.order,show m+1 < 2^w by omega]
  have first : Exec w (.assign 30 (.reg 151)) s u 2 := .assign N
  have alloc : Exec w (.alloc outArr (.reg 151)) u a (1+(m+1)) := .alloc N
  have len : (a.arrs outArr).length = m+1 := by simp [a]
  have read (t) (keep : Parts.Frame outArr a t) : (Expr.reg 151).eval w t = some (m+1) := by
    rw [Expr.eval,keep.2.2 _ (by decide)]
    exact N
  have both (i : Fin (m+1)) (t : State) (_ : Parts.Frame outArr a t) (q : t.regs 94 = i.val) :
      (Expr.reg 94).eval w t = some i.val ∧ (Expr.reg 94).eval w t = some i.val := by
    simp [q,show i.val < 2^w by omega]
  obtain ⟨t,k,run,time,frame,cells,_⟩ := Parts.transfer_spec Fin.val Fin.val
    (show m+1 < 2^w by omega) (show 1 < 2^w by omega)
    (fun i => by rw [len];exact i.isLt) Fin.val_injective
    (by decide) (by decide) read both
  let c : Fin (m+1) → Fin 4 := fun i => ⟨i.val,by omega⟩
  refine ⟨t,_,first.seq (alloc.seq run),by omega,frame.2.2 _ (by decide),?_,c,?_,?_⟩
  · intro j hj
    have ne : j ≠ outArr := by unfold outArr;omega
    exact (frame.1 j ne).trans (State.setArr_arrs_ne u _ ne)
  · apply List.ext_getElem (by rw [frame.2.1,len,List.length_ofFn])
    intro i hi bound
    have im : i < m+1 := by simpa using bound
    rw [List.getElem_ofFn]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (cells ⟨i,im⟩))
  · rintro _ _ ⟨a,rfl,rfl⟩ eq
    exact simple.noLoop a (Fin.ext (congrArg (Fin.val (n:=4)) eq))

def prepareChild := Cmd.ite (.op .lt (.const 3) (.reg 151)) Child.program paintSmall

def Staged (R : Rotation m e f) (u : State) :=
  (m+1 ≤ 3 ∧ ∃ c : Fin (m+1) → Fin 4,
    u.arrs outArr = List.ofFn (fun i => (c i).val) ∧ Outside.Coloring R.H c) ∨
  (∃ M g, ∃ A : Rotation m M g, A.Triangulated ∧ M = 3*(m+1)-6 ∧
    R.Augments (3*(m+1)-6-e) A ∧ Endpoints u A ∧ Arrays u A ∧ Degrees u A)

theorem prepare {R : Rotation m e f} (packed : Child.Packed s R)
    (simple : R.Simple) (sph : R.Spherical) (width : wordSize 2 (m+1) ≤ w) :
    ∃ u k, Exec w prepareChild s u k ∧ k ≤ 17610*(m+1)+20 ∧ u.regs 30 = m+1 ∧
      (∀ j : ℕ, 226 ≤ j → u.arrs j = s.arrs j) ∧ Staged R u := by
  have big := Reserve.fit width
  have nval : (Expr.reg 151).eval w s = some (m+1) := by simp [packed.order,show m+1 < 2^w by omega]
  have test := (eval_op (bop:=.lt) (eval_const (show 3 < 2^w by omega)) nval).trans (binop_lt (by omega))
  by_cases high : 3 < m+1
  · rw [ite_eq_left high] at test
    obtain ⟨u,k,ex,time,N,arrays,done⟩ := ram_child packed simple sph high width
    exact ⟨u,_,Exec.ite_true test (by decide) ex,by simp;omega,N,arrays,.inr done⟩
  · rw [ite_eq_right high] at test
    obtain ⟨u,k,ex,time,N,arrays,done⟩ := base_case packed simple (by omega) (by omega : 3 < 2^w)
    exact ⟨u,_,Exec.ite_false test ex,by simp;omega,N,arrays,.inl ⟨by omega,done⟩⟩

def descend (d : Arr) := Cmd.seq (Mask.eraseProgram d) (.seq restrictProgram prepareChild)

def ChildState (G : Rotation n e f) (xs : List (PlacementData n)) (u : State) :=
  ∃ m, ∃ size : (remaining xs).length = m+1,
  let v := fun i : Fin (m+1) => embed xs (Fin.cast size.symm i)
  u.regs 30 = m+1 ∧
  (∀ i : Fin (n+1), (u.arrs 227)[i.val]? = some (Mask.surviving book xs i).toNat) ∧
  (∀ i, (u.arrs 229)[i.val]? = some (v i).val) ∧
  (∀ i, (u.arrs 228)[(v i).val]? = some (i.val+1)) ∧
  ∃ k l, ∃ H : Rotation m k l, H.Simple ∧ H.Spherical ∧
    (∀ i j, H.H i j ↔ G.H (v i) (v j)) ∧ Staged H u

def descendMasked := Cmd.seq restrictProgram prepareChild

theorem descend_masked {y : State} (t : G.Triangulated) (width : wordSize 4 (n+1) ≤ w)
    (good : ∀ x ∈ xs, patchOK t x) (apart : Separated G xs)
    (N : y.regs 30 = n+1) (en : Endpoints y G) (arr : Arrays y G)
    (flags : ∀ i : Fin (n+1), (y.arrs 227)[i.val]? = some (Mask.surviving book xs i).toNat) :
    ∃ u j, Exec w descendMasked y u j ∧ j ≤ 20640*(n+1) ∧
      (∀ i : ℕ, 234 < i → u.arrs i = y.arrs i) ∧ ChildState G xs u := by
  have sz := smaller good apart
  have positive := positive good apart
  let m := (remaining xs).length-1
  have count : (remaining xs).length = m+1 := by unfold m;omega
  have le : m+1 ≤ n+1 := by omega
  let v := fun i : Fin (m+1) => embed xs (Fin.cast count.symm i)
  obtain ⟨g,M,simple,sph,adj,proof,ordered⟩ := packed_rotation t good apart count
  have length : (survivors (Mask.surviving book xs)).length = m+1 := by rw [alive,count]
  have naming (i : Fin (m+1)) :
      v i = (survivors (Mask.surviving book xs)).get (Fin.cast length.symm i) := by
    change (remaining xs)[i.val]'(by omega) = (survivors (Mask.surviving book xs))[i.val]'(by omega)
    simp only [alive]
  have small : (retainedEdges G v).length ≤ e := by
    unfold retainedEdges survivors
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  have maxEdge := t.size_exact
  have lim : 2*e+2*(retainedEdges G v).length+2*(n+1)+2*(m+1)+30 < 2^w := by
    have big := Nat.lt_of_lt_of_le (pow_lt_two_pow_wordSize (by decide : 1 ≤ 4) (n+1))
      (Nat.pow_le_pow_right (by decide) width)
    have lo : 216 ≤ (n+1+2)^3 :=
      Nat.pow_le_pow_left (by have := t.order;omega : 6 ≤ n+1+2) 3
    have low := Nat.mul_le_mul_right (n+1+2) lo
    rw [show 4=3+1 from rfl,Nat.pow_succ] at big
    omega
  obtain ⟨z,i,compact,tm,packed,back,forward,stable⟩ :=
    ram_restrict (v:=v) _ N en arr flags length naming proof rfl ordered lim
  have sub : wordSize 2 (m+1) ≤ w := by
    exact Nat.le_trans (wordSize_mono_right _ le)
      (Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 4) _) width)
  obtain ⟨u,h,prep,time',nodes,mem,stage⟩ := prepare packed simple sph sub
  refine ⟨u,_,compact.seq prep,?_,?_,m,count,nodes,?_,?_,?_,
    _,_,M,simple,sph,adj,stage⟩
  · change i ≤ 400*(e+(retainedEdges G v).length+(n+1)+1) at tm
    have := t.order
    omega
  · intro a ha;rw [mem _ (by omega),stable a ha]
  · intro x
    have p : z.arrs 227 = y.arrs 227 := compact.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)
    rw [mem 227 (by decide),p];exact flags x
  · intro a;rw [mem 229 (by decide)];exact back a
  · intro a;rw [mem 228 (by decide)];exact forward a

theorem descend_spec (t : G.Triangulated) (fr : Frame w G r s)
    (order : s.regs 30 = n+1) (out : Written s d (xs.map (offer book r))) (large : 300 < d)
    (width : wordSize 4 (n+1) ≤ w) (fit : s.regs 147 < 2^w)
    (good : ∀ x ∈ xs, patchOK t x) (apart : Separated G xs) :
    ∃ u j, Exec w (descend d) s u j ∧ j ≤ 22500*(n+1) ∧
      (∀ i : ℕ, 234 < i → u.arrs i = s.arrs i) ∧ ChildState G xs u := by
  obtain ⟨y,j,eraseRun,time,N,en,arr,flags,kept⟩ :=
    erase t fr order out large width fit good apart
  obtain ⟨u,l,go,cost,keep,state⟩ := descend_masked t width good apart N en arr flags
  exact ⟨_,_,eraseRun.seq go,by omega,fun i h => (keep i h).trans (kept i h),state⟩

#print axioms descend_spec
end
end DFlat.Ram.Local
