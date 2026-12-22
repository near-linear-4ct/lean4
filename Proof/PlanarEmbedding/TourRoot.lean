module

public import TourAll
public import Euler

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m a b : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {v r : Fin n} {history l : List ℕ}

def findRoot : Cmd := .while parentWord (.assign 85 (.op .sub parentWord (.const 1)))
def allocateTour : Cmd :=
  .seq (.alloc 213 sizeN)
    (.seq (.alloc 214 (.op .mul (.const 2) sizeN)) (.alloc 215 sizeM))
def targets : Cmd :=
  .seq allocateTour (.seq (.assign 85 (.const 0))
    (.seq findRoot (.seq (.assign 82 (.read 212 (.reg 85))) tour)))

theorem parent_cell (ctx : Context w M G s sign m) (mem : lowMem a m) (v : Fin n) :
    (a.arrs Field.parent.array)[v.val]? = some (optionWord (s.parent[v.val]?.join)) := by
  have sz := ctx.data.search.2.1
  rw [mem _ (by decide),ctx.data.search.2.2.2.2.2.2.1.get (by simp [sz])]
  simp [sz]

theorem raw_none (ctx : Context w M G s sign m) (p : (s.forest n).parent v = none) :
    s.parent[v.val]?.join = none := by
  cases h : s.parent[v.val]?.join with
  | none => rfl
  | some u =>
    have hu := ctx.data.bounded.2.2.2.2.1 v u h
    simp [Search.forest,h,hu] at p

theorem findRoot_spec (ctx : Context w M G s sign m)
    (one : ContourWord.roots (s.forest n) = [r])
    (mem : lowMem a m) (atV : a.regs 85 = v.val) :
    ∃ u k, Exec w findRoot a u k ∧ u.regs 85 = r.val ∧ u.arrs = a.arrs ∧
      k ≤ 7*(s.forest n).depth v+2 := by
  have hw := ctx.hw
  generalize eq : (s.forest n).depth v = d
  induction d generalizing v a with
  | zero =>
    have root := (Forest.parent_eq_none_iff_depth_eq_zero ctx.facts.dfs v).mpr eq
    have rawP := raw_none ctx root
    have cell := parent_cell ctx mem v
    rw [rawP] at cell
    have m := ContourWord.mem_roots.mpr root
    rw [one,List.mem_singleton] at m
    have reg : (Expr.reg 85).eval w a = some v.val := by simp [atV,show v.val < 2^w by omega]
    exact ⟨_,_,Exec.while_false (eval_read reg cell (show 0 < 2^w by omega)),
      atV.trans (congrArg Fin.val m),rfl,by decide⟩
  | succ d ih =>
    cases p : (s.forest n).parent v with
    | none => have := ctx.facts.dfs.1 v p;omega
    | some u =>
      have ht := depth_of_parent ctx.facts.dfs p
      have rawP : s.parent[v.val]?.join = some u.val := by
        obtain ⟨_,_,inv,_,_⟩ := ctx.facts.valid
        exact (inv.forest_parent_some_iff _ _).mp p
      have cell := parent_cell ctx mem v
      rw [rawP] at cell
      have reg : (Expr.reg 85).eval w a = some v.val := by simp [atV,show v.val < 2^w by omega]
      have test : parentWord.eval w a = some (u.val+1) := eval_read reg cell (by omega)
      have step : Exec w (.assign 85 (.op .sub parentWord (.const 1))) a (a.setReg 85 u.val) 5 := by
        apply Exec.assign
        rw [eval_op test (eval_const (show 1 < 2^w by omega))]
        simp [BinOp.raw,BinOp.eval,show u.val < 2^w by omega]
      obtain ⟨z,k,run,atR,arr,tm⟩ := ih (a := a.setReg 85 u.val) (v := u) mem rfl (by omega)
      exact ⟨_,_,Exec.while_true test (by omega) step run,atR,arr,
        by rw [show parentWord.cost = 2 from rfl];omega⟩

structure TargetRows (M : ℕ) (s : Search) (sign : Arc n → Color) (m a : State)
    (history : List ℕ) : Prop where
  mem : lowMem a m
  order : ∀ x : Fin n, Done s sign x.val a
  table : Table M s sign history (a.arrs 214) (a.arrs 215)

theorem targets_spec (ctx : Context w M G s sign m)
    (one : ContourWord.roots (s.forest n) = [r]) (ready : SignedRows M s sign m a) :
    ∃ t k, Exec w targets a t k ∧ k ≤ 10*n+41*M+20 ∧
      TargetRows M s sign m t (onlyBack s (visits s sign (n+1) r)) := by
  have hw := ctx.hw
  have max := ctx.data.bound
  have nLen : sizeN.eval w a = some n := by
    rw [sizeN,Expr.eval,ready.mem _ (by decide),ctx.data.N]
    exact checkWord_of_lt (by omega)
  let a₁ := a.setArr 213 (List.replicate n 0)
  have nDouble : (Expr.op .mul (.const 2) sizeN).eval w a₁ = some (2*n) := by
    have h : sizeN.eval w a₁ = some n := by simpa [sizeN,a₁,Field.array] using nLen
    rw [eval_op (eval_const (show 2 < 2^w by omega)) h]
    exact checkWord_of_lt (by omega)
  let a₂ := a₁.setArr 214 (List.replicate (2*n) 0)
  have mLen : sizeM.eval w a₂ = some M := by
    rw [sizeM,Expr.eval,State.setArr_arrs_ne _ _ (by decide),
      State.setArr_arrs_ne _ _ (by decide),ready.mem _ (by decide),ctx.data.Msize]
    exact checkWord_of_lt (by omega)
  let a₃ := a₂.setArr 215 (List.replicate M 0)
  have alloc : Exec w allocateTour a a₃ ((1+n)+((3+2*n)+(1+M))) :=
    (Exec.alloc nLen).seq ((Exec.alloc nDouble).seq (Exec.alloc mLen))
  have mem : lowMem a₃ m := by
    intro j hj
    exact (alloc.arrs_eq_of_not_mem_writtenArrs (a := j) (by
      have h : allocateTour.writtenArrs = {213,214,215} := by decide
      intro z; rw [h] at z; simp only [Finset.mem_insert,Finset.mem_singleton] at z
      rcases z with rfl|rfl|rfl <;> contradiction)).trans (ready.mem _ hj)
  have zero := exec_setc (s := a₃) (dst := 85) (show 0 < 2^w by omega)
  obtain ⟨u,up,troot,rootPos,ua,tm⟩ :=
    findRoot_spec (a := a₃.setReg 85 0) (v := 0) ctx one mem rfl
  have ua' : u.arrs = a₃.arrs := ua
  have keep (x : Fin n) : Done s sign x.val u := by
    simpa [Done,ua',a₃,a₂,a₁] using ready.ready _ x.isLt
  have bound : ptr (RowsAt s sign r) < 2^w := Nat.lt_of_le_of_lt
    (ptr_bound (fun i h => (((ctx.facts.row sign r).2 i).mp h).1)) (by omega)
  have start := Exec.assign (r := 82)
    (eval_read (show (Expr.reg 85).eval w u = some r.val by simp [rootPos,show r.val < 2^w by omega])
      (a := 212) (keep r).1 bound)
  let u₀ := u.setReg 82 (ptr (RowsAt s sign r))
  have root := ContourWord.mem_roots.mp (show r ∈ ContourWord.roots (s.forest n) by simp [one])
  have init : Cursor M m s sign r (ptr (RowsAt s sign r)) [] u₀ := by
    refine ⟨fun i h => by rw [State.setReg_arrs,ua'];exact mem _ h,keep,?_,?_,?_,by simp [u₀,rootPos],rfl⟩
    · simp [u₀,ua',a₃,a₂,a₁]
    · intro x y p anc
      rw [eq_of_ancestor_root anc root,root] at p
      contradiction
    · simpa [u₀,ua',a₃,a₂,a₁] using Table.empty M s sign
  obtain ⟨t,seg,doneAt⟩ := tour_segment ctx (n+1) (by omega) init (by simp)
  have cond := doneAt.condition ctx (Nat.zero_le _)
  rw [raw_none ctx root] at cond
  obtain ⟨k,run,cost⟩ := seg _ _ (Exec.while_false cond)
  have len := visits_length ctx.facts sign (n+1) r
  have depth := depth_lt ctx.facts.dfs 0
  exact ⟨_,_,alloc.seq (zero.seq (troot.seq (start.seq run))),by
    simp only [Expr.cost_reg,Expr.cost_read] 
    rw [show tourCond.cost = 4 from rfl] at cost
    omega,doneAt.mem,doneAt.order,doneAt.table⟩

end DFlat.Ram.Flex
