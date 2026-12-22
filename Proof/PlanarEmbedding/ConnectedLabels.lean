module

public import RotationRam

/-! Deterministic component labels from reverse postorder. This works
without assuming a plane input, and includes isolated vertices. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity SearchTree
open Flex

variable {n : ℕ} {G : SimpleGraph (Fin n)} {s : Search} {x : List ℕ} {v u : Fin n}

noncomputable def rootOf {T : Forest n} (dfs : T.IsDFS G) (v : Fin n) :=
  Classical.choose (exists_root_ancestor dfs v)

theorem root_valid {T : Forest n} (dfs : T.IsDFS G) (v : Fin n) :
    T.parent (rootOf dfs v) = none ∧ T.Ancestor (rootOf dfs v) v :=
  Classical.choose_spec (exists_root_ancestor dfs v)

theorem root_fixed {T : Forest n} (dfs : T.IsDFS G) (p : T.parent v = none) :
    rootOf dfs v = v := eq_of_ancestor_root (root_valid dfs v).2 p

theorem ancestor_root {T : Forest n} (dfs : T.IsDFS G) (e : T.Ancestor u v) :
    rootOf dfs u = rootOf dfs v := by
  obtain ⟨a,l⟩ := root_valid dfs u
  obtain ⟨b,r⟩ := root_valid dfs v
  rcases ancestor_total (ancestor_trans l e) r with h|h
  · exact eq_of_ancestor_root h b
  · exact (eq_of_ancestor_root h a).symm

theorem ancestor_connected {T : Forest n} (dfs : T.IsDFS G) (e : T.Ancestor u v) :
    G.Reachable u v := by
  induction e with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ p ih => exact ih.trans (dfs.2.1 _ _ p).1.reachable

theorem same_root {T : Forest n} (dfs : T.IsDFS G) (u v : Fin n) :
    rootOf dfs u = rootOf dfs v ↔ G.Reachable u v := by
  constructor
  · intro eq
    have p := ancestor_connected dfs (root_valid dfs u).2
    rw [eq] at p
    exact p.symm.trans (ancestor_connected dfs (root_valid dfs v).2)
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons e _ ih =>
      apply Eq.trans _ ih
      rcases dfs.2.2 _ _ e with h|h
      · exact ancestor_root dfs h
      · exact (ancestor_root dfs h).symm

structure Labels (G : SimpleGraph (Fin n)) (R : Fin n → Fin n) (t : State) : Prop where
  atLabel : ∀ v : Fin n, (t.arrs 300)[v.val]? = some (R v).val
  fixed : ∀ v, R (R v) = R v
  component : ∀ u v, R u = R v ↔ G.Reachable u v

def nextVertex := Expr.op .sub (.op .sub (.len Field.postorder.array) (.reg 90)) (.const 1)
def parent := Expr.read Field.parent.array (.reg 91)
def copyRoot : Cmd :=
  .seq (.assign 91 (.read Field.postorder.array nextVertex))
    (.ite parent
      (.write 300 (.reg 91) (.read 300 (.op .sub parent (.const 1))))
      (.write 300 (.reg 91) (.reg 91)))

def fillLabels := Cmd.seq (.alloc 300 (.len Field.postorder.array))
  (.seq (.assign 90 (.const 0)) (forUp 90 (.len Field.postorder.array) copyRoot))

structure Visit (G : SimpleGraph (Fin n)) (s : Search) : Prop where
  dfs : (s.forest n).IsDFS G
  nodup : s.postorder.Nodup
  mem : ∀ i, i ∈ s.postorder ↔ i < n
  earlier : s.postorder.Pairwise (fun u v => s.parent[v]?.join ≠ some u)
  parentEq : ∀ v u : Fin n, s.parent[v.val]?.join = some u.val ↔ (s.forest n).parent v = some u
  parentNone : ∀ v : Fin n, (s.forest n).parent v = none → s.parent[v.val]?.join = none

theorem traversal {r : Rows n} (adj : IsAdjListFamily G r)
    (eq : depthFirstSearch (List.ofFn r).toArray = some s) : Visit G s := by
  obtain ⟨a,h,inv,all⟩ := depthFirstSearch_spec adj
  obtain rfl := Option.some.inj (h.symm.trans eq)
  refine ⟨inv.isDFS_of_nil all,by simpa using inv.nodup_verts,?_,
    List.pairwise_reverse.mpr inv.postorder_order,fun v u => (inv.forest_parent_some_iff u v).symm,?_⟩
  · intro i
    change i ∈ a.postorder.reverse ↔ _
    rw [List.mem_reverse]
    exact ⟨fun h => inv.postorder_lt i h,
      fun h => by simpa using (inv.visited_iff i).mp (all i h)⟩
  · intro v p
    change a.parent[v.val]?.join = none
    cases e : a.parent[v.val]?.join with
    | none => rfl
    | some u =>
      obtain ⟨h,_⟩ := inv.parent_spec v u e
      have eq := (inv.forest_parent_some_iff ⟨u,h⟩ v).mpr e
      change (a.forest n).parent v = none at p
      rw [p] at eq; contradiction

theorem Visit.length (q : Visit G s) : s.postorder.length = n := by
  have h := (List.perm_ext_iff_of_nodup q.nodup (List.nodup_range (n := n))).mpr
    (fun i => (q.mem i).trans List.mem_range.symm)
  simpa using h.length_eq

theorem Visit.before (q : Visit G s) (h : (s.forest n).parent v = some u) :
    s.postorder.idxOf v.val < s.postorder.idxOf u.val := by
  have lo := List.idxOf_lt_length_of_mem ((q.mem v).mpr v.isLt)
  have hi := List.idxOf_lt_length_of_mem ((q.mem u).mpr u.isLt)
  rcases Nat.lt_trichotomy (s.postorder.idxOf v.val) (s.postorder.idxOf u.val) with t|t|t
  · exact t
  · have uv := Fin.ext ((List.idxOf_inj ((q.mem v).mpr v.isLt)).mp t)
    have := depth_of_parent q.dfs h
    subst v
    omega
  · have ne := List.pairwise_iff_getElem.mp q.earlier _ _ hi lo t
    rw [List.getElem_idxOf,List.getElem_idxOf] at ne
    exact False.elim (ne ((q.parentEq v u).mpr h))

variable {M w : ℕ} {a : State}

def labelled (R : Fin n → Fin n) (s : Search) (k : ℕ) (a : State) :=
  ∀ v : Fin n, n ≤ s.postorder.idxOf v.val + k → (a.arrs 300)[v.val]? = some (R v).val

private theorem extend (q : Visit G s) {R : Fin n → Fin n} {k : ℕ} (old : labelled R s k a)
    (size : (a.arrs 300).length = n)
    (current : s.postorder.idxOf v.val = n-k-1) :
    labelled R s (k+1) (a.writeArr 300 v.val (R v).val) := by
  intro u h
  rw [State.writeArr_arrs_self]
  by_cases eq : v.val = u.val
  · obtain rfl := Fin.ext eq
    rw [List.getElem?_set_self (by rw [size];exact v.isLt)]
  · rw [List.getElem?_set_ne eq]
    apply old
    by_contra! bad
    have same : s.postorder.idxOf v.val = s.postorder.idxOf u.val := by omega
    exact eq ((List.idxOf_inj ((q.mem v.val).mpr v.isLt)).mp same)

theorem fill_spec (q : Visit G s) (info : SearchAt n M a s) (hw : n+1 < 2^w) :
    ∃ t k, Exec w fillLabels a t k ∧ k ≤ 28*n+6 ∧ Labels G (rootOf q.dfs) t := by
  let I := fun k (u : State) =>
    u.regs 90 = k ∧ u.arrs Field.postorder.array = a.arrs Field.postorder.array ∧
    u.arrs Field.parent.array = a.arrs Field.parent.array ∧ (u.arrs 300).length = n ∧
    labelled (rootOf q.dfs) s k u
  have post : PrefixAt a Field.postorder.array n s.postorder :=
    info.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have size : (a.arrs Field.postorder.array).length = n := post.1
  have len : (Expr.len Field.postorder.array).eval w a = some n := by simp [size,show n < 2^w by omega]
  have loop := Triple.forUp_const I n 19 (r_i := 90) (hi := .len Field.postorder.array)
    (body := copyRoot) (show 1 < 2^w by omega) (by omega)
    (fun _ _ u h => ⟨h.1,by rw [Expr.eval,h.2.1];exact len⟩)
  have step : ∀ i < n, ⦃I i⦄[w] copyRoot
      ⦃fun u => I (i+1) (u.setReg 90 (i+1)) ∧ u.regs 90 = i⦄ ≤ fun _ => 19 := by
    rintro i hi u ⟨ctr,po,pa,cap,old⟩
    have idx : nextVertex.eval w u = some (n-i-1) := by
      have le : (Expr.len Field.postorder.array).eval w u = some n := by rw [Expr.eval,po];exact len
      have reg : (Expr.reg 90).eval w u = some i := by simp [ctr,show i < 2^w by omega]
      have sub := (eval_op (bop := .sub) le reg).trans
        (show BinOp.eval w .sub n i = some (n-i) from checkWord_of_lt (by omega))
      rw [nextVertex,eval_op sub (eval_const (show 1 < 2^w by omega))]
      exact checkWord_of_lt (by omega)
    have j : n-i-1 < s.postorder.length := by rw [q.length];omega
    let v : Fin n := ⟨s.postorder[n-i-1],(q.mem _).mp (List.getElem_mem j)⟩
    have rank : s.postorder.idxOf v.val = n-i-1 := q.nodup.idxOf_getElem _ _
    have found := Exec.assign (r := 91) (eval_read idx
      (show (u.arrs Field.postorder.array)[n-i-1]? = some v.val by rw [po];exact post.get j)
      (show v.val < 2^w by omega))
    let z := u.setReg 91 v.val
    have reg : (Expr.reg 91).eval w z = some v.val := by simp [z,show v.val < 2^w by omega]
    have loc : (z.arrs Field.parent.array)[v.val]? = some (optionWord (s.parent[v.val]?.join)) := by
      have sz := info.2.1
      rw [State.setReg_arrs,pa,info.2.2.2.2.2.2.1.get (by simp [sz])]
      simp [sz]
    let y := z.writeArr 300 v.val (rootOf q.dfs v).val
    have put : ∃ k, Exec w copyRoot u y k ∧ k ≤ 19 := by
      cases p : (s.forest n).parent v with
      | none =>
        rw [q.parentNone v p] at loc
        have cond : parent.eval w z = some 0 := eval_read reg loc (by omega)
        have action := Exec.write (a := 300) reg reg (by rw [State.setReg_arrs,cap];exact v.isLt)
        unfold y
        rw [root_fixed q.dfs p]
        exact ⟨_,found.seq (Exec.ite_false cond action),by decide⟩
      | some w' =>
        have raw := (q.parentEq _ _).mpr p
        rw [raw] at loc
        have cond : parent.eval w z = some (w'.val+1) := eval_read reg loc (by omega)
        have access := (eval_op (bop := .sub) cond (eval_const (show 1 < 2^w by omega))).trans
          (show BinOp.eval w .sub (w'.val+1) 1 = some w'.val by
            simp [BinOp.eval,BinOp.raw,show w'.val < 2^w by omega])
        have precedes := q.before p
        have data : (z.arrs 300)[w'.val]? = some (rootOf q.dfs v).val := by
          rw [← ancestor_root q.dfs (ancestor_of_parent p)]
          exact old w' (by omega)
        have action := Exec.write (a := 300) reg (eval_read access data (by omega))
          (by rw [State.setReg_arrs,cap];exact v.isLt)
        exact ⟨_,found.seq (Exec.ite_true cond (by omega) action),by decide⟩
    obtain ⟨k,run,cost⟩ := put
    refine ⟨_,_,run,cost,⟨rfl,?_,?_,?_,?_⟩,?_⟩
    · exact (State.writeArr_arrs_ne (a := 300) z v.val (rootOf q.dfs v).val (by decide)).trans po
    · exact (State.writeArr_arrs_ne (a := 300) z v.val (rootOf q.dfs v).val (by decide)).trans pa
    · simp [y,z,cap]
    · exact extend q old cap rank
    · simp [y,z,ctr]
  let start := a.setArr 300 (List.replicate n 0)
  have init : I 0 (start.setReg 90 0) := by
    refine ⟨rfl,by simp [start,Field.array],by simp [start,Field.array],by simp [start],?_⟩
    intro x h
    have := List.idxOf_lt_length_of_mem ((q.mem x.val).mpr x.isLt)
    rw [q.length] at this
    omega
  obtain ⟨t,k,go,tm,_,_,_,_,labels⟩ := loop step _ init
  have boot := (Exec.alloc (a := 300) len).seq
    ((exec_setc (s := start) (dst := 90) (show 0 < 2^w by omega)).seq go)
  refine ⟨_,_,boot,?_,fun v => labels v (by omega),fun v =>
    root_fixed q.dfs (root_valid q.dfs v).1,same_root q.dfs⟩
  simp only [Expr.cost_len] at tm ⊢
  omega

def labelComponents := Cmd.seq unpack (.seq depthFirstSearchProg fillLabels)

theorem label_components {x : List ℕ} (h : CSR G x) (hw : wordSize 4 n ≤ w)
    (input : a.arrs inArr = x) :
    ∃ t k, Exec w labelComponents a t k ∧ k ≤ 900*(Nat.card G.edgeSet+n+1) ∧
      t.arrs inArr = x ∧ ∃ R, Labels G R t := by
  classical
  have two := Nat.le_trans (wordSize_mono_left (by decide : 2 ≤ 4) n) hw
  obtain ⟨r,adj,rfl⟩ := h
  obtain ⟨u,k,ex,cost,keep,lo,hi,data,head⟩ := unpack_spec adj two a input
  have m : G.edgeFinset.card = Nat.card G.edgeSet := by rw [G.edgeFinset_card,Nat.card_eq_fintype_card]
  have size := entries_bound adj
  have max := Nat.lt_of_lt_of_le (sq_lt_two_pow_wordSize (n := n) (by decide : 2 ≤ 2))
    (Nat.pow_le_pow_right (by decide) two)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2] at max
  have small : (u.arrs 32).length < 2^w := by rw [data];omega
  have log : Nat.log 2 (G.edgeFinset.card + n + 1 + 2) < (Nat.log 2 (n+2)+1)*2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_mul]
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (lt_two_pow_log_succ n).le _)
    rw [m,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm n 2]
    rw [entries_length adj] at size
    omega
  have width : wordSize 2 (G.edgeFinset.card+n+1) ≤ w := by unfold wordSize at *;omega
  obtain ⟨search,v,j,eq,dfs,time,info,_⟩ := depthFirstSearchProg_refines n G r w u width
    (split_arrays adj lo hi data) small head
  obtain ⟨z,l,fill,fee,labels⟩ := fill_spec (traversal adj eq) info (w := w) (by omega)
  refine ⟨_,_,ex.seq (dfs.seq fill),?_,?_,_,labels⟩
  · rw [entries_length adj] at cost
    rw [m] at time
    omega
  · rw [fill.arrs_eq_of_not_mem_writtenArrs (by decide),(depthFirstSearchProg_preserves dfs).2
      inArr (by decide),keep]

end DFlat.Ram.Parts
