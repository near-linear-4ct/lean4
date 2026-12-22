import RamDriverLoop

/-! The dispatcher runs finite schedules whose next local operation may
depend on the preceding child's answer. Local work is charged once per
frame, and every recursive call retains its own measured cost. -/

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Recurrence

structure Protocol (Request : Type) where
  size : Request → Nat
  ready : Nat → Request → State → Prop
  answer : Nat → Request → State → Prop

/-- The list `past` contains the sizes of preceding direct calls in
reverse order. The available budget pays for local actions only. -/
inductive Work {Request : Type} (I : Protocol Request) (h : Handlers) (w K n : Nat)
    (answer : State → Prop) : State → List Nat → Nat → Prop where
  | finish {s t : State} {past : List Nat} {fee room : Nat}
      (walk : Walk w h s t fee) (done : answer t) (fits : fee ≤ room)
      (branch : Branch K n past.reverse) : Work I h w K n answer s past room
  | finish_permuted {s t : State} {past order : List Nat} {fee room : Nat}
      (walk : Walk w h s t fee) (done : answer t) (fits : fee ≤ room)
      (schedule : past.reverse.Perm order) (branch : Branch K n order) :
      Work I h w K n answer s past room
  | child {s u : State} {past : List Nat} {fee room : Nat} {next : Request}
      (walk : Walk w h s u fee) (fits : fee ≤ room) (strict : I.size next < n)
      (start : I.ready w next u)
      (resume : ∀ v, I.answer w next v → Work I h w K n answer v (I.size next :: past) (room-fee)) :
      Work I h w K n answer s past room

private theorem perm_lift {α β : Type} (f : α → β) {xs : List α} {order : List β}
    (proof : (xs.map f).Perm order) : ∃ ys : List α, xs.Perm ys ∧ ys.map f = order := by
  generalize hg : xs.map f = image at proof
  induction proof generalizing xs with
  | nil =>
    cases xs
    · exact ⟨[],.nil,rfl⟩
    · simp at hg
  | cons head move ih =>
    cases xs with
    | nil => simp at hg
    | cons x tail =>
      obtain ⟨hx,eq⟩ := List.cons.inj hg
      obtain ⟨ys,walk,correct⟩ := ih eq
      exact ⟨x::ys,.cons x walk,by simp only [List.map_cons,hx,correct]⟩
  | swap a b rest =>
    cases xs with
    | nil => simp at hg
    | cons x tail =>
      cases tail with
      | nil => simp at hg
      | cons y tail =>
        obtain ⟨hx,left⟩ := List.cons.inj hg
        obtain ⟨hy,right⟩ := List.cons.inj left
        exact ⟨y::x::tail,.swap _ _ _,by simp only [List.map_cons,hx,hy,right]⟩
  | trans _ _ one two =>
    obtain ⟨ys,p,eq⟩ := one hg
    obtain ⟨zs,q,eq'⟩ := two eq
    exact ⟨zs,p.trans q,eq'⟩

private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  simp only [List.sum_eq_foldr]
  exact p.foldr_eq' (f := Nat.add) (fun x _ y _ z => Nat.add_left_comm y x z) 0

private theorem run_work {Request : Type} {I : Protocol Request} {h : Handlers}
    {w A K n : Nat} {answer : State → Prop} {s : State} {past : List Nat} {room : Nat}
    (work : Work I h w K n answer s past room)
    (solve : ∀ q, I.size q < n → ∀ u, I.ready w q u →
      ∃ v steps cost, Walk w h u v steps ∧ steps ≤ cost ∧
        CallTreeCost A K (I.size q) cost ∧ I.answer w q v) :
    ∃ t steps fee, ∃ children : List (Nat × Nat), Walk w h s t steps ∧ answer t ∧ fee ≤ room ∧
      steps ≤ fee + (children.map Prod.snd).sum ∧
      (∃ order, (past.reverse ++ children.map Prod.fst).Perm order ∧ Branch K n order) ∧
      ∀ p ∈ children, CallTreeCost A K p.1 p.2 := by
  induction work with
  | @finish s t past fee room walk done fits branch =>
    exact ⟨t,fee,fee,[],walk,done,fits,by simp,⟨past.reverse,by simp,branch⟩,by simp⟩
  | @finish_permuted s t past order fee room walk done fits schedule branch =>
    exact ⟨t,fee,fee,[],walk,done,fits,by simp,⟨order,by simpa using schedule,branch⟩,by simp⟩
  | @child s u past fee room next walk fits strict start resume ih =>
    obtain ⟨v,k,c,go,paid,tree,ans⟩ := solve next strict u start
    obtain ⟨t,l,localFee,children,back,done,localFits,other,branch,subtrees⟩ := ih v ans
    refine ⟨t,(fee+k)+l,fee+localFee,(I.size next,c)::children,
      (walk.append go).append back,done,by omega,?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons] at *
      omega
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons,Prod.fst]
        using branch
    · intro p mem
      rcases List.mem_cons.mp mem with rfl|known
      · exact tree
      · exact subtrees p known

/-- Each request supplies a schedule for one frame. Child requests have
the same entry and return protocol and use the same dispatcher. -/
def FrameRules {Request : Type} (I : Protocol Request) (h : Handlers) (A K : Nat) : Prop :=
  ∀ w q s, I.ready w q s →
    Work I h w K (I.size q) (I.answer w q) s [] (Recurrence.frame A (I.size q))

theorem solve {Request : Type} {I : Protocol Request} {h : Handlers} {A K : Nat}
    (rules : FrameRules I h A K) {w : Nat} {q : Request} {s : State} (ready : I.ready w q s) :
    ∃ t steps cost, Walk w h s t steps ∧ steps ≤ cost ∧
      CallTreeCost A K (I.size q) cost ∧ I.answer w q t := by
  generalize hN : I.size q = n
  induction n using Nat.strongRecOn generalizing q s with
  | ind n ih =>
    have small (p : Request) (lt : I.size p < I.size q) (u : State) (start : I.ready w p u) :
        ∃ v steps cost, Walk w h u v steps ∧ steps ≤ cost ∧ CallTreeCost A K (I.size p) cost ∧
          I.answer w p v := ih (I.size p) (lt.trans_le hN.le) start rfl
    obtain ⟨t,steps,fee,children,walk,done,fits,time,branch,trees⟩ :=
      run_work (rules w q s ready) small
    obtain ⟨order,perm,branch⟩ := branch
    simp only [List.reverse_nil,List.nil_append] at perm
    obtain ⟨arranged,same,names⟩ := perm_lift Prod.fst perm
    rw [← names] at branch
    rw [perm_sum (same.map Prod.snd)] at time
    exact ⟨t,steps,_,walk,time,hN ▸ CallTreeCost.node fits branch
      (fun p i => trees p ((same.mem_iff).mpr i)),done⟩

theorem reserve_child {K n m B cap : Nat} {ns : List Nat}
    (branch : Branch K n ns) (hk : 0 < K) (member : m ∈ ns)
    (old : Nat) (space : old+B*(2*K*n) ≤ cap) :
    old+B*n+B*(2*K*m) ≤ cap := by
  have shrink := branch.shrink hk
  have raw := List.le_sum_of_mem member
  have bound := Nat.add_le_add_right (Nat.mul_le_mul_left (2*K) raw) n
  have total := Nat.add_le_add_left (Nat.mul_le_mul_left B (bound.trans shrink)) old
  rw [Nat.mul_add] at total
  exact (by omega : old+B*n+B*(2*K*m) ≤ old+B*(2*K*n)).trans space

end DFlat.Ram.Dispatch

namespace DFlat.Recurrence

theorem CallTreeCost.increase {A B K n time : Nat} (h : CallTreeCost A K n time) (more : A ≤ B) :
    CallTreeCost B K n time := by
  induction h with
  | node fee branch _ ih =>
    exact .node (fee.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ more))) branch ih

theorem CallTreeCost.root_overhead {A B K n time cost : Nat} (h : CallTreeCost A K n time)
    (fee : cost ≤ frame B n) : CallTreeCost (A+B) K n (cost+time) := by
  cases h with
  | node localBound branch children =>
    rw [← Nat.add_assoc]
    apply CallTreeCost.node _ branch (fun p i => (children p i).increase (by omega))
    unfold frame at *
    rw [Nat.add_mul,Nat.add_mul]
    omega

end DFlat.Recurrence

namespace DFlat.Ram.Dispatch
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Plane Recurrence Physical

structure Input where
  n : Nat
  e : Nat
  f : Nat
  rotation : Rotation n e f

def Ready (p : Input) (s : State) : Prop :=
  s.regs 30 = p.n+1 ∧ Endpoints s p.rotation ∧ Arrays s p.rotation ∧ Degrees s p.rotation

def Colored (p : Input) (s : State) : Prop :=
  ∃ paint : Fin (p.n+1) → Fin 4, s.arrs outArr = List.ofFn (fun i => (paint i).val) ∧
    Outside.Coloring p.rotation.H paint

def startProgram (setup : Cmd) (h : Handlers) : Cmd := .seq setup (loop h)

/-- The root initialization allocates the shared workspace. It hands a
request to the same dispatcher that subsequent calls use. -/
def Launch {Request : Type} (I : Protocol Request) (setup : Cmd) (B c : Nat) : Prop :=
  ∀ p : Input, p.rotation.Triangulated → ∀ w s, wordSize c (p.n+1) ≤ w → Ready p s →
    ∃ q a time cap, I.size q = p.n+1 ∧ Exec w setup s a time ∧
      time+10 ≤ Recurrence.frame B (p.n+1) ∧ 2 < 2^w ∧ I.ready w q a ∧
      ∀ u, I.answer w q u → u.regs phase = 1 ∧ held cap [] u ∧ Colored p u

theorem tree_spec {Request : Type} {I : Protocol Request} {h : Handlers} {setup : Cmd}
    {A B K c : Nat} (rules : FrameRules I h A K) (launch : Launch I setup B c) :
    Physical.TriangulationTreeSpec (startProgram setup h) (A+B) K c := by
  intro n e f R _ tri w width s order ends arrays degrees
  let p : Input := ⟨n,e,f,R⟩
  obtain ⟨q,a,fee,cap,size,init,bill,wide,ready,finish⟩ :=
    launch p tri w s width ⟨order,ends,arrays,degrees⟩
  obtain ⟨u,ticks,cost,walk,covered,tree,answer⟩ := solve rules ready
  obtain ⟨phaseU,stack,paint⟩ := finish u answer
  have close := close_loop walk phaseU stack wide
  have root : CallTreeCost (A+B) K (n+1) (fee+10+cost) :=
    (size ▸ tree).root_overhead bill
  exact ⟨u.setReg phase 2,fee+(ticks+10),_,init.seq close,by omega,root,paint⟩

theorem target {Request : Type} {I : Protocol Request} {h : Handlers} {setup : Cmd}
    {A B K c : Nat} (hk : 0 < K) (hc : 1 ≤ c)
    (rules : FrameRules I h A K) (launch : Launch I setup B c) : DFlat.Ram.HasNLogNFourColoringAlgorithm :=
  Physical.target_of_triangulation_tree hk hc (tree_spec rules launch)

end DFlat.Ram.Dispatch
