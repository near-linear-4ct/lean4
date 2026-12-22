module

public import GraphMinor.LRPlanarity.Trim

/-! Extend the LR solver with a recovery log. Merging loses no
information needed for a satisfying assignment. TRIM removes edge
variables. Each removed edge needs one instruction, naming a surviving
variable and a relative sign, or an absolute sign if the block dies. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.LRPlanarity

abbrev Paint := ℕ → Color
abbrev Ref := Option (ℕ × Bool)

def value (c : Paint) : Ref → Color
  | none => .left
  | some (i,false) => c i
  | some (i,true) => (c i).flip

structure Instruction where
  dst : ℕ
  src : Ref
  invert : Bool

def result (c : Paint) (a : Instruction) :=
  if a.invert then (value c a.src).flip else value c a.src

def write (c : Paint) (a : Instruction) : Paint :=
  fun i => if i = a.dst then result c a else c i

def run (prog : List Instruction) (c : Paint) := prog.foldl write c

theorem untouched {p : List Instruction} {i : ℕ} (c : Paint)
    (miss : i ∉ p.map Instruction.dst) : run p c i = c i := by
  induction p generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.mem_cons,not_or] at miss
    exact (ih (write c a) miss.2).trans (ite_eq_right miss.1)

theorem last_write {p : List Instruction} {a : Instruction}
    (nd : (p.map Instruction.dst).Nodup) (m : a ∈ p) (c : Paint)
    (safe : ∀ i b, a.src = some (i,b) → i ∉ p.map Instruction.dst) :
    run p c a.dst = result c a := by
  induction p generalizing c with
  | nil => contradiction
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|t
    · rw [show run (a::l) c = run l (write c a) from rfl,untouched _ nd.1]
      simp [write]
    · have eq : value (write c x) a.src = value c a.src := by
        cases hs : a.src with
        | none => rfl
        | some ref =>
          obtain ⟨i,b⟩ := ref
          have ne : i ≠ x.dst := fun e => safe i b hs (by simp [e])
          cases b <;> simp [value,write,ne]
      have safe' : ∀ i b, a.src = some (i,b) → i ∉ l.map Instruction.dst :=
        fun i b h mi => safe i b h (by rw [List.map_cons]; exact .tail _ mi)
      exact (ih nd.2 t (write c x) safe').trans (by simp only [result,eq])

def live (d : ℕ) (b : ReturnNode) : Bool := decide (b.depth < d)
def erased (d : ℕ) (b : ReturnNode) : Bool := !live d b

/-- The first remaining left or right node of the trimmed block. -/
def reference (d : ℕ) (q : Block) : Ref :=
  match q.left.find? (live d) with
  | some b => some (b.edge,false)
  | none => (q.right.find? (live d)).map (fun b => (b.edge,true))

def sideLog (d : ℕ) (ref : Ref) (inv : Bool) (l : List ReturnNode) :=
  (l.filter (erased d)).map fun b => Instruction.mk b.edge ref inv

def blockLog (d : ℕ) (q : Block) : List Instruction :=
  sideLog d (reference d q) false q.left ++ sideLog d (reference d q) true q.right

def groups (s : Summary) : List Block := ⟨s.anchor,[]⟩ :: s.blocks

def record (d : ℕ) (s : Summary) := (groups s).flatMap (blockLog d)

theorem groupNodes (s : Summary) : (groups s).flatMap Block.nodes = s.nodes := by
  rw [groups,List.flatMap_cons,Summary.nodes]
  simp only [Block.nodes,List.append_nil]

theorem writes (d : ℕ) (s : Summary) :
    (record d s).map Instruction.dst =
      (s.nodes.filter (erased d)).map ReturnNode.edge := by
  rw [record,← groupNodes,List.filter_flatMap,List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro q _
  simp [blockLog,sideLog,Block.nodes,List.filter_append,Function.comp_def]

theorem length_record (d : ℕ) (s : Summary) :
    (record d s).length + (s.nodes.filter (live d)).length = s.nodes.length := by
  have t := congrArg List.length (writes d s)
  rw [List.length_map,List.length_map] at t
  have h := (List.filter_append_perm (live d) s.nodes).length_eq
  rw [List.length_append] at h
  rw [t, Nat.add_comm]
  exact h

variable {s : Summary} {q : Block} {d : ℕ} {c : Paint}

private theorem keep {b : ReturnNode} (valid : s.Valid) (m : b ∈ s.nodes) (h : live d b) :
    b.edge ∉ (record d s).map Instruction.dst := by
  rw [writes]
  intro p
  obtain ⟨u,mu,e⟩ := List.mem_map.mp p
  obtain ⟨mu,t⟩ := List.mem_filter.mp mu
  have nd := valid.2.2.2.2
  have eq := List.inj_on_of_nodup_map nd mu m e
  subst u
  simp [erased,h] at t

theorem group_mem (m : q ∈ groups s) {b : ReturnNode} (n : b ∈ q.nodes) :
    b ∈ s.nodes := by rw [← groupNodes]; exact List.mem_flatMap.mpr ⟨_,m,n⟩

theorem ref_in (q : Block) (d : ℕ) (i : ℕ) (b : Bool)
    (e : reference d q = some (i,b)) : ∃ u ∈ q.nodes, u.edge = i ∧ live d u := by
  unfold reference at e
  cases l : q.left.find? (live d) with
  | some u =>
    rw [l] at e
    have h := (Prod.mk.inj (Option.some.inj e)).1
    exact ⟨u,List.mem_append_left _ (List.mem_of_find?_eq_some l),h,List.find?_some l⟩
  | none =>
    rw [l] at e
    cases r : q.right.find? (live d) with
    | none => simp [r] at e
    | some u =>
      simp only [r,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      exact ⟨u,List.mem_append_right _ (List.mem_of_find?_eq_some r),e.1,List.find?_some r⟩

/-- Every output cell is a single write. Its source, if present, is
not a destination in this batch. -/
private theorem log_side (valid : s.Valid) (m : q ∈ groups s)
    (inv : Bool) (l : List ReturnNode)
    (sub : ∀ b ∈ l, b ∈ q.nodes)
    (part : ∀ a ∈ sideLog d (reference d q) inv l, a ∈ blockLog d q)
    (given : ∀ b ∈ l, live d b →
      c b.edge = if inv then (value c (reference d q)).flip else value c (reference d q)) :
    ∀ i ∈ nodeSet l, run (record d s) c i =
      if inv then (value c (reference d q)).flip else value c (reference d q) := by
  rintro _ ⟨b,mb,rfl⟩
  by_cases t : live d b
  · exact (untouched c (keep valid (group_mem m (sub b mb)) t)).trans (given b mb t)
  have ma : Instruction.mk b.edge (reference d q) inv ∈ record d s := by
    apply List.mem_flatMap.mpr
    refine ⟨q,m,part _ (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mb,?_⟩,rfl⟩)⟩
    simp [erased,t]
  have nd : ((record d s).map Instruction.dst).Nodup := by
    rw [writes]
    exact (List.filter_sublist.map _).nodup valid.2.2.2.2
  apply last_write nd ma c
  intro i b eq
  obtain ⟨u,h,rfl,hu⟩ := ref_in q d i b eq
  exact keep valid (group_mem m h) hu

private theorem orient (ext : Paint) (satisfies : q.Holds ext)
    (preserve : ∀ u ∈ q.nodes, live d u → ext u.edge = c u.edge) :
    (∀ u ∈ q.left, live d u → c u.edge = value c (reference d q)) ∧
    (∀ u ∈ q.right, live d u → c u.edge = (value c (reference d q)).flip) := by
  obtain ⟨A,B,diff,l,r⟩ := satisfies.exists_side_colors
  have rev : A = B.flip := by cases A <;> cases B <;> first | rfl | exact False.elim (diff rfl)
  have norm : B = A.flip := by cases A <;> cases B <;> first | rfl | exact False.elim (diff rfl)
  have left (u) (m : u ∈ q.left) (live : live d u) : c u.edge = A :=
    (preserve u (List.mem_append_left _ m) live).symm.trans (l _ ⟨u,m,rfl⟩)
  have right (u) (m : u ∈ q.right) (live : live d u) : c u.edge = B :=
    (preserve u (List.mem_append_right _ m) live).symm.trans (r _ ⟨u,m,rfl⟩)
  by_cases h : value c (reference d q) = A
  · rw [h,← norm]
    exact ⟨left,right⟩
  unfold reference at h
  cases ll : q.left.find? (live d) with
  | some a =>
    exact False.elim (h (by rw [ll]; exact left a (List.mem_of_find?_eq_some ll) (List.find?_some ll)))
  | none =>
    cases rr : q.right.find? (live d) with
    | some a =>
      exact False.elim (h (by
        simp only [ll,rr,Option.map_some,value]
        rw [right a (List.mem_of_find?_eq_some rr) (List.find?_some rr),← rev]))
    | none =>
      exact ⟨fun u m e => False.elim (List.find?_eq_none.mp ll u m e),
        fun u m e => False.elim (List.find?_eq_none.mp rr u m e)⟩

theorem restore (valid : s.Valid) (depth : ∀ b ∈ s.nodes, b.depth ≤ d)
    (trimmed : SummaryFormula (trim (some s) d) c) :
    s.Holds (run (record d s) c) := by
  obtain ⟨ext,old,preserve⟩ := ((trimStatement s d valid depth).1 c).mp trimmed
  have holds (q : Block) (m : q ∈ groups s) : q.Holds (run (record d s) c) := by
    have orig : q.Holds ext := by
      rcases List.mem_cons.mp m with rfl|h
      · exact ⟨old.1,by simp,by simp⟩
      · exact old.2 q h
    have p := orient (d := d) (c := c) ext orig
      (fun u mu h => preserve _ ⟨u,List.mem_filter.mpr ⟨group_mem m mu,h⟩,rfl⟩)
    have l := log_side (d := d) (c := c) valid m false q.left
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h) p.1
    have r := log_side (d := d) (c := c) valid m true q.right
      (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h) p.2
    exact ⟨fun i hi j hj => (l i hi).trans (l j hj).symm,
      fun i hi j hj => (r i hi).trans (r j hj).symm,
      fun i hi j hj => by rw [l i hi,r j hj]; exact (Color.flip_ne _).symm⟩
  exact ⟨(holds _ (.head _)).1,fun q h => holds q (.tail _ h)⟩

/-- Every destination appears exactly once, and its edge is no
longer in the summary after trimming. -/
theorem targets (valid : s.Valid) (depth : ∀ b ∈ s.nodes, b.depth ≤ d) :
    ((record d s).map Instruction.dst).Nodup ∧
    ∀ i, i ∈ (record d s).map Instruction.dst ↔
      i ∈ nodeSet s.nodes ∧ i ∉ nodeSet (summaryNodes (trim (some s) d)) := by
  have eq : nodeSet (summaryNodes (trim (some s) d)) =
      nodeSet (s.nodes.filter (live d)) := (trimStatement s d valid depth).2.1
  constructor
  · rw [writes]
    exact (List.filter_sublist.map _).nodup valid.2.2.2.2
  intro i
  rw [eq]
  constructor
  · intro m
    refine ⟨?_,?_⟩
    · rw [writes] at m
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
      exact ⟨_,(List.mem_filter.mp h).1,rfl⟩
    · rintro ⟨b,h,rfl⟩
      exact keep valid (List.mem_filter.mp h).1 (List.mem_filter.mp h).2 m
  · rintro ⟨⟨b,m,rfl⟩,miss⟩
    have bad : ¬live d b := fun h => miss ⟨_,List.mem_filter.mpr ⟨m,h⟩,rfl⟩
    rw [writes]
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨m,by simp [erased,bad]⟩,rfl⟩

theorem run_reverse (s : Summary) (d : ℕ) (valid : s.Valid) (c : Paint) :
    run (record d s).reverse c = run (record d s) c := by
  have nd : ((record d s).map Instruction.dst).Nodup := by
    rw [writes]
    exact (List.filter_sublist.map _).nodup valid.2.2.2.2
  funext i
  by_cases m : i ∈ (record d s).map Instruction.dst
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    have no (j b) (eq : a.src = some (j,b)) : j ∉ (record d s).map Instruction.dst := by
      obtain ⟨q,mq,h⟩ := List.mem_flatMap.mp ma
      have ref : reference d q = some (j,b) := by
        rcases List.mem_append.mp h with l|r
        · obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
          exact eq
        · obtain ⟨u,_,rfl⟩ := List.mem_map.mp r
          exact eq
      obtain ⟨u,hu,rfl,live⟩ := ref_in q d j b ref
      exact keep valid (group_mem mq hu) live
    rw [last_write nd ma c no]
    exact last_write (by simpa using nd) (List.mem_reverse.mpr ma) c (by simpa using no)
  · rw [untouched c m,untouched c (by simpa using m : i ∉ (record d s).reverse.map Instruction.dst)]

end DFlat.Ram.Undo
