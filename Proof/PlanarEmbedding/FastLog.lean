module

public import Undo

/-! A linear-work form of the trim log. A full summary may have
many surviving nodes. Scan only the maximal erased prefix on each
side and stop after the first block with a survivor. -/

@[expose] public section
namespace DFlat.Ram.Undo
open GraphMinor.LRPlanarity

def prefixLog (d : ℕ) (src : Ref) (inv : Bool) (l : List ReturnNode) :=
  (l.takeWhile (erased d)).map fun b => Instruction.mk b.edge src inv

def scan (d : ℕ) : List Block → List Instruction
  | [] => []
  | q::rest =>
    let src := reference d q
    let now := prefixLog d src false q.left ++ prefixLog d src true q.right
    now ++ if src.isSome then [] else scan d rest

def fastRecord (d : ℕ) (s : Summary) :=
  (if s.least = d then prefixLog d none false s.anchor else []) ++ scan d s.blocks

private theorem prefix_eq {l : List ReturnNode} (ord : OrderedNodes l)
    (d : ℕ) (src : Ref) (inv : Bool) : prefixLog d src inv l = sideLog d src inv l := by
  unfold prefixLog sideLog
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    rw [List.takeWhile_cons,List.filter_cons]
    by_cases e : erased d a
    · simp [e,ih tail]
    · have miss : ∀ u ∈ l, ¬erased d u := by
        intro u m
        have := first u m
        simp [erased,live] at e ⊢
        omega
      simp [e,List.filter_eq_nil_iff.mpr miss]

private theorem ref_some {q : Block} {d : ℕ} :
    (reference d q).isSome ↔ ∃ u ∈ q.nodes, live d u := by
  constructor
  · intro ok
    obtain ⟨⟨i,b⟩,eq⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨u,m,_,h⟩ := ref_in _ _ _ _ eq
    exact ⟨u,m,h⟩
  · rintro ⟨u,m,t⟩
    unfold reference
    cases l : q.left.find? (live d) with
    | some a => rfl
    | none =>
      cases r : q.right.find? (live d) with
      | some a => rfl
      | none =>
        exact False.elim ((List.mem_append.mp m).elim
          (fun p => List.find?_eq_none.mp l _ p t)
          (fun p => List.find?_eq_none.mp r _ p t))

private theorem no_log {d : ℕ} {q : Block} (small : ∀ u ∈ q.nodes, u.depth < d) :
    blockLog d q = [] := by
  have left : q.left.filter (erased d) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun u m => by simp [erased,live,small u (List.mem_append_left _ m)]
  have right : q.right.filter (erased d) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun u m => by simp [erased,live,small u (List.mem_append_right _ m)]
  simp [blockLog,sideLog,left,right]

def Stack (l : List Block) : Prop :=
  (∀ q ∈ l, q.nodes ≠ [] ∧ OrderedNodes q.left ∧ OrderedNodes q.right) ∧
    l.Pairwise (fun a b => ∀ x ∈ a.nodes, ∀ y ∈ b.nodes, y.depth ≤ x.depth)

private theorem scan_eq (d : ℕ) {l : List Block} (valid : Stack l) :
    scan d l = l.flatMap (blockLog d) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have h := valid.1 q (.head _)
    obtain ⟨top,pair⟩ := List.pairwise_cons.mp valid.2
    have tail : Stack l := ⟨fun b m => valid.1 b (.tail _ m),pair⟩
    rw [scan,List.flatMap_cons]
    dsimp only
    rw [prefix_eq h.2.1,prefix_eq h.2.2]
    by_cases stop : (reference d q).isSome
    · obtain ⟨x,m,sm⟩ := ref_some.mp stop
      have t : x.depth < d := of_decide_eq_true sm
      have z : l.flatMap (blockLog d) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨b,mb,n⟩ := List.mem_flatMap.mp ha
        rw [no_log (fun y hy => Nat.lt_of_le_of_lt (top b mb x m y hy) t)] at n
        contradiction
      rw [ite_eq_left stop,z]
      rfl
    · rw [ite_eq_right stop,ih tail]
      rfl

theorem fast_eq (s : Summary) (d : ℕ) (valid : s.Valid) (depth : ∀ b ∈ s.nodes, b.depth ≤ d) :
    fastRecord d s = record d s := by
  have st : Stack s.blocks :=
    ⟨fun q m => ⟨(valid.2.2.1 _ m).1,(valid.2.2.1 _ m).2.1,(valid.2.2.1 _ m).2.2.1⟩,
      valid.2.2.2.1⟩
  rw [fastRecord,scan_eq d st,record,groups,List.flatMap_cons]
  congr 1
  have aord : OrderedNodes s.anchor := by
    have nd := valid.2.2.2.2
    rw [Summary.nodes,List.map_append,List.nodup_append] at nd
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp nd.1)
    intro a b ma mb _
    rw [valid.2.1 a ma,valid.2.1 b mb]
  by_cases gone : s.least = d
  · have no : s.anchor.find? (live d) = none := by
      apply List.find?_eq_none.mpr
      exact fun a m => by simp [live,valid.2.1 a m,gone]
    rw [ite_eq_left gone,prefix_eq aord]
    simp [blockLog,reference,no,sideLog]
  · rw [ite_eq_right gone]
    symm
    apply no_log
    intro b m
    have h : b ∈ s.anchor := by simpa [Block.nodes] using m
    have := depth _ (List.mem_append_left _ h)
    have := valid.2.1 _ h
    omega

/-- Upper bound on the number of node and block probes. Each side
is read at most twice, first to find a witness, then to emit records.
Include the terminating probe of each scan. -/
def probes (d : ℕ) : List Block → ℕ
  | [] => 1
  | q::l =>
    let a := (q.left.takeWhile (erased d)).length + (q.right.takeWhile (erased d)).length
    2*a+5 + if (reference d q).isSome then 0 else probes d l

private theorem take_full {l : List ReturnNode} {d : ℕ} (ok : ∀ x ∈ l, ¬live d x) :
    l.takeWhile (erased d) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have m : erased d x = true := by simp [erased,ok x (.head _)]
    rw [List.takeWhile_cons,ite_eq_left m,ih (fun y hy => ok y (.tail _ hy))]

theorem scan_probes (d : ℕ) {l : List Block} (valid : Stack l) :
    probes d l ≤ 7*(scan d l).length+5 := by
  induction l with
  | nil => simp [probes,scan]
  | cons q l ih =>
    have h := valid.1 q (.head _)
    have tail : Stack l :=
      ⟨fun b m => valid.1 b (.tail _ m),(List.pairwise_cons.mp valid.2).2⟩
    have := ih tail
    rw [probes,scan]
    by_cases stop : (reference d q).isSome
    · simp only [stop,↓reduceIte,List.length_append,prefixLog,List.length_map,List.length_nil]
      omega
    · have no : ¬∃ u ∈ q.nodes, live d u := fun e => stop (ref_some.mpr e)
      have a : q.left.takeWhile (erased d) = q.left := by
        exact take_full (fun x m e => no ⟨x,List.mem_append_left _ m,e⟩)
      have b : q.right.takeWhile (erased d) = q.right := by
        exact take_full (fun x m e => no ⟨x,List.mem_append_right _ m,e⟩)
      have pos := List.length_pos_iff.mpr h.1
      rw [Block.nodes,List.length_append] at pos
      simp only [ite_eq_right stop,List.length_append,prefixLog,List.length_map,a,b]
      omega

def totalProbes (d : ℕ) (s : Summary) :=
  1 + (if s.least = d then s.anchor.length else 0) + probes d s.blocks

theorem probes_le (s : Summary) (d : ℕ) (valid : s.Valid) :
    totalProbes d s ≤ 7*(fastRecord d s).length+6 := by
  have st : Stack s.blocks :=
    ⟨fun q m => ⟨(valid.2.2.1 _ m).1,(valid.2.2.1 _ m).2.1,(valid.2.2.1 _ m).2.2.1⟩,
      valid.2.2.2.1⟩
  have h := scan_probes d st
  by_cases eq : s.least = d
  · have t : s.anchor.takeWhile (erased d) = s.anchor := by
      apply take_full
      intro u m
      simp [live,valid.2.1 u m,eq]
    simp only [totalProbes,fastRecord,eq,↓reduceIte,List.length_append,prefixLog,
      List.length_map,t]
    omega
  · simp only [totalProbes,fastRecord,ite_eq_right eq,List.nil_append]
    omega

end DFlat.Ram.Undo
