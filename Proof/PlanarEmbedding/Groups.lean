module

public import ConnectedLabels

/-! Stable grouping by representative. Vertex and incidence counts
are maintained per representative. The old counter values are local
indices and local CSR offsets, so no per-component scan of the global
graph is needed. -/

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute
variable {n : ℕ} (R : Fin n → Fin n) (r : Rows n)

def before (k : ℕ) (b : Fin n) :=
  ((List.finRange n).take k).filter fun v => decide (R v = b)

def count (k : ℕ) (b : Fin n) := (before R k b).length

def degreeSum (k : ℕ) (b : Fin n) := ((before R k b).map r).flatten.length

def group (b : Fin n) := before R n b

def size (b : Fin n) := (group R b).length

def index (v : Fin n) := count R v.val (R v)
def localOffset (v : Fin n) := degreeSum R r v.val (R v)

theorem mem_group (b v : Fin n) : v ∈ group R b ↔ R v = b := by
  simp [group,before,List.take_of_length_le]

theorem nd_group (b : Fin n) : (group R b).Nodup :=
  List.filter_sublist.nodup ((List.take_sublist _ _).nodup (List.nodup_finRange _))

theorem step (v b : Fin n) : before R (v.val+1) b =
    before R v.val b ++ if R v = b then [v] else [] := by
  have h : v.val < (List.finRange n).length := by simp
  have e : (List.finRange n)[v.val] = v := by rw [List.getElem_finRange]; rfl
  rw [before,before,List.take_succ_eq_append_getElem h,List.filter_append,e]
  by_cases eq : R v = b <;> simp [eq]

theorem count_step (v b : Fin n) : count R (v.val+1) b =
    count R v.val b + if R v = b then 1 else 0 := by
  rw [count,count,step,List.length_append];split <;> rfl

theorem degree_step (v b : Fin n) : degreeSum R r (v.val+1) b =
    degreeSum R r v.val b + if R v = b then (r v).length else 0 := by
  rw [degreeSum,degreeSum,step,List.map_append,List.flatten_append,List.length_append]
  split <;> simp

theorem count_bound (k : ℕ) (b : Fin n) : count R k b ≤ n := by
  have h := List.length_filter_le (fun v => decide (R v = b)) ((List.finRange n).take k)
  simpa [count,before] using Nat.le_trans h (show ((List.finRange n).take k).length ≤ n by simp)

theorem degree_bound (k : ℕ) (b : Fin n) : degreeSum R r k b ≤ (entries r).length := by
  have sub : (before R k b).Sublist (List.finRange n) := List.filter_sublist.trans (List.take_sublist _ _)
  rw [entries,List.ofFn_eq_map]
  have le {a b : List (List ℕ)} (h : a.Sublist b) : a.flatten.length ≤ b.flatten.length := by
    induction h with
    | slnil => exact Nat.le_refl _
    | cons x _ ih =>
      rw [List.flatten_cons,List.length_append];omega
    | cons_cons x _ ih =>
      rw [List.flatten_cons,List.flatten_cons,List.length_append,List.length_append];omega
  exact le (sub.map r)

theorem split (v : Fin n) :
    ∃ rest, group R (R v) = before R v.val (R v) ++ v::rest := by
  have h : v.val < (List.finRange n).length := by simp
  have eq := List.take_append_drop v.val (List.finRange n)
  rw [List.drop_eq_getElem_cons h,show (List.finRange n)[v.val] = v by rw [List.getElem_finRange];rfl] at eq
  refine ⟨((List.finRange n).drop (v.val+1)).filter (fun u => decide (R u = R v)),?_⟩
  unfold group before
  rw [List.take_of_length_le (by simp)]
  have z := congrArg (List.filter (fun u => decide (R u = R v))) eq.symm
  simpa only [List.filter_append,List.filter_cons,decide_true,↓reduceIte] using z

theorem local_lt (v : Fin n) : index R v < size R (R v) := by
  obtain ⟨rest,e⟩ := split R v
  rw [index,count,size,e,List.length_append,List.length_cons];omega

theorem offset_le (v : Fin n) :
    localOffset R r v + (r v).length ≤ degreeSum R r n (R v) := by
  obtain ⟨rest,e⟩ := split R v
  change localOffset R r v + (r v).length ≤ ((group R (R v)).map r).flatten.length
  rw [localOffset,degreeSum,e,List.map_append,List.flatten_append,List.length_append,
    List.map_cons,List.flatten_cons,List.length_append]
  omega

def vertex (b : Fin n) (i : Fin (size R b)) := (group R b).get i

theorem vertex_mem (b : Fin n) (i : Fin (size R b)) : R (vertex R b i) = b :=
  (mem_group R b _).mp (List.get_mem _ _)

theorem vertex_index (v : Fin n) :
    vertex R (R v) ⟨index R v,local_lt R v⟩ = v := by
  have h := local_lt R v
  obtain ⟨rest,eq⟩ := split R v
  have z : (group R (R v))[index R v]? = some v := by
    rw [eq,index,count,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans z)

theorem index_vertex (b : Fin n) (i : Fin (size R b)) :
    index R (vertex R b i) = i.val := by
  have eq := vertex_mem R b i
  have inj : Function.Injective (vertex R b) := by
    intro j k e
    exact List.nodup_iff_injective_get.mp (nd_group R b) e
  have h : ∀ v, R v = b → ∀ j, vertex R b j = v → index R v = j.val := by
    intro v m j e
    have t := vertex_index R v
    have small := local_lt R v
    rw [m] at small
    have proof : vertex R b ⟨index R v,small⟩ = v := by subst b; exact t
    exact congrArg Fin.val (inj (proof.trans e.symm))
  exact h _ eq _ rfl

def graph (G : SimpleGraph (Fin n)) (b : Fin n) := G.comap (vertex R b)

theorem graph_connected {G : SimpleGraph (Fin n)} {t : State} (labels : Labels G R t)
    (b : Fin n) (pos : 0 < size R b) : (graph R G b).Connected := by
  have lift (u : Fin n) (eq : R u = b) : ∃ i, vertex R b i = u := by
    subst b;exact ⟨_,vertex_index R u⟩
  have reach (x y : Fin n) (p : G.Walk x y) (eq : R x = b) (i j : Fin (size R b))
      (a : vertex R b i = x) (z : vertex R b j = y) : (graph R G b).Reachable i j := by
    induction p generalizing i with
    | nil =>
      have same : i = j := List.nodup_iff_injective_get.mp (nd_group R b) (a.trans z.symm)
      exact same ▸ SimpleGraph.Reachable.refl _
    | @cons x y v e _ ih =>
      have next : R y = b := ((labels.component x y).mpr e.reachable).symm.trans eq
      obtain ⟨k,h⟩ := lift y next
      have step : (graph R G b).Adj i k := by
        change G.Adj (vertex R b i) (vertex R b k)
        rw [a,h];exact e
      exact step.reachable.trans (ih next k h z)
  let _ : Nonempty (Fin (size R b)) := ⟨⟨0,pos⟩⟩
  refine ⟨?_⟩
  intro i j
  have eq := vertex_mem R b i
  obtain ⟨walk⟩ := (labels.component _ _).mp (eq.trans (vertex_mem R b j).symm)
  exact reach _ _ walk eq _ _ rfl rfl

end DFlat.Ram.Parts
