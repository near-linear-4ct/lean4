module

public import Groups

@[expose] public section
namespace DFlat.Ram.Parts
open GraphMinor.Compute
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Rows n} {R : Fin n → Fin n} {t : State}

def rename (R : Fin n → Fin n) (x : ℕ) :=
  if h : x < n then index R ⟨x,h⟩ else 0

def rows (R : Fin n → Fin n) (r : Rows n) (b : Fin n) : Rows (size R b) :=
  fun i => (r (vertex R b i)).map (rename R)

theorem neighbor (h : Labels G R t) (adj : IsAdjListFamily G r)
    {v : Fin n} {x : ℕ} (m : x ∈ r v) :
    ∃ w : Fin n, w.val = x ∧ G.Adj v w ∧ R w = R v ∧ rename R x = index R w := by
  have p := (adj v).1 x m
  let w : Fin n := ⟨x,p⟩
  have e := ((adj v).2.2.2 w).mp m
  exact ⟨w,rfl,e,((h.component _ _).mpr e.reachable).symm,by rw [rename,dite_eq_left p]⟩

theorem index_inj {v w : Fin n} (eq : R v = R w) (idx : index R v = index R w) : v = w := by
  have q := vertex_index R w
  have p := vertex_index R v
  unfold vertex at p q
  have pv : (group R (R v))[index R v]? = some v :=
    (List.getElem?_eq_getElem (local_lt R v)).trans (congrArg _ p)
  have pw : (group R (R w))[index R w]? = some w :=
    (List.getElem?_eq_getElem (local_lt R w)).trans (congrArg _ q)
  rw [eq,idx] at pv
  exact Option.some.inj (pv.symm.trans pw)

theorem rows_valid (h : Labels G R t) (adj : IsAdjListFamily G r) (b : Fin n) :
    IsAdjListFamily (graph R G b) (rows R r b) := by
  intro i
  have root := vertex_mem R b i
  let v := vertex R b i
  let l := rows R r b i
  have bound (y) (m : y ∈ l) : y < size R b := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,_,_,e,p⟩ := neighbor h adj hx
    rw [p,← e.trans root]
    exact local_lt _ _
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (adj v).2.1
    intro x y mx my ne eq
    obtain ⟨a,rfl,_,ea,pa⟩ := neighbor h adj mx
    obtain ⟨c,rfl,_,ec,pc⟩ := neighbor h adj my
    rw [pa,pc] at eq
    exact ne (congrArg Fin.val (index_inj (ea.trans ec.symm) eq))
  refine ⟨bound,nd,?_,?_⟩
  · have le := nd.length_le_of_subset (l₂ := List.range (size R b))
      (fun y m => List.mem_range.mpr (bound y m))
    rwa [List.length_range] at le
  · intro j
    rw [rows,List.mem_map]
    constructor
    · rintro ⟨x,m,e⟩
      obtain ⟨w,_,a,eq,p⟩ := neighbor h adj m
      have matchV : w = vertex R b j := index_inj
        ((eq.trans root).trans (vertex_mem R b j).symm)
        (p.symm.trans (e.trans (index_vertex R b j).symm))
      rw [matchV] at a
      exact a
    · intro e
      exact ⟨(vertex R b j).val,((adj _).2.2.2 _).mpr e,by simp [rename,index_vertex]⟩

theorem rows_as_list (R : Fin n → Fin n) (r : Rows n) (b : Fin n) :
    List.ofFn (rows R r b) = (group R b).map (fun u => (r u).map (rename R)) := by
  change List.ofFn ((fun u => (r u).map (rename R)) ∘ (group R b).get) = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem rows_length (R : Fin n → Fin n) (r : Rows n) (b : Fin n) :
    (entries (rows R r b)).length = degreeSum R r n b := by
  change _ = ((group R b).map r).flatten.length
  rw [entries,rows_as_list,List.length_flatten,List.length_flatten]
  simp [Function.comp_def]

theorem rows_offset (R : Fin n → Fin n) (r : Rows n) (v : Fin n) :
    offset (rows R r (R v)) (index R v) = localOffset R r v := by
  obtain ⟨l,h⟩ := split R v
  rw [offset,rows_as_list,index,count,h,← List.map_take,List.take_left,
    localOffset,degreeSum,List.length_flatten,List.length_flatten]
  simp [Function.comp_def]

theorem rows_incidence (R : Fin n → Fin n) (r : Rows n) (v : Fin n)
    (j : ℕ) (hj : j < (r v).length) :
    (entries (rows R r (R v)))[localOffset R r v+j]? = some (rename R (r v)[j]) := by
  let a := rows R r (R v)
  let i : Fin (size R (R v)) := ⟨index R v,local_lt R v⟩
  have m : a i = (r v).map (rename R) := by simp [a,i,rows,vertex_index]
  have q := row_read a i
  unfold decodeRow at q
  rw [show (encode a)[0]? = some (size R (R v)) from rfl,offset_read a _ i.isLt.le,
    show i.val+3 = i.val+1+2 from rfl,offset_read a (i.val+1) i.isLt,offset_step] at q
  simp only [Option.getD_some,entries_read,Nat.add_sub_cancel_left,m,List.length_map] at q
  have e := congrArg (fun l => l[j]?) q
  simp only [List.getElem?_take,ite_eq_left hj,List.getElem?_drop,List.getElem?_map,
    List.getElem?_eq_getElem hj,Option.map_some] at e
  rw [← rows_offset]
  exact e

end DFlat.Ram.Parts
