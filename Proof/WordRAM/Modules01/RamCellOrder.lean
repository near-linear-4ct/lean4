import RamChildGroups
import DFlat.Plane.CellDown
import DFlat.Plane.CellTime

/-! The physical edge order gives the postorder of the cells, with
the root cell appended. Its reverse is the order used to paste colors. -/
namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar Recurrence.Tree

variable {n e f : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))} {s : State}

private theorem Ordered.has_key (o : Ordered G ds s) (key : Option (Label ds)) :
    ∃ c ∈ o.cells, c.key = key := by
  cases key with
  | none => exact o.decomposition.root_cell_exists
  | some i => exact o.decomposition.child_cell_exists i

noncomputable def Ordered.cellFor (o : Ordered G ds s) (key : Option (Label ds)) : Part n ds :=
  (o.has_key key).choose

theorem Ordered.cellFor_mem (o : Ordered G ds s) (key : Option (Label ds)) :
    o.cellFor key ∈ o.cells := (o.has_key key).choose_spec.1

@[simp] theorem Ordered.cellFor_key (o : Ordered G ds s) (key : Option (Label ds)) :
    (o.cellFor key).key = key := (o.has_key key).choose_spec.2

noncomputable def Ordered.cellPostorder (o : Ordered G ds s) : List (Part n ds) :=
  o.output.output.map (fun i => o.cellFor (some (ringAt ds i))) ++ [o.cellFor none]

private theorem ring_id_inj (nd : ds.Nodup) : Function.Injective (ringAt ds) := by
  intro i j eq
  exact nd.get_inj_iff.mp (congrArg Subtype.val eq)

private theorem ring_ids (nd : ds.Nodup) : ((List.finRange ds.length).map (ringAt ds)).Perm ds.attach := by
  have att : ds.attach.Nodup := by
    rw [← List.attach_map_subtype_val ds] at nd
    exact (List.pairwise_map.mp nd).imp (fun h e => h (congrArg Subtype.val e))
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (ring_id_inj nd)) att).mpr
  intro i
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp i.property
  exact ⟨fun _ => List.mem_attach _ _,fun _ => List.mem_map.mpr
    ⟨⟨j,hj⟩,List.mem_finRange _,Subtype.ext eq⟩⟩

private theorem disjoint_rings_nodup (o : Ordered G ds s) (apart : Apart G ds) : ds.Nodup := by
  apply List.Pairwise.imp_of_mem _ apart
  intro a b ha _ far eq
  subst b
  let i : Label ds := ⟨a,ha⟩
  obtain ⟨x,hx⟩ := o.domains.first i
  have m : x ∈ a.map G.tail := (o.decomposition.boundary i) ▸ hx
  exact (far x x m m).1 rfl

theorem Ordered.ring_id_injective (o : Ordered G ds s) (apart : Apart G ds) :
    Function.Injective (ringAt ds) := ring_id_inj (disjoint_rings_nodup o apart)

theorem Ordered.cell_postorder_perm (o : Ordered G ds s) (apart : Apart G ds) :
    o.cellPostorder.Perm o.cells := by
  have chooseCells : (o.cells.map fun c => o.cellFor c.key) = o.cells := by
    conv_rhs => rw [← List.map_id o.cells]
    apply List.map_congr_left
    intro c hc
    obtain ⟨i,hi,first⟩ := List.mem_iff_getElem.mp (o.cellFor_mem c.key)
    obtain ⟨j,hj,last⟩ := List.mem_iff_getElem.mp hc
    have eq : (o.cells.map fun c => c.key)[i]'(by simpa using hi) =
        (o.cells.map fun c => c.key)[j]'(by simpa using hj) := by
      simp only [List.getElem_map,first,last,o.cellFor_key]
    have equal := (o.decomposition.keys_nodup apart).getElem_inj.mp eq
    subst j
    exact first.symm.trans last
  have ids := (o.all.map (ringAt ds)).trans (ring_ids (disjoint_rings_nodup o apart))
  have keyOrder : ((o.output.output.map fun i => some (ringAt ds i)) ++ [none]).Perm
      (o.cells.map fun c : Part n ds => c.key) := by
    have rings := ids.map some
    rw [List.map_map] at rings
    exact ((rings.append_right [none]).trans (List.perm_append_comm)).trans o.decomposition.keys_perm.symm
  have result := keyOrder.map o.cellFor
  simpa [Ordered.cellPostorder,List.map_map,Function.comp_def,chooseCells] using result

theorem Ordered.cell_postorder_pairs (o : Ordered G ds s) (tri : G.Triangulated)
    (obs : ∀ l ∈ ds, G.Obstructing l) (free : ∀ l ∈ ds, G.Chordless l) (apart : Apart G ds) :
    o.cellPostorder.Pairwise (fun a b => ∀ i ∈ a.kids, b.key ≠ some i) := by
  unfold Ordered.cellPostorder
  rw [List.pairwise_append]
  refine ⟨List.pairwise_map.mpr ?_,by simp,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier a kid key
    let c := o.cellFor (some (ringAt ds o.output.output[i]))
    let later := o.cellFor (some (ringAt ds o.output.output[j]))
    have same : ringAt ds o.output.output[j] = a := Option.some.inj
      ((o.cellFor_key _).symm.trans key)
    obtain ⟨z,owns,off,_,_⟩ := o.decomposition.cell_representative tri obs free apart
      (o.cellFor_mem (some (ringAt ds o.output.output[i])))
    have labels := (o.names c (o.cellFor_mem _) z owns off).2
    have parent : o.labels.root z = o.tree.parent o.output.output[j] :=
      (labels _).2.mpr (same.symm ▸ kid)
    have child : o.labels.root z = o.tree.child o.output.output[i] :=
      (labels _).1.mpr (o.cellFor_key _)
    have laterFirst := o.earlier ⟨j,hj⟩ ⟨i,hi⟩ (parent.symm.trans child)
    exact (Nat.not_lt_of_ge earlier.le) laterFirst
  · intro a _ b hb i _
    obtain rfl := List.mem_singleton.mp hb
    simp

theorem Ordered.cell_postorder_time (o : Ordered G ds s) (apart : Apart G ds)
    {K : ℕ} (many : n+1 ≤ K*ds.length) (size cost : Part n ds → ℕ)
    (fits : ∀ c ∈ o.cells, size c ≤ ceiling o.domains.rim c) :
    CellTime o.domains K o.cells o.cellPostorder size cost :=
  o.decomposition.cell_time many size cost fits (o.cell_postorder_perm apart)

end DFlat.Ram.Peel
