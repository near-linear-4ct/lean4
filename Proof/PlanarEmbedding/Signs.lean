module

public import RamGeometry

/-! Read the signed outgoing bits directly from the physical LR result.
An outgoing tree edge looks up its child's saved representative. Other
outgoing edges use their own assignment. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity Undo
variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {s : Search} {x : List ℕ}

def Represented (t : State) (s : Search) (sign : Arc n → Color) : Prop :=
  ∀ i, i < s.edges.size →
    ∃ j, (if s.edges[i]!.tree then (t.arrs 203)[s.edges[i]!.target]? else some i) = some j ∧
    (t.arrs outArr)[j]? = some (bit (sign (arcOfIdx n s i)))

theorem read_signs (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s)
    {t : State} {M : ℕ} {c : Coloring n}
    (hints : Hints M G s s.postorder t)
    (blank : (t.arrs outArr)[M]? = some 0)
    (cells : ∀ i, i < s.edges.size → ∀ u v : Fin n,
      s.edges[i]!.source = u.val → s.edges[i]!.target = v.val →
      (t.arrs outArr)[i]? = some (bit (c (u,v)))) :
    ∃ sign, MaxSigns (s.forest n) G c sign ∧ Represented t s sign := by
  have adj : GraphMinor.Compute.IsAdjListFamily G (rowView n x) := h.rows
  obtain ⟨a,ea,inv,all⟩ := depthFirstSearch_spec adj
  obtain rfl := Option.some.inj (ea.symm.trans eq)
  have mem (v : Fin n) : v.val ∈ a.postorder.reverse := by
    have := (inv.visited_iff v).mp (all v v.isLt)
    simpa using this
  have per (v : Fin n) : ∃ q, FitsSlot G a v.val q ∧ (t.arrs 203)[v.val]? = some (hint M q) := by
    obtain ⟨q,p,m⟩ := hints _ (mem v)
    refine ⟨q,⟨p.1,?_⟩,m⟩
    intro _ u w x e
    have r := p.2 u w x e
    exact ⟨r.sub_back,r.nodes_wf,r.nodes_eq,r.none_iff,r.some_spec⟩
  choose z slots atZ using per
  have repr (u v : Fin n) (e : (a.forest n).TreeEdge (u,v)) :=
    (slots v).2 u v rfl e
  have signs := signs_from_summaries adj inv all z c repr
  refine ⟨_,signs,?_⟩
  change Represented t a (useMax a z c)
  have read (i) (hi : i < a.edges.size) :
      (t.arrs outArr)[i]? = some (bit (c (arcOfIdx n a i))) :=
    cells i hi _ _ (arcOfIdx_fst_val inv hi).symm (arcOfIdx_snd_val inv hi).symm
  intro i hi
  let e := arcOfIdx n a i
  rcases arcOfIdx_tree_or_back adj inv all hi with ⟨tr,edge⟩|⟨tr,edge⟩
  · have test : (a.forest n).parent e.2 = some e.1 := edge
    refine ⟨hint M (z e.2),?_,?_⟩
    · rw [tr,ite_eq_left rfl,← arcOfIdx_snd_val inv hi]
      exact atZ _
    · have rep := repr _ _ edge
      change _ = some (bit (useMax a z c e))
      rw [useMax,ite_eq_left test]
      cases hz : z e.2 with
      | none => exact blank
      | some sum =>
        change SummaryRep n G a (z e.2) _ at rep
        rw [hz] at rep
        have m := (deepest sum (rep.some_spec _ rfl).1).1
        exact read _ (rep.nodes_wf _ m).1
  · have no : ¬(a.forest n).TreeEdge e := SearchTree.not_treeEdge_of_backEdge
      (inv.isDFS_of_nil all) edge
    refine ⟨i,by simp [tr],?_⟩
    unfold Forest.TreeEdge at no
    change _ = some (bit (useMax a z c e))
    rw [useMax,ite_eq_right no]
    exact read _ hi

end DFlat.Ram.Flex
