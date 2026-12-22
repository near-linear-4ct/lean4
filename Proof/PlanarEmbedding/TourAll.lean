module

public import TourBack

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam GraphMinor.LRPlanarity
open GraphMinor.LRPlanarity.SearchTree Undo

variable {n : ℕ} [NeZero n] {M w : ℕ} {s : Search} {m a b : State} {sign : Arc n → Color}
  {G : SimpleGraph (Fin n)} {v : Fin n} {history l : List ℕ}

theorem tour_segment (ctx : Context w M G s sign m) (k : ℕ)
    (fuel : n ≤ (s.forest n).depth v + k)
    (h : Cursor M m s sign v (ptr (RowsAt s sign v)) history a)
    (fresh : ∀ i ∈ visits s sign k v, i ∉ history) :
    ∃ b, Segment w a b (40*(visits s sign k v).length) ∧
      Cursor M m s sign v 0 (history ++ onlyBack s (visits s sign k v)) b := by
  induction k generalizing a v history with
  | zero =>
    have := depth_lt ctx.facts.dfs v
    omega
  | succ k subtree =>
    have suffix (l : List ℕ) (part : l.IsSuffix (RowsAt s sign v))
        (u : State) (past : List ℕ) (p : Cursor M m s sign v (ptr l) past u)
        (disjoint : ∀ j ∈ l.flatMap (branch s sign k), j ∉ past) :
        ∃ b, Segment w u b (40*(l.flatMap (branch s sign k)).length) ∧
          Cursor M m s sign v 0 (past ++ onlyBack s (l.flatMap (branch s sign k))) b := by
      induction l generalizing u past with
      | nil =>
        exact ⟨_,(Segment.refl _ _).le (Nat.zero_le _),by simpa [onlyBack,ptr] using p⟩
      | cons i l ih =>
        have sub : l.IsSuffix (RowsAt s sign v) := List.IsSuffix.trans ⟨[i],rfl⟩ part
        have nodup : ((i::l).flatMap (branch s sign k)).Nodup := by
          obtain ⟨pre,eq⟩ := part
          have := (visits_spec ctx.facts sign (k+1) v).1
          change ((RowsAt s sign v).flatMap (branch s sign k)).Nodup at this
          rw [← eq,List.flatMap_append] at this
          exact (List.nodup_append.mp this).2.1
        rw [List.flatMap_cons] at nodup disjoint ⊢
        have far (j) (m : j ∈ l.flatMap (branch s sign k)) :
            j ∉ past ++ onlyBack s (branch s sign k i) := by
          intro hj
          rcases List.mem_append.mp hj with o|o
          · exact disjoint _ (List.mem_append_right _ m) o
          · exact (List.nodup_append.mp nodup).2.2 j (List.mem_filter.mp o).1 j m rfl
        have step :
            ∃ y, Segment w u y (40*(branch s sign k i).length) ∧
              Cursor M m s sign v (ptr l) (past ++ onlyBack s (branch s sign k i)) y := by
          cases t : (s.edges[i]!).tree with
          | false =>
            have absent : i ∉ past := disjoint _ (List.mem_append_left _ (.head _))
            simpa [branch,onlyBack,t] using target_step ctx p part t absent
          | true =>
            obtain ⟨hi,src⟩ := ((ctx.facts.row sign v).2 i).mp (part.subset (.head _))
            have par := (((ctx.facts.record hi).2.2).resolve_right
              (fun e => Bool.noConfusion (e.1.symm.trans t))).2.1
            have depth := depth_of_parent ctx.facts.dfs par
            rw [src] at depth
            obtain ⟨z,desc,zz⟩ := descend_step ctx p part t
            have avail : ∀ j ∈ visits s sign k (arcOfIdx n s i).2, j ∉ past := by
              intro j mj
              apply disjoint
              exact List.mem_append_left _ (by simp [branch,t,mj])
            obtain ⟨y,mid,yy⟩ := subtree (by omega) zz avail
            obtain ⟨x,asc,xx⟩ := ascend_step ctx yy part t
            refine ⟨x,((desc.trans mid).trans asc).le ?_,?_⟩
            · simp [branch,t];omega
            · simpa [branch,t,onlyBack] using xx
        obtain ⟨y,middle,q⟩ := step
        obtain ⟨z,final,pz⟩ := ih sub y _ q far
        refine ⟨z,(middle.trans final).le ?_,?_⟩
        · rw [List.length_append,Nat.mul_add]
        · simpa only [onlyBack,List.filter_append,List.append_assoc] using pz
    exact suffix _ (List.suffix_refl _) a history h fresh

end DFlat.Ram.Flex
