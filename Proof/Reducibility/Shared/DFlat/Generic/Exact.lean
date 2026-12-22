import DFlat.Generic.Seed

namespace DFlat.Trit
open Probe Trace

def ends (g : Patch) (i : Nat) := g.edges[i]?.getD (0,0)

def vertexMask (g : Patch) (row : Vec) :=
  row.foldr (fun i z => (2^(ends g i).1 ^^^ 2^(ends g i).2) ^^^ z) 0

/-- Every equation has zero endpoint boundary, and the last frontier lists
the successive edges 0-1,...,(r-2)-(r-1) in order. -/
def Faithful (g : Patch) (s : Frame) :=
  (∀ l ∈ s.rules, vertexMask g l = 0) ∧
  (∀ i ∈ List.range s.keys.length, ends g (atIdx s.keys i) = (i,i+1))

instance (g s) : Decidable (Faithful g s) := by unfold Faithful; infer_instance

variable {g : Patch} {s : Frame} {b : Basis} {w : Word} {extra : Vec}

def gradient (g : Patch) (c : Vec) (i : Nat) : Nat :=
  let e := ends g i
  (atIdx c e.1 ^^^ atIdx c e.2) - 1

theorem at_eq {i} {xs : Vec} (h : i<xs.length) : atIdx xs i = xs[i] := by
  simp [atIdx,List.getElem?_eq_getElem h]

theorem at_bang (xs : Vec) (i) : atIdx xs i = xs[i]! := by
  simp [atIdx]

private theorem good_edge {c : Vec}
    (hc : ∀ i ∈ c, i < 4)
    (he : ∀ e ∈ g.edges, (e.1<c.length ∧ e.2<c.length) ∧ c[e.1]! ≠ c[e.2]!)
    {i} (hi : i < g.edges.length) :
    let e := ends g i
    e.1 < c.length ∧ e.2 < c.length ∧
    gradient g c i + 1 = (atIdx c e.1 ^^^ atIdx c e.2) ∧ gradient g c i < 3 := by
  have h := he _ (List.getElem_mem hi)
  have u := hc _ (List.getElem_mem h.1.1)
  have v := hc _ (List.getElem_mem h.1.2)
  have ne := h.2
  simp only [← at_bang,at_eq h.1.1,at_eq h.1.2] at ne
  have ht : c[g.edges[i].1] ^^^ c[g.edges[i].2] < 4 :=
    Nat.xor_lt_two_pow (n:=2) u v
  have hn : c[g.edges[i].1] ^^^ c[g.edges[i].2] ≠ 0 := by
    intro eq
    have h' := congrArg (fun y => c[g.edges[i].1] ^^^ y) eq
    simp [← Nat.xor_assoc] at h'
    exact ne h'.symm
  unfold gradient ends
  simp only [List.getElem?_eq_getElem hi, Option.getD_some,at_eq h.1.1,at_eq h.1.2]
  exact ⟨h.1.1,h.1.2,by omega,by omega⟩

theorem gradient_model {c : Vec} (h : Checks g s b) (hf : Faithful g s)
    (hc : ∀ i ∈ c, i < 4)
    (he : ∀ e ∈ g.edges, (e.1<c.length ∧ e.2<c.length) ∧ c[e.1]! ≠ c[e.2]!) :
    model s.rules (gradient g c) := by
  constructor
  · intro i
    by_cases hi : i < g.edges.length
    · exact (good_edge hc he hi).2.2.2
    · simp [gradient,ends,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  · intro l hl
    have claim (xs : Vec) (hx : ∀ i ∈ xs, i < g.edges.length) :
        sum (gradient g c) xs = lin (atIdx c) c.length (vertexMask g xs) := by
      induction xs with
      | nil => exact (lin_zero _ _).symm
      | cons i xs ih =>
        obtain ⟨hu,hv,hg,_⟩ := good_edge hc he (hx _ List.mem_cons_self)
        simp only [sum,vertexMask,List.foldr_cons,hg]
        rw [lin_add, lin_add,lin_one _ hu,lin_one _ hv,ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
        rfl
    rw [claim l (h.2.2.2.1 l hl),hf.1 l hl,lin_zero]

theorem gradient_boundary (h : Checks g s b) (hf : Faithful g s)
    (len : w.length = g.ring) (extra : Vec) :
    s.keys.map (gradient g (colors w ++ extra)) = trits w.dropLast := by
  have hn : w ≠ [] := by have := h.1; intro e; simp [e] at len; omega
  have hlen : w.dropLast.length = s.keys.length := by
    rw [List.length_dropLast,len,← h.1,Nat.add_sub_cancel]
  rw [colors_eq hn]
  unfold trits
  apply List.ext_getElem (by simp only [List.length_map,hlen])
  intro i ha hb
  have hi : i < s.keys.length := by simpa using ha
  have hw : i < w.dropLast.length := by omega
  have he := hf.2 i (List.mem_range.mpr hi)
  rw [at_eq hi] at he
  let xs := w.dropLast.scanl (· ^^^ ·) 0
  have aux (j : Nat) (hj : j ≤ w.dropLast.length) :
      atIdx (xs ++ extra) j = (w.dropLast.take j).foldl (· ^^^ ·) 0 := by
    have lt : j < xs.length := by simp only [xs,List.length_scanl]; omega
    unfold atIdx
    rw [List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_scanl lt
  rw [List.getElem_map, List.getElem_map]
  unfold gradient
  rw [he]
  change (atIdx (xs++extra) i ^^^ atIdx (xs++extra) (i+1)) - 1 = _
  rw [aux i (by omega),aux (i+1) (by omega),List.take_succ_eq_append_getElem hw,
      List.foldl_append,List.foldl_cons,List.foldl_nil,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem initial_iff {as : List Event} (ha : legal empty as)
    (h : Checks g (as.foldl after empty) b)
    (hf : Faithful g (as.foldl after empty))
    (len : w.length = g.ring) (hw : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hc : closed w = true) :
    ((compile empty as).foldl triangleStep 1).testBit (basisCode w) = true ↔
    ∃ extra, proper g w extra = true := by
  refine ⟨initial_sound ha h len hw hc,?_⟩
  rintro ⟨cs,hp⟩
  simp only [proper,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne] at hp
  have hl : (trits w.dropLast).length = (as.foldl after empty).keys.length := by
    rw [trits,List.length_map,List.length_dropLast,len,← h.1,Nat.add_sub_cancel]
  apply (initial_relation ha _ hl (trits_valid (fun i hi => hw i ((List.dropLast_sublist w).subset hi)))).mpr
  exact ⟨_,gradient_model h hf hp.1.2 hp.2,gradient_boundary h hf len cs⟩

end DFlat.Trit
