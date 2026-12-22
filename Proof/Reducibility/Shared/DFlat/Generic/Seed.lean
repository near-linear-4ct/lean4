import DFlat.Generic.Xor
import DFlat.Game

/-! Witnesses that the frontier program covers the correct patch.
Every nonzero difference on a patch edge must be justified by the
equations actually introduced by the program. -/
namespace DFlat.Trit
open Probe Trace

structure Basis where
  /-- Edge masks whose XORs recover the inner vertex colors. -/
  inside : List Nat
  /-- At edge i these indices of rows certify the sum of the two endpoint
  expressions differs from the i-th edge variable by a sum of equations. -/
  combinations : List Vec

def labels (s : Frame) (b : Basis) := boundaryMasks s.keys ++ b.inside

def atIdx (v : List Nat) (i : Nat) := v[i]?.getD 0

def Checks (g : Patch) (s : Frame) (b : Basis) :=
  s.keys.length+1=g.ring ∧ b.inside.length=g.inner ∧
  (∀ i ∈ s.keys, i<g.edges.length) ∧
  (∀ l ∈ s.rules, ∀ i ∈ l, i<g.edges.length) ∧
  ∀ i ∈ List.range g.edges.length,
    let edge := g.edges[i]?.getD (0,0)
    let v := labels s b
    edge.1 < v.length ∧ edge.2 < v.length ∧
      (atIdx v edge.1 ^^^ atIdx v edge.2) =
        (2^i ^^^ combine s.rules (b.combinations[i]?.getD []))

instance (g s b) : Decidable (Checks g s b) := by
  unfold Checks
  infer_instance

variable {g : Patch} {s : Frame} {b : Basis} {f : Values} {w : Word}

theorem basis_proper (h : Checks g s b) (hf : model s.rules f) :
    let c := (labels s b).map (lin (values f) g.edges.length)
    (∀ i ∈ c, i<4) ∧ ∀ e ∈ g.edges, e.1<c.length ∧ e.2<c.length ∧ c[e.1]! ≠ c[e.2]! := by
  let v := labels s b
  let F := lin (values f) g.edges.length
  constructor
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact lin_lt (fun j _ => by have := hf.1 j; unfold values; omega) _
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    have h' := h.2.2.2.2 i (List.mem_range.mpr hi)
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at h'
    obtain ⟨hu,hv,eq⟩ := h'
    refine ⟨by simpa only [List.length_map],by simpa only [List.length_map],?_⟩
    have read (j) (hj : j < v.length) : (v.map F)[j]! = F (atIdx v j) := by
      simp [atIdx,List.getElem?_eq_getElem hj]
    have hc := congrArg F eq
    unfold F at hc
    rw [lin_add,lin_add,lin_one _ hi,combine_zero hf.2 h.2.2.2.1,Nat.xor_zero] at hc
    intro hn
    rw [read _ hu, read _ hv] at hn
    unfold F v at hn
    rw [hn,Nat.xor_self] at hc
    exact Nat.succ_ne_zero _ hc.symm

def trits (w : Word) := w.map (· - 1)
def basisCode (w : Word) := enc (trits w.dropLast)

theorem trits_valid (hw : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) : valid (trits w) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := hw _ hi
  omega

theorem colors_eq (hw : w ≠ []) :
    colors w = w.dropLast.scanl (· ^^^ ·) 0 := by
  have h := List.dropLast_concat_getLast hw
  unfold colors
  conv => lhs; arg 1; arg 3; rw [← h]
  rw [List.scanl_append]
  simp [List.scanl_cons]

theorem diff_eq {keys : Vec} (hw : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3)
    (he : keys.map f = trits w.dropLast) :
    keys.map (values f) = w.dropLast := by
  have e : keys.map (values f) = (keys.map f).map (·+1) := by
    simp [values,Function.comp_def]
  rw [e,he,trits,List.map_map]
  have eq : w.dropLast.map (fun a => a-1+1) = w.dropLast.map id := by
    apply List.map_congr_left
    intro x hx
    have hv := hw x ((List.dropLast_sublist w).subset hx)
    exact Nat.sub_add_cancel (by omega)
  simpa [Function.comp_def] using eq

theorem patch_sound (h : Checks g s b) (hf : model s.rules f)
    (len : w.length = g.ring) (hw : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3)
    (hc : closed w = true) (he : s.keys.map f = trits w.dropLast) :
    ∃ extra, proper g w extra = true := by
  have hn : w ≠ [] := by have := h.1; intro e; simp [e] at len; omega
  obtain ⟨c1,c2⟩ := basis_proper h hf
  unfold labels at c1 c2
  rw [List.map_append,boundary_eval h.2.2.1,diff_eq hw he,← colors_eq hn] at c1 c2
  refine ⟨b.inside.map (lin (values f) g.edges.length),?_⟩
  simp only [proper,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.length_map,
    bne_iff_ne,decide_eq_true_eq]
  exact ⟨⟨⟨⟨len,hc⟩,h.2.1⟩,c1⟩,fun e he =>
    ⟨⟨(c2 e he).1,(c2 e he).2.1⟩,(c2 e he).2.2⟩⟩

theorem initial_sound {as : List Event} (ha : legal empty as)
    (h : Checks g (as.foldl after empty) b)
    (len : w.length = g.ring) (hw : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3)
    (hc : closed w = true)
    (bit : ((compile empty as).foldl triangleStep 1).testBit (basisCode w) = true) :
    ∃ extra, proper g w extra = true := by
  have hl : (trits w.dropLast).length = (as.foldl after empty).keys.length := by
    have := h.1
    rw [trits,List.length_map,List.length_dropLast,len,← this]; omega
  obtain ⟨f,hf,e⟩ := (initial_relation ha _ hl
    (trits_valid (fun i hi => hw i ((List.dropLast_sublist w).subset hi)))).mp bit
  exact patch_sound h hf len hw hc e

end DFlat.Trit
