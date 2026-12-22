module

public import RamPlanar
public import GraphMinor.Compute.PlanarityProved
public import GraphMinor.LRPlanarity.Statements
public import Mathlib.GroupTheory.Perm.List
import GraphMinor.LRPlanarity.Search
import GraphMinor.LRPlanarity.Solver
import GraphMinor.LRPlanarity.Alignment
import GraphMinor.LRPlanarity.Sufficiency
import GraphMinor.LRPlanarity.ContourSigned
import GraphMinor.LRPlanarity.ContourFork
import GraphMinor.LRPlanarity.Necessity
import GraphMinor.LRPlanarity.ContourTree

/-! From the single array to the LR characterization, then from a
nonalternating signed contour to the local neighbor orders. The RAM test
stores its Boolean result in register 35. It does not return the coloring
of the back edges that occurs in the mathematical equivalence. -/

@[expose] public section
namespace DFlat.Ram
open GraphMinor GraphMinor.Compute GraphMinor.LRPlanarity

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : List ℕ}

/-- Logical row view of the input. -/
def rowView (n : ℕ) (x : List ℕ) : Rows n := fun i => decodeRow x i.val

theorem lr_iff {r : Rows n} (valid : IsAdjListFamily G r) :
    lrTest r = true ↔ Planar G := by
  obtain ⟨s,eq,dfs⟩ := searchStatement n G r valid
  rw [solverStatement n G r s valid eq]
  constructor
  · rintro ⟨color,fork,align⟩
    exact sufficiencyStatement_of signedContour_proved n G _ color dfs fork align
  · intro p
    exact (weakAlignment_proved n G _ dfs).mp
      (necessityStatement_of contourFork_proved n G _ dfs p)

theorem CSR.lr_pass (h : CSR G x) (p : Planar G) : lrTest (rowView n x) = true :=
  (lr_iff h.rows).mpr p

def Signed (G : SimpleGraph (Fin n)) (T : Forest n) (color : Coloring n) : Prop :=
  let order := signedContourOrder T G color
  T.IsDFS G ∧ T.ForkConstraints G color ∧ T.WeakAlignment G color ∧
  ValidContourOrder T G order ∧ IsPortWord T G (contourWord T order) ∧
  Nonalternating (contourWord T order)

theorem CSR.signed (h : CSR G x) (p : Planar G) :
    ∃ (s : Search) (color : Coloring n),
      depthFirstSearch (List.ofFn (rowView n x)).toArray = some s ∧ Signed G (s.forest n) color := by
  obtain ⟨s,eq,dfs⟩ := searchStatement n G (rowView n x) h.rows
  obtain ⟨color,fork,align⟩ :=
    (solverStatement n G (rowView n x) s h.rows eq).mp (h.lr_pass p)
  exact ⟨s,color,eq,dfs,fork,align,signedContour_proved n G _ color dfs fork align⟩

/-- Decode an incidence, with source and target ports using opposite
ends of the oriented back edge. -/
def neighbor : ContourEvent n → Fin n
  | .child w => w
  | .port ⟨(_,v),true⟩ => v
  | .port ⟨(u,_),false⟩ => u

/-- Restore the parent at the cut of each local rotation. -/
def localOrder (T : Forest n) (order : ContourOrder n) (v : Fin n) : List (Fin n) :=
  (T.parent v).toList ++ (order v).map neighbor

private def event (T : Forest n) (v w : Fin n) : ContourEvent n :=
  if T.parent w = some v then .child w
  else if T.depth w < T.depth v then .port ⟨(v,w),true⟩ else .port ⟨(w,v),false⟩

variable {T : Forest n} {order : ContourOrder n}

private theorem unique_event (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (v : Fin n) (a : ContourEvent n) (m : a ∈ order v) :
    G.Adj v (neighbor a) ∧ T.parent v ≠ some (neighbor a) ∧ event T v (neighbor a) = a := by
  have t := ((ok v).2 a).mp m
  rcases a with w | ⟨⟨u,w⟩,_|_⟩
  · change T.parent w = some v at t
    obtain ⟨p,d⟩ := dfs.2.1 v w t
    refine ⟨p,fun eq => ?_,by simp [neighbor,event,t]⟩
    have := (dfs.2.1 w v eq).2
    omega
  · change T.BackEdge G (u,w) ∧ w = v at t
    obtain ⟨⟨p,_,d,neq⟩,rfl⟩ := t
    change T.depth w < T.depth u at d
    change T.parent u ≠ some w at neq
    refine ⟨p.symm,fun eq => ?_,by simp [neighbor,event,neq,Nat.not_lt_of_ge d.le]⟩
    have := (dfs.2.1 u w eq).2
    omega
  · change T.BackEdge G (u,w) ∧ u = v at t
    obtain ⟨⟨p,_,d,neq⟩,rfl⟩ := t
    change T.depth w < T.depth u at d
    have ne : T.parent w ≠ some u := fun eq => by have := (dfs.2.1 u w eq).2; omega
    exact ⟨p,neq,by simp [neighbor,event,ne,d]⟩

theorem localOrder_nodup (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (v : Fin n) : (localOrder T order v).Nodup := by
  rw [localOrder,List.nodup_append]
  refine ⟨by cases T.parent v <;> simp,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (ok v).1
    intro a b ha hb ne eq
    exact ne (((unique_event dfs ok _ _ ha).2.2.symm.trans
      (congrArg (event T v) eq)).trans (unique_event dfs ok _ _ hb).2.2)
  · intro w hw z hz eq
    subst z
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp hz
    exact (unique_event dfs ok _ _ m).2.1 (Option.mem_toList.mp hw)

theorem localOrder_mem (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (v w : Fin n) : w ∈ localOrder T order v ↔ G.Adj v w := by
  rw [localOrder,List.mem_append,Option.mem_toList,List.mem_map]
  constructor
  · rintro (p|⟨a,m,rfl⟩)
    · exact (dfs.2.1 _ _ p).1.symm
    · exact (unique_event dfs ok _ _ m).1
  · intro p
    by_cases h : T.parent v = some w
    · exact .inl h
    right
    by_cases k : T.parent w = some v
    · exact ⟨.child w,((ok v).2 _).mpr k,rfl⟩
    rcases dfs.2.2 v w p with l|l
    · have edge : T.BackEdge G (w,v) :=
        ⟨p.symm,l,SearchTree.depth_lt_of_ancestor dfs l p.ne,k⟩
      exact ⟨.port ⟨(w,v),false⟩,((ok v).2 _).mpr ⟨edge,rfl⟩,rfl⟩
    · have edge : T.BackEdge G (v,w) :=
        ⟨p,l,SearchTree.depth_lt_of_ancestor dfs l p.ne.symm,h⟩
      exact ⟨.port ⟨(v,w),true⟩,((ok v).2 _).mpr ⟨edge,rfl⟩,rfl⟩

/-- The local successor is a cyclic permutation of all neighbors,
including the fixed point in a singleton row. -/
def around (T : Forest n) (order : ContourOrder n) (v : Fin n) : Equiv.Perm (Fin n) :=
  (localOrder T order v).formPerm

theorem around_mem (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (v w : Fin n) : G.Adj v (around T order v w) ↔ G.Adj v w := by
  rw [← localOrder_mem dfs ok,← localOrder_mem dfs ok]
  exact List.formPerm_mem_iff_mem

theorem signed_rows (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) :
    IsAdjListFamily G (fun v => (localOrder T order v).map Fin.val) := by
  intro v
  have nodup := localOrder_nodup dfs ok v
  refine ⟨?_,nodup.map Fin.val_injective,?_,?_⟩
  · intro a m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact u.isLt
  · rw [List.length_map]
    have h := nodup.length_le_of_subset (l₂ := List.finRange n) (fun u _ => List.mem_finRange u)
    simpa using h
  · intro w
    rw [← localOrder_mem dfs ok,List.mem_map]
    constructor
    · rintro ⟨u,m,e⟩
      exact Fin.val_injective e ▸ m
    · exact fun m => ⟨w,m,rfl⟩

theorem around_orbit (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    {v u w : Fin n} (hu : G.Adj v u) (hw : G.Adj v w) :
    ∃ k, k < (localOrder T order v).length ∧ (around T order v ^ k) u = w := by
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem ((localOrder_mem dfs ok v u).mpr hu)
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem ((localOrder_mem dfs ok v w).mpr hw)
  let l := localOrder T order v
  have cyclic := List.formPerm_pow_apply_getElem l (localOrder_nodup dfs ok v)
  have jump : ∃ k, k < l.length ∧ (i+k) % l.length = j := by
    change i < l.length at hi
    change j < l.length at hj
    by_cases h : i ≤ j
    · exact ⟨j-i,by omega,by rw [Nat.add_sub_of_le h,Nat.mod_eq_of_lt hj]⟩
    · refine ⟨l.length-i+j,by omega,?_⟩
      rw [show i+(l.length-i+j) = j+l.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  obtain ⟨k,hk,eq⟩ := jump
  refine ⟨k,hk,?_⟩
  rw [← ei,← ej,around,cyclic k i hi]
  congr 1

/-- Oriented edges, in the same direction convention as the rotation
type of the combinatorial development. -/
abbrev Dart (G : SimpleGraph (Fin n)) := {a : Fin n × Fin n // G.Adj a.1 a.2}

def reverse (a : Dart G) : Dart G := ⟨a.val.swap,a.property.symm⟩

@[simp] theorem reverse_reverse (a : Dart G) : reverse (reverse a) = a := rfl

def spin (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) : Equiv.Perm (Dart G) where
  toFun a := ⟨(a.val.1,around T order a.val.1 a.val.2),(around_mem dfs ok _ _).mpr a.property⟩
  invFun a := ⟨(a.val.1,(around T order a.val.1).symm a.val.2),by
    exact (around_mem dfs ok _ _).mp (by simp; exact a.property)⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv a := by apply Subtype.ext; simp

def faceStep (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) : Equiv.Perm (Dart G) :=
  (Equiv.mk reverse reverse reverse_reverse reverse_reverse).trans (spin dfs ok)

theorem follows (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) (a : Dart G) :
    (faceStep dfs ok a).val.1 = a.val.2 := rfl

theorem spin_is_face_after_reverse (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (a : Dart G) : faceStep dfs ok (reverse a) = spin dfs ok a := rfl

theorem spin_orbit (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (a b : Dart G) (same : a.val.1 = b.val.1) :
    ∃ k, k < (localOrder T order a.val.1).length ∧ (spin dfs ok ^ k) a = b := by
  obtain ⟨⟨v,u⟩,ha⟩ := a
  obtain ⟨⟨v',w⟩,hb⟩ := b
  change v = v' at same
  subst v'
  obtain ⟨k,lt,p⟩ := around_orbit dfs ok ha hb
  have step (j : ℕ) :
      ((spin dfs ok ^ j) ⟨(v,u),ha⟩).val = (v,(around T order v ^ j) u) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      change (((spin dfs ok ^ j) ⟨(v,u),ha⟩).val.1, around T order
        ((spin dfs ok ^ j) ⟨(v,u),ha⟩).val.1 ((spin dfs ok ^ j) ⟨(v,u),ha⟩).val.2) = _
      rw [ih]
  exact ⟨k,lt,Subtype.ext ((step k).trans (by rw [p]))⟩

/-- The recovered order re-encodes the original graph and carries a
nonalternating port word, not just a permutation of each neighbor list. -/
theorem CSR.rotation (h : CSR G x) (p : Planar G) :
    ∃ (s : Search) (order : ContourOrder n),
      depthFirstSearch (List.ofFn (rowView n x)).toArray = some s ∧
      let T := s.forest n
      T.IsDFS G ∧ ValidContourOrder T G order ∧
      IsPortWord T G (contourWord T order) ∧ Nonalternating (contourWord T order) ∧
      CSR G (encode (fun v => (localOrder T order v).map Fin.val)) ∧
      ∀ v u w, G.Adj v u → G.Adj v w →
        ∃ k, k < (localOrder T order v).length ∧ (around T order v ^ k) u = w := by
  obtain ⟨s,color,eq,dfs,_,_,ok,word,nonalt⟩ := h.signed p
  exact ⟨s,_,eq,dfs,ok,word,nonalt,⟨_,signed_rows dfs ok,rfl⟩,
    fun _ _ _ a b => around_orbit dfs ok a b⟩

theorem planar_width {m k : ℕ} (hm : m ≤ 3*n) :
    wordSize k (m+n+1) ≤ wordSize (3*k) n := by
  have h := Nat.log_mono_right (b := 2) (show m+n+1+2 ≤ (n+2)*2*2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at h
  unfold wordSize
  rw [Nat.mul_comm 3 k,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A fixed RAM test after the row buffers and the vertex count have
been installed. Input decoding and rotation extraction are separate
tasks. The time and word width here depend only on the vertex count. -/
theorem planar_lr_ram :
    ∃ (P : Cmd) (C k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Rows n), IsAdjListFamily G r → Planar G →
    ∀ w, wordSize k n ≤ w → ∀ s : State,
      s.arrs 30 = List.ofFn (fun i : Fin n => offset r i.val) →
      s.arrs 31 = List.ofFn (fun i : Fin n => offset r (i.val+1)) →
      s.arrs 32 = entries r → s.regs 30 = n →
    ∃ s' t, Exec w P s s' t ∧ t ≤ C * (n+1) ∧
      (∀ a < 33, s'.arrs a = s.arrs a) ∧ s'.regs 35 = 1 := by
  classical
  obtain ⟨P,C,k,hC,hk,run⟩ := lrPlanarityRamStatement_proved
  refine ⟨P,C*4,3*k,by omega,by omega,?_⟩
  intro n G r valid p w hw s lo hi data count
  have sparse : G.edgeFinset.card ≤ 3*n := by
    rw [G.edgeFinset_card,← Nat.card_eq_fintype_card]
    exact planar_sparse p
  have width := Nat.le_trans (planar_width (k := k) sparse) hw
  have len : (s.arrs 32).length < 2^w := by
    rw [data]
    have hm := entries_bound valid
    have wide := sq_lt_two_pow_wordSize (n := n) (c := 3*k) (by omega)
    exact Nat.lt_of_le_of_lt (Nat.le_trans hm (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.lt_of_lt_of_le wide (Nat.pow_le_pow_right (by decide) hw))
  obtain ⟨s',t,ex,tm,_,keep,res⟩ := run n G r w width s (split_arrays valid lo hi data) len count
  rw [(lr_iff valid).mpr p] at res
  refine ⟨s',t,ex,?_,keep,res⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans tm (Nat.mul_le_mul_left _ (by omega))

end DFlat.Ram
