import Structural

/-! A reader-facing formulation of the counting dichotomy. Separate the
two sorts of outputs, and unpack the entire degree and adjacency claim
for the configuration case. -/
namespace DFlat.Structure
open Plane Plane.Rotation Charge Outside
variable {n e f : Nat} {G : Plane.Rotation n e f} {i : Fin 8202}
    {v : Nat → Fin (n+1)}

private theorem simple_entry (i : Fin 8202) :
    ∀ x, Internal (catalogue i) x → (neighbors (catalogue i) x).Nodup := by
  unfold catalogue
  split
  · exact fun _ hx => ((bounds _).simple _ hx).1
  · split
    · intro x hx
      have eq : x = 3 := by simp [Internal,Small.triangle] at hx; omega
      rw [eq]; decide +kernel
    · intro x hx
      have eq : x = 4 := by simp [Internal,Small.square] at hx; omega
      rw [eq]; decide +kernel

theorem Appears.degree_eq (t : G.Triangulated) (p : Appears G i v) {a}
    (ha : Internal (catalogue i) a) :
    t.graph.degree (v a) = degree (catalogue i) a := by
  have nd : ((neighbors (catalogue i) a).map v).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (simple_entry i a ha)
    intro j k m h ne eq
    exact ne (p.stars.localInj a j k ha (mem_neighbors.mp m) (mem_neighbors.mp h) eq)
  have perm : (t.graph.nb (v a)).Perm ((neighbors (catalogue i) a).map v) := by
    apply (List.perm_ext_iff_of_nodup (t.graph.simple _) nd).mpr
    intro y
    rw [t.adjacency,p.neighbor a ha,List.mem_map]
    constructor
    · rintro ⟨k,_,e,eq⟩;exact ⟨k,mem_neighbors.mpr e,eq⟩
    · rintro ⟨k,m,eq⟩
      have a := mem_neighbors.mp m
      exact ⟨k,Discovery.clean_entry i _ ha _ a,a,eq⟩
  exact perm.length_eq.trans (List.length_map v)

def familyBound := 2 * Graph.packingFactor

theorem familyBound_value : familyBound = 4846374511718750000 := by decide +kernel

def Family (t : G.Triangulated) {α : Type} (p : α → Prop)
    (S : α → Fin (n+1) → Prop) :=
  ∃ l : List α, n+1 ≤ familyBound*l.length ∧
    (∀ z ∈ l, p z ∧ (∃ x, S z x) ∧ ∀ x, S z x → t.graph.degree x ≤ 12) ∧
    l.Pairwise (fun a b => ∀ u w, S a u → S b w → u ≠ w ∧ ¬ G.H u w)

abbrev PlacementData (n : Nat) := Fin 8202 × (Nat → Fin (n+1))

def patchSupport (p : PlacementData n) := interior (catalogue p.1) p.2

def patchOK (t : G.Triangulated) (p : PlacementData n) : Prop :=
  let g := catalogue p.1
  let v := p.2
  Appears G p.1 v ∧ DReducible g 25 ∧
  (∀ a, Internal g a → t.graph.degree (v a) = degree g a) ∧
  (∀ a b, Internal g a → Internal g b → (G.H (v a) (v b) ↔ adjacent g a b))

private theorem forget {α β : Type} {P : α → Prop} {Q : β → Prop}
    {S : α → Fin (n+1) → Prop} {U : β → Fin (n+1) → Prop} {t : G.Triangulated}
    (fam : t.graph.linearFamily S (t.graph.bounded S P))
    (f : α → β) (types : ∀ z, P z → Q (f z))
    (eq : ∀ z, P z → U (f z) = S z)
    (ne : ∀ z, P z → ∃ u, S z u) :
    Family t Q U := by
  obtain ⟨l,_,valid,dis,card⟩ := fam
  refine ⟨l.map f,by rw [List.length_map];exact card,?_,?_⟩
  · intro z hz
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp hz
    have g := valid _ m
    rw [eq a g.1]
    exact ⟨types _ g.1,ne _ g.1,g.2⟩
  · rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ dis
    intro a b ha hb h
    rw [eq a (valid _ ha).1,eq b (valid _ hb).1]
    exact t.apart_iff.mp h

theorem dichotomy_explicit (t : G.Triangulated) :
    Family t (fun ds => G.Obstructing ds ∧ G.Chordless ds)
      (fun ds x => x ∈ ds.map G.tail) ∨
    Family t (patchOK t) patchSupport := by
  rcases corollary3_4_count t with cy|cfg
  · left
    apply forget cy (Sum.elim id (fun _ => []))
    · rintro (ds|a) p
      · exact p
      · exact False.elim p
    · rintro (ds|a) p
      · rfl
      · exact False.elim p
    · rintro (ds|a) p
      · have len := p.1.1.length
        cases ds with
        | nil => simp at len
        | cons d ds => exact ⟨G.tail d,List.mem_cons_self⟩
      · exact False.elim p
  · right
    apply forget cfg (Sum.elim (fun _ => (0,fun _ => 0)) id)
    · rintro (ds|⟨i,v⟩) p
      · exact False.elim p
      change Appears G i v ∧ Reflects (catalogue i) G v at p
      exact ⟨p.1,catalogue_d3 i,fun _ h => p.1.degree_eq t h,
        fun a b ha hb => ⟨p.2 _ _ ha hb,p.1.map.edge _ _ ha hb⟩⟩
    · rintro (ds|⟨i,v⟩) p
      · exact False.elim p
      · rfl
    · rintro (ds|⟨i,v⟩) p
      · exact False.elim p
      · have a := (catalogue_belt i).linked (start i) (by simp)
        exact ⟨_,(start i).1,a.1.1,a.1.2,rfl⟩

#print axioms dichotomy_explicit
end DFlat.Structure
