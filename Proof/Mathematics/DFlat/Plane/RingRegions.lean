import DFlat.Plane.Laminar
import DFlat.Recurrence.Regions

/-!
Concrete input for the nesting tree of §13.2. Each label is an actual
member of the original list of cycles. A single vertex outside every
ring is used to orient all the cuts. The lists of interior vertices
are enumerated in the original graph's numbering.
-/
namespace DFlat.Plane.Rotation.Laminar
open Outside Recurrence.Tree

variable {n e f : Nat} {G : Rotation n e f} {x : Fin (n+1)}
    {L : List (List (Dart e))}

abbrev Label (L : List (List (Dart e))) := {ds // ds ∈ L}

def rimFor (ds : List (Dart e)) : Recurrence.Rim :=
  if ds.length = 3 then .three else if ds.length = 4 then .four else .five

def Apart (G : Rotation n e f) (L : List (List (Dart e))) :=
  L.Pairwise (fun ds es => ∀ u v, u ∈ ds.map G.tail → v ∈ es.map G.tail →
    u ≠ v ∧ ¬ G.H u v)

/-- In particular the subtype does not identify two different positions
in this list. Its enumeration has exactly the original multiplicity. -/
theorem labels_nodup (obs : ∀ ds ∈ L, G.Obstructing ds) (pair : Apart G L) :
    L.attach.Nodup := by
  have nd : L.Nodup := by
    apply List.Pairwise.imp_of_mem _ pair
    intro ds es hd he p eq
    subst es
    obtain ⟨a,m⟩ := (obs ds hd).1.nonempty
    have l : G.tail a ∈ ds.map G.tail := List.mem_map_of_mem m
    exact (p _ _ l l).1 rfl
  rw [← List.attach_map_subtype_val L] at nd
  exact (List.pairwise_map.mp nd).imp (fun h e => h (congrArg Subtype.val e))

theorem labels_disjoint (pair : Apart G L) {i j : Label L} (ne : i ≠ j)
    (u) (p : u ∈ i.val.map G.tail) (q : u ∈ j.val.map G.tail) : False := by
  have different : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  obtain ⟨a,ha,ea⟩ := List.mem_iff_getElem.mp i.property
  obtain ⟨b,hb,eb⟩ := List.mem_iff_getElem.mp j.property
  rw [← ea] at p
  rw [← eb] at q
  have bad : a ≠ b := by
    intro h
    subst b
    exact different (ea.symm.trans eb)
  rcases Nat.lt_or_gt_of_ne bad with h|h
  · exact (List.pairwise_iff_getElem.mp pair a b ha hb h u u p q).1 rfl
  · exact (List.pairwise_iff_getElem.mp pair b a hb ha h u u q p).1 rfl

variable (cuts : ∀ i : Label L, Cut G x i.val)

/-- The core excludes all boundary vertices of its own ring. A pentagon
has at least two vertices in the core; the other two types have one. -/
def regions : Regions (Fin (n+1)) (Label L) where
  rim i := rimFor i.val
  border i := i.val.map G.tail
  core i := (cuts i).sides.inside (cuts i).away
  proper := by
    intro i
    unfold rimFor
    split
    · intro bad; contradiction
    split <;> intro bad <;> contradiction
  border_size := fun i => by
    rw [List.length_map]
    exact (cuts i).cycle.length
  nd := fun i => (cuts i).cycle.simple
  inner := fun _ => List.filter_sublist.nodup (List.nodup_finRange _)
  leaves := by
    intro i
    have k := (cuts i).sides.inside_size ((cuts i).occupied (cuts i).away)
    have lo := (cuts i).cycle.length
    have hi := (cuts i).size
    unfold rimFor
    split
    · exact k.1
    split
    · exact k.1
    exact k.2 (by omega)
  separate := fun i z m h => (cuts i).disjoint z (((cuts i).open_iff z).mpr h) m

theorem inside (i : Label L) (z) :
    z ∈ (regions cuts).core i ↔ (cuts i).V z := ((cuts i).open_iff z).symm

theorem closure (i : Label L) (z) :
    z ∈ (regions cuts).closed i ↔ (cuts i).closed z := by
  rw [Regions.closed,List.mem_append,inside]
  exact or_comm

theorem core_iff (i : Label L) (z) :
    z ∈ (regions cuts).core i ↔ G.off i.val z ∧ ¬Inside G.H (G.off i.val) x z := by
  rw [inside,← (cuts i).root_path]
  constructor
  · exact fun h => ⟨h.1,fun outside => outside (.inl h)⟩
  · intro p
    have mem : (cuts i).closed z := Classical.byContradiction p.2
    exact mem.resolve_right p.1

theorem nesting (pair : Apart G L) : (regions cuts).laminar := by
  intro i j ne
  have sep := laminar (cuts i) (cuts j) (labels_disjoint pair ne)
  rcases sep with dis|l|r
  · exact .inr (.inr (fun z hi hj =>
      dis z ((closure cuts i z).mp hi) ((closure cuts j z).mp hj)))
  · exact .inl (fun z m => (inside cuts j z).mpr (l z ((closure cuts i z).mp m)))
  · exact .inr (.inl (fun z m => (inside cuts i z).mpr (r z ((closure cuts j z).mp m))))

theorem rim_kind (i : Label L) :
    ((regions cuts).rim i = .three ↔ i.val.length = 3) ∧
    ((regions cuts).rim i = .four ↔ i.val.length = 4) ∧
    ((regions cuts).rim i = .five ↔ i.val.length = 5) := by
  have lo := (cuts i).cycle.length
  have hi := (cuts i).size
  have shape : i.val.length = 3 ∨ i.val.length = 4 ∨ i.val.length = 5 := by omega
  rcases shape with h|h|h <;> simp [regions,rimFor,h]

theorem copies (i : Label L) :
    ((regions cuts).rim i).copy = ((regions cuts).border i).length := by
  change (rimFor i.val).copy = (i.val.map G.tail).length
  rw [List.length_map]
  have lo := (cuts i).cycle.length
  have hi := (cuts i).size
  unfold rimFor
  split <;> try split
  all_goals simp only [Recurrence.Rim.copy]; omega

/-- The tree can be built directly on L.attach. The open interior also
has a characterization using only paths and the common root, independent
of which of the two colors was used to label each side. -/
theorem ring_regions (t : G.Triangulated) (L : List (List (Dart e)))
    (obs : ∀ ds ∈ L, G.Obstructing ds) (free : ∀ ds ∈ L, G.Chordless ds)
    (pair : Apart G L) :
    ∃ x : Fin (n+1), ∃ D : Regions (Fin (n+1)) (Label L),
      (∀ ds ∈ L, x ∉ ds.map G.tail) ∧ D.laminar ∧
      (∀ i, D.border i = i.val.map G.tail) ∧
      (∀ i z, z ∈ D.core i ↔ G.off i.val z ∧ ¬Inside G.H (G.off i.val) x z) ∧
      (∀ i, (D.rim i = .three ↔ i.val.length = 3) ∧
        (D.rim i = .four ↔ i.val.length = 4) ∧ (D.rim i = .five ↔ i.val.length = 5)) ∧
      (∀ i, (D.rim i).copy = (D.border i).length) ∧ L.attach.Nodup := by
  obtain ⟨x,hx⟩ := root_exists t L obs pair
  let c (i : Label L) := make t (obs _ i.property) (free _ i.property) (hx _ i.property)
  exact ⟨x,regions c,hx,nesting c pair,fun _ => rfl,core_iff c,rim_kind c,copies c,labels_nodup obs pair⟩

#print axioms ring_regions
end DFlat.Plane.Rotation.Laminar
