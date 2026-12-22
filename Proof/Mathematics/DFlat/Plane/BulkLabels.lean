import DFlat.Plane.Bulk

/-! Give the simultaneous contraction explicit numbers. The true dart
of each contracted edge points from a discarded vertex to its surviving
representative. Both the representatives and the surviving edges keep
their original relative order. -/
namespace DFlat.Plane.Rotation.Bulk
open Cut Outside
variable {n e f k m : Nat} {G : Rotation n e f} {kill : Fin e → Bool}

def removed (kill : Fin e → Bool) := (List.finRange e).filter kill
def ends (G : Rotation n e f) (kill : Fin e → Bool) (b : Bool) :=
  (removed kill).map (fun i => G.tail (i,b))
def vertices (G : Rotation n e f) (kill : Fin e → Bool) :=
  (List.finRange (n+1)).filter fun v => !(ends G kill true).contains v

theorem mem_ends {b} {x} :
    x ∈ ends G kill b ↔ ∃ i, kill i = true ∧ G.tail (i,b) = x := by
  simp [ends,removed]

@[simp] theorem mem_vertices {x} : x ∈ vertices G kill ↔ x ∉ ends G kill true := by
  simp [vertices]

theorem Matching.nodup (t : Matching G kill) (b) : (ends G kill b).Nodup := by
  apply List.pairwise_map.mpr
  have ok : (removed kill).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  apply List.Pairwise.imp_of_mem _ ok
  intro i j hi hj ne eq
  have h : (i,b) = (j,b) := t.unique (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2 eq
  exact ne (congrArg Prod.fst h)

theorem Matching.fresh (t : Matching G kill) {i : Fin e} (h : kill i = true) :
    G.tail (i,false) ∈ vertices G kill := by
  rw [mem_vertices]
  intro gone
  obtain ⟨j,m,p⟩ := mem_ends.mp gone
  have eq : (j,true) = (i,false) := t.unique m h p
  exact (show true ≠ false by decide) (congrArg Prod.snd eq)

private theorem partition_count {α} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun i => !(p i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem Matching.counts (t : Matching G kill) :
    (vertices G kill).length + (removed kill).length = n+1 ∧
    (kept kill).length + (removed kill).length = e ∧
    2 ≤ (vertices G kill).length ∧ 0 < (kept kill).length := by
  have mem : ((List.finRange (n+1)).filter (ends G kill true).contains).Perm (ends G kill true) :=
    (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup (List.nodup_finRange (n+1)))
      (t.nodup true)).mpr (by simp)
  have v := partition_count (List.finRange (n+1)) (ends G kill true).contains
  rw [mem.length_eq,show (ends G kill true).length = (removed kill).length from List.length_map _,
    List.length_finRange] at v
  change (removed kill).length + (vertices G kill).length = n+1 at v
  have edge := partition_count (List.finRange e) kill
  rw [List.length_finRange] at edge
  change (removed kill).length + (kept kill).length = e at edge
  have sub : ends G kill false ⊆ vertices G kill := by
    intro x h
    obtain ⟨i,z,rfl⟩ := mem_ends.mp h
    exact t.fresh z
  have le := (t.nodup false).length_le_of_subset sub
  rw [show (ends G kill false).length = (removed kill).length from List.length_map _] at le
  have ord := t.tri.order
  have size := t.tri.size_exact
  omega

open Classical in
noncomputable def rep (G : Rotation n e f) (kill : Fin e → Bool) (x : Fin (n+1)) :=
  if h : x ∈ ends G kill true then G.tail ((mem_ends.mp h).choose,false) else x

theorem Matching.rep_lost (t : Matching G kill) {i} (h : kill i = true) :
    rep G kill (G.tail (i,true)) = G.tail (i,false) := by
  have m : G.tail (i,true) ∈ ends G kill true := mem_ends.mpr ⟨i,h,rfl⟩
  obtain ⟨sel,atI⟩ := (mem_ends.mp m).choose_spec
  have same : ((mem_ends.mp m).choose,true) = (i,true) := t.unique sel h atI
  rw [rep,dite_eq_left m,show (mem_ends.mp m).choose = i from congrArg Prod.fst same]

theorem rep_kept {x} (h : x ∈ vertices G kill) : rep G kill x = x :=
  dite_eq_right (mem_vertices.mp h)

theorem Matching.represented (t : Matching G kill) (x) : rep G kill x ∈ vertices G kill := by
  by_cases gone : x ∈ ends G kill true
  · obtain ⟨i,h,rfl⟩ := mem_ends.mp gone
    rw [t.rep_lost h];exact t.fresh h
  · have ok := mem_vertices.mpr gone
    rwa [rep_kept ok]

theorem Matching.fibers (t : Matching G kill) {x y} (eq : rep G kill x = rep G kill y) :
    x = y ∨ ∃ d : Dart e, kill d.1 = true ∧ G.tail d = x ∧ G.head d = y := by
  by_cases a : x ∈ ends G kill true
  · obtain ⟨i,hi,rfl⟩ := mem_ends.mp a
    rw [t.rep_lost hi] at eq
    by_cases b : y ∈ ends G kill true
    · obtain ⟨j,hj,rfl⟩ := mem_ends.mp b
      rw [t.rep_lost hj] at eq
      have same : (i,false) = (j,false) := t.unique hi hj eq
      rw [show i = j from congrArg Prod.fst same];exact .inl rfl
    · rw [rep_kept (mem_vertices.mpr b)] at eq
      exact .inr ⟨(i,true),hi,rfl,eq⟩
  rw [rep_kept (mem_vertices.mpr a)] at eq
  by_cases b : y ∈ ends G kill true
  · obtain ⟨j,hj,rfl⟩ := mem_ends.mp b
    rw [t.rep_lost hj] at eq
    exact .inr ⟨(j,false),hj,eq.symm,rfl⟩
  · rw [rep_kept (mem_vertices.mpr b)] at eq;exact .inl eq

noncomputable def labels (t : Matching G kill) (v : Index (vertices G kill) (k+1)) :
    Labels G kill k where
  key x := v.key (rep G kill x)
  onto i := ⟨v.read i,by rw [rep_kept (v.valid i),v.key_read]⟩
  identify := by
    rintro ⟨i,b⟩ h
    change kill i = true at h
    cases b <;> simp only [head,rev,Bool.not_true,Bool.not_false,t.rep_lost h,rep_kept (t.fresh h)]
  fibers x y h := t.fibers (by
    have e := congrArg v.read h
    rw [v.read_key _ (t.represented x),v.read_key _ (t.represented y)] at e
    exact e)


theorem Matching.full (t : Matching G kill) :
    let vs := vertices G kill
    let es := kept kill
    ∃ H : Rotation (vs.length-1) es.length f,
      ∃ v : Cut.Index vs (vs.length-1+1), ∃ w : Cut.Index es es.length,
        H.Spherical ∧
        (∀ d, H.tail d = v.key (rep G kill (G.tail (Cut.arc w d)))) ∧
        (∀ d, Cut.arc w (H.step d) = skip G kill (G.step (Cut.arc w d))) ∧
        (∀ d, H.face d = G.face (Cut.arc w d)) ∧
        (∀ d : Dart e, kill d.1 = true →
          v.key (rep G kill (G.tail d)) = v.key (rep G kill (G.head d))) ∧
        (∀ i j, H.H i j ↔ ∃ x y, G.H x y ∧ i ≠ j ∧
          v.key (rep G kill x) = i ∧ v.key (rep G kill y) = j) := by
  obtain ⟨vl,el,vpos,epos⟩ := t.counts
  let v : Cut.Index (vertices G kill) ((vertices G kill).length-1+1) :=
    Cut.index (List.filter_sublist.nodup (List.nodup_finRange _)) (by omega) (by omega)
  let w : Cut.Index (kept kill) (kept kill).length :=
    Cut.index (List.filter_sublist.nodup (List.nodup_finRange _)) rfl epos
  let label := labels t v
  let H := result w label t
  refine ⟨H,v,w,?_,fun _ => rfl,step_read w t,fun _ => rfl,label.identify,?_⟩
  · have h := t.tri.sphere
    unfold Spherical at *
    omega
  · intro i j
    constructor
    · rintro ⟨d,rfl,rfl⟩
      let a := Cut.arc w d
      refine ⟨G.tail a,G.head a,⟨a,rfl,rfl⟩,?_,rfl,rfl⟩
      intro eq
      rcases label.fibers (G.tail a) (G.head a) eq with loop|⟨b,hit,l,r⟩
      · exact t.tri.noLoop a loop
      · have same := t.tri.unique b a l r
        subst b
        exact mem_kept.mp (Cut.arc_valid w d) hit
    · rintro ⟨x,y,⟨a,rfl,rfl⟩,ne,rfl,rfl⟩
      exact along w label (d:=a) (fun hit => ne (label.identify a hit))

#print axioms Matching.full
end DFlat.Plane.Rotation.Bulk
