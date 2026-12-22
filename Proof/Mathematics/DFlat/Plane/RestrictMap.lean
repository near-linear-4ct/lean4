import DFlat.Plane.RestrictOrbit

/-! Build the restricted rotation system by skipping unselected darts
around each vertex. Neither simplicity nor Euler's formula is used yet. -/
namespace DFlat.Plane.Rotation
open Outside Restrict Classical
variable {n m e f k l : Nat}

def subgraph (G : Rotation n e f) (v : Fin (m+1) → Fin (n+1)) (keep : Fin e → Prop)
    (i j : Fin (m+1)) : Prop :=
  ∃ a : Dart e, keep a.1 ∧ G.tail a = v i ∧ G.head a = v j

def liftDart (edge : Fin k → Fin e) (d : Dart k) : Dart e := (edge d.1,d.2)

def around (G : Rotation n e f) (d : Dart e) := G.step (rev d)

structure Restriction (G : Rotation n e f) (H : Rotation m k l)
    (v : Fin (m+1) → Fin (n+1)) (keep : Fin e → Prop) where
  edge : Fin k → Fin e
  vertex_inj : ∀ i j, v i = v j → i = j
  edge_inj : ∀ i j, edge i = edge j → i = j
  image : ∀ i, keep i ↔ ∃ j, edge j = i
  tail : ∀ a, G.tail (liftDart edge a) = v (H.tail a)
  step : ∀ a, Seek G.around (fun d => keep d.1)
    (G.step (liftDart edge a)) (liftDart edge (H.step a))

variable {G : Rotation n e f} {H : Rotation m k l}
    {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}

namespace Restriction
variable (r : G.Restriction H v keep)

abbrev lift (a : Dart k) : Dart e := liftDart r.edge a

@[simp] theorem lift_rev (a : Dart k) : r.lift (rev a) = rev (r.lift a) := rfl

theorem lift_inj {a b : Dart k} (eq : r.lift a = r.lift b) : a = b :=
  Prod.ext (r.edge_inj _ _ (congrArg Prod.fst eq)) (congrArg (fun d : Dart e => d.2) eq)

theorem lift_mem (a : Dart k) : keep (r.lift a).1 :=
  (r.image _).mpr ⟨a.1,rfl⟩

theorem lift_onto (a : Dart e) (ha : keep a.1) : ∃ b, r.lift b = a := by
  obtain ⟨i,hi⟩ := (r.image a.1).mp ha
  exact ⟨(i,a.2),Prod.ext hi rfl⟩

theorem head (a : Dart k) : G.head (r.lift a) = v (H.head a) := r.tail (rev a)

theorem next (a : Dart k) :
    Seek G.around (fun d => keep d.1) (G.around (r.lift a)) (r.lift (H.around a)) :=
  r.step (rev a)

include r in
theorem simple (h : G.Simple) : H.Simple := by
  constructor
  · intro a ha
    exact h.noLoop _ ((r.tail a).trans ((congrArg v ha).trans (r.head a).symm))
  · intro a b ha hb
    exact r.lift_inj (h.unique _ _
      ((r.tail a).trans ((congrArg v ha).trans (r.tail b).symm))
      ((r.head a).trans ((congrArg v hb).trans (r.head b).symm)))

end Restriction

/-- Number the selected edges by the increasing list of their old indices. -/
theorem map_exists_ordered (G : Rotation n e f)
    (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (keep : Fin e → Prop)
    (ends : ∀ a : Dart e, keep a.1 → ∃ i, v i = G.tail a)
    (nonempty : ∃ i, keep i) (conn : Connected (G.subgraph v keep) (fun _ => True)) :
    let es := (List.finRange e).filter fun i => decide (keep i)
    ∃ l, ∃ H : Rotation m es.length l, (∀ i j, H.H i j ↔ G.subgraph v keep i j) ∧
      ∃ r : G.Restriction H v keep, ∀ j, r.edge j = es.get j := by
  let es := (List.finRange e).filter fun i => decide (keep i)
  have mem (i) : i ∈ es ↔ keep i := by simp [es]
  have pos : 0 < es.length := by
    obtain ⟨i,h⟩ := nonempty
    apply List.length_pos_iff.mpr
    intro nil
    have := (mem i).mpr h
    rw [nil] at this; contradiction
  let k := es.length
  let E := Cut.index (l:=es) ((List.nodup_finRange e).sublist List.filter_sublist) rfl pos
  let D : Dart k → Dart e := liftDart E.read
  have kept (a : Dart k) : keep (D a).1 := (mem _).mp (E.valid _)
  have code (a : Dart e) (ha : keep a.1) : D (Cut.code E a) = a :=
    Cut.arc_code E a ((mem _).mpr ha)
  have one (a b) (h : D a = D b) : a = b :=
    Cut.arc_inj E h
  have dst (a : Dart k) : ∃ i, v i = G.tail (D a) := ends _ (kept a)
  let tail (a : Dart k) := (dst a).choose
  have ref (a : Dart k) : G.tail (D a) = v (tail a) := (dst a).choose_spec.symm
  have eq (i j) : adj tail i j ↔ G.subgraph v keep i j := by
    constructor
    · rintro ⟨a,rfl,rfl⟩
      exact ⟨_,kept a,ref a,ref (rev a)⟩
    · rintro ⟨a,ha,hu,hv⟩
      let b := Cut.code E a
      have h : D b = a := code a ha
      have hr : D (rev b) = rev a := congrArg rev h
      exact ⟨b,inj _ _ ((ref b).symm.trans (by rwa [h])),
        inj _ _ ((ref (rev b)).symm.trans (by rw [hr];exact hv))⟩
  have around_same (a) : G.tail (G.around a) = G.tail a := by simp [around,G.follows]
  have advance (a : Dart k) :
      ∃ b, Seek G.around (fun x => keep x.1) (G.around (D a)) (D b) := by
    have circle : Orbit G.around (G.around (D a)) (D a) :=
      G.rotation _ _ (around_same _)
    obtain ⟨z,path⟩ := Seek.exists_of_orbit (keep:=fun x => keep x.1) circle (kept a)
    exact ⟨Cut.code E z,by rw [code z path.kept]; exact path⟩
  let R := fun a => (advance a).choose
  have step (a) : Seek G.around (fun x => keep x.1) (G.around (D a)) (D (R a)) :=
    (advance a).choose_spec
  have stay (a) : tail (R a) = tail a := by
    apply inj
    rw [← ref,← ref,(step a).preserves G.tail (fun z _ => around_same z),around_same]
  have orbit (a b) (h : tail a = tail b) : Orbit R a b := by
    apply Seek.project (lift:=D) (keep:=fun x => keep x.1) one kept
      (fun x hx => ⟨Cut.code E x,code _ hx⟩) step
    exact G.rotation _ _ (by rw [ref,ref,h])
  let S := fun a => R (rev a)
  have onto (a) : ∃ b, S b = a := by
    have incoming : ∀ c, Orbit R (R a) c → ∃ b, S b = c := by
      intro c p
      cases p with
      | refl => exact ⟨rev a,by simp [S]⟩
      | @next u _ => exact ⟨rev u,by simp [S]⟩
    exact incoming a (orbit _ _ (stay a))
  have si := inj_of_onto (dirs_nodup (List.nodup_finRange k)) dirs_mem onto
  obtain ⟨l,label,stable,same,existsFace⟩ := labels pos S si
  have connected : Connected (adj tail) (fun _ => True) := by
    intro a b ha hb
    have p := conn a b ha hb
    induction p with
    | stay => exact .stay trivial
    | edge e _ _ => exact .edge ((eq _ _).mpr e) trivial trivial
    | rev _ ih => exact ih.rev
    | trans _ _ ih jh => exact ih.trans jh
  let H : Rotation m k l :=
    ⟨tail,label,S,si,onto,fun a => stay (rev a),stable,
      fun a b h => by simpa only [S,rev_rev] using orbit a b h,same,existsFace,connected⟩
  refine ⟨l,H,eq,⟨E.read,inj,E.inj,?_,ref,?_⟩,fun _ => rfl⟩
  case refine_2 =>
    intro a
    have h := step (rev a)
    rw [show D (rev a) = rev (D a) from rfl,around,rev_rev] at h
    exact h
  intro i
  constructor
  · exact fun h => ⟨E.key i,E.read_key i ((mem i).mpr h)⟩
  · rintro ⟨j,rfl⟩
    exact (mem _).mp (E.valid j)

theorem map_exists (G : Rotation n e f)
    (v : Fin (m+1) → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (keep : Fin e → Prop)
    (ends : ∀ a : Dart e, keep a.1 → ∃ i, v i = G.tail a)
    (nonempty : ∃ i, keep i) (conn : Connected (G.subgraph v keep) (fun _ => True)) :
    ∃ k l, ∃ H : Rotation m k l, (∀ i j, H.H i j ↔ G.subgraph v keep i j) ∧
      Nonempty (G.Restriction H v keep) := by
  obtain ⟨l,H,eq,r,_⟩ := G.map_exists_ordered v inj keep ends nonempty conn
  exact ⟨_,l,H,eq,⟨r⟩⟩

end DFlat.Plane.Rotation
