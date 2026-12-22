import RamBridge
import DFlat.Charge.FromRotation

/-! In a simple connected spherical map with n ≥ 4, no face can have
fewer than three darts. At the edge bound all faces have exactly three.
The representation is simple because its endpoint map onto the directed
edges of the input graph has equal finite domain and codomain. -/

namespace DFlat.Ram.Physical
open GraphMinor.Compute Flex
variable {n m f : ℕ} {G : SimpleGraph (Fin (n+1))} {R : Plane.Rotation n m f}

theorem simple_darts (size : m = Nat.card G.edgeSet)
    (adj : ∀ u v, R.H u v ↔ G.Adj u v) :
    (∀ d, R.tail d ≠ R.head d) ∧
    ∀ a b, R.tail a = R.tail b → R.head a = R.head b → a = b := by
  subst m
  let arc : Plane.Dart (Nat.card G.edgeSet) → Dart G :=
    fun d => ⟨(R.tail d,R.head d),(adj _ _).mp ⟨d,rfl,rfl⟩⟩
  have onto : Function.Surjective arc := by
    rintro ⟨⟨u,v⟩,h⟩
    obtain ⟨d,l,r⟩ := (adj u v).mpr h
    exact ⟨d,Subtype.ext (Prod.ext l r)⟩
  have inj : Function.Injective arc := (Finite.injective_iff_surjective_of_equiv (code G).symm).mpr onto
  exact ⟨fun d => (arc d).property.ne,fun a b h k => inj (Subtype.ext (Prod.ext h k))⟩

private theorem unique_neighbor (d : Plane.Dart m) (fixed : R.step (Plane.rev d) = d)
    (y : Fin (n+1)) (h : R.H (R.tail d) y) : y = R.head d := by
  obtain ⟨b,u,rfl⟩ := h
  have path := R.rotation d b u.symm
  have eq : b = d := by
    clear u
    induction path with
    | refl => rfl
    | next _ ih => rw [ih];exact fixed
  rw [eq]

theorem no_two (ord : 4 ≤ n+1) (unique : ∀ a b, R.tail a = R.tail b → R.head a = R.head b → a = b)
    (d : Plane.Dart m) : R.step (R.step d) ≠ d := by
  intro eq
  have flip : R.step d = Plane.rev d := by
    apply unique
    · exact R.follows _
    · change R.tail (Plane.rev (R.step d)) = R.tail (Plane.rev (Plane.rev d))
      rw [Plane.rev_rev,← R.follows,eq]
  have fixed : R.step (Plane.rev d) = d := by rw [← flip,eq]
  let close := fun x => x = R.tail d ∨ x = R.head d
  have tied : ∀ x y, R.H x y → close x → close y := by
    rintro _ y e (rfl|rfl)
    · exact .inr (unique_neighbor d fixed _ e)
    · have p := unique_neighbor (Plane.rev d) (by rw [Plane.rev_rev];exact flip) y e
      exact .inl (by simpa [Plane.Rotation.head] using p)
  have both {x y : Fin (n+1)} (p : Outside.Inside R.H (fun _ => True) x y) :
      close x ↔ close y := by
    induction p with
    | stay => exact Iff.rfl
    | @edge u v e _ _ =>
      obtain ⟨a,rfl,rfl⟩ := e
      exact ⟨tied _ _ ⟨a,rfl,rfl⟩,tied _ _ ⟨Plane.rev a,rfl,by rw [Plane.rev_rev]⟩⟩
    | rev _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
  have sub : List.finRange (n+1) ⊆ [R.tail d,R.head d] := by
    intro x _
    have h : close x := (both (R.connected _ _ trivial trivial)).mp (.inl rfl)
    simpa [close] using h
  have card := (List.nodup_finRange _).length_le_of_subset sub
  simp only [List.length_finRange,List.length_cons,List.length_nil] at card
  omega

def dartsOn (R : Plane.Rotation n m f) (i : Fin (f+1)) :=
  Finset.univ.filter fun d => R.face d = i

theorem triple (ord : 4 ≤ n+1) (noLoop : ∀ a, R.tail a ≠ R.head a)
    (unique : ∀ a b, R.tail a = R.tail b → R.head a = R.head b → a = b)
    (a : Plane.Dart m) :
    let three := ({a,R.step a,R.step (R.step a)} : Finset (Plane.Dart m))
    three ⊆ dartsOn R (R.face a) ∧ three.card = 3 := by
  have one (d) : d ≠ R.step d :=
    fun p => noLoop d ((congrArg R.tail p).trans (R.follows d))
  have two := Ne.symm (no_two ord unique a)
  constructor
  · intro d h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> simp [dartsOn,R.stays]
  · simp [one,two]

theorem each_face (ord : 4 ≤ n+1) (sphere : R.Spherical) (edges : m = 3*(n+1)-6)
    (noLoop : ∀ a, R.tail a ≠ R.head a)
    (unique : ∀ a b, R.tail a = R.tail b → R.head a = R.head b → a = b) :
    ∀ i, (dartsOn R i).card = 3 := by
  have min (i : Fin (f+1)) (_ : i ∈ Finset.univ) : 3 ≤ (dartsOn R i).card := by
    obtain ⟨a,rfl⟩ := R.hasFace i
    obtain ⟨sub,eq⟩ := triple ord noLoop unique a
    exact eq ▸ Finset.card_le_card sub
  have sum : (∑ i, (dartsOn R i).card) = 2*m := by
    have := Finset.sum_fiberwise Finset.univ R.face (fun _ => 1 : Plane.Dart m → ℕ)
    simpa [dartsOn,Plane.Dart,Nat.mul_comm] using this
  have eq : (∑ _i : Fin (f+1), (3 : ℕ)) = ∑ i, (dartsOn R i).card := by
    rw [sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    unfold Plane.Rotation.Spherical at sphere
    omega
  exact fun i => ((Finset.sum_eq_sum_iff_of_le min).mp eq i (Finset.mem_univ _)).symm

theorem triangulated (ord : 4 ≤ n+1) (size : m = Nat.card G.edgeSet)
    (edges : Nat.card G.edgeSet = 3*(n+1)-6) (sphere : R.Spherical)
    (adj : ∀ u v, R.H u v ↔ G.Adj u v) : R.Triangulated := by
  obtain ⟨noLoop,unique⟩ := simple_darts size adj
  have card := each_face ord sphere (size.trans edges) noLoop unique
  refine ⟨sphere,ord,noLoop,unique,?_⟩
  intro a
  obtain ⟨sub,eq⟩ := triple ord noLoop unique a
  have all := Finset.eq_of_subset_of_card_le sub (by rw [card,eq])
  have third : R.step (R.step (R.step a)) ∈ dartsOn R (R.face a) := by simp [dartsOn,R.stays]
  rw [← all] at third
  simp only [Finset.mem_insert,Finset.mem_singleton] at third
  rcases third with h|h|h
  · exact h
  · exact False.elim (no_two ord unique a (R.injective _ _ h))
  · have p := R.injective _ _ (R.injective _ _ h)
    exact False.elim (noLoop a ((congrArg R.tail p.symm).trans (R.follows a)))

theorem ram_triangulated {x : List ℕ} (h : CSR G x) (plane : Planar G)
    (conn : G.Connected) (ord : 4 ≤ n+1)
    (edges : Nat.card G.edgeSet = 3*(n+1)-6)
    (w : ℕ) (hw : wordSize 42 (n+1) ≤ w) (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w rotationProgram s t steps ∧ steps ≤ 16000*(n+1+1) ∧
      ∃ (m f : ℕ) (R : Plane.Rotation n m f),
        m = Nat.card G.edgeSet ∧ R.Triangulated ∧ (∀ u v, R.H u v ↔ G.Adj u v) ∧
        Endpoints t R ∧ Arrays t R := by
  have edge : Nonempty (Dart G) := by
    have pos : 0 < Nat.card G.edgeSet := by omega
    obtain ⟨⟨e,m⟩⟩ := (Nat.card_pos_iff.mp pos).1
    induction e using Sym2.inductionOn with
    | mk u v => exact ⟨⟨(u,v),G.mem_edgeSet.mp m⟩⟩
  obtain ⟨t,k,run,tm,m,f,R,size,sph,adj,ends,out⟩ := ram_rotation h plane conn edge w hw s input
  exact ⟨_,_,run,tm,m,f,R,size,triangulated ord size edges sph adj,adj,ends,out⟩

end DFlat.Ram.Physical
