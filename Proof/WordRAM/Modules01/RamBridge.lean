import RotationRam
import Compose
import DFlat.Plane.Rotation

/-! Transport the actual LR dart permutation into DFlat's finite
rotation system, retaining the original vertex names. -/
namespace DFlat.Ram
open GraphMinor.LRPlanarity PortEuler

variable {n : ℕ} {G : SimpleGraph (Fin n)} {T : Forest n} {order : ContourOrder n}

noncomputable def encodeDart (d : Dart G) : Plane.Dart (Nat.card G.edgeSet) :=
  (Finite.equivFin G.edgeSet ⟨s(d.val.1,d.val.2),G.mem_edgeSet.mpr d.property⟩,
    decide (d.val.1 < d.val.2))

theorem reverse_code (d : Dart G) : encodeDart (reverse d) = Plane.rev (encodeDart d) := by
  obtain ⟨⟨u,v⟩,p⟩ := d
  change G.Adj u v at p
  have ne := p.ne
  apply Prod.ext
  · exact congrArg (Finite.equivFin G.edgeSet) (Subtype.ext Sym2.eq_swap)
  · change decide (v < u) = !decide (u < v)
    rcases lt_or_gt_of_ne ne with e|e
    · rw [decide_eq_false (not_lt_of_ge e.le),decide_eq_true e]; rfl
    · rw [decide_eq_true e,decide_eq_false (not_lt_of_ge e.le)];rfl

theorem code_injective : Function.Injective (encodeDart (G := G)) := by
  rintro ⟨⟨u,v⟩,p⟩ ⟨⟨w,x⟩,q⟩ eq
  have a := congrArg Prod.fst eq
  have b : decide (u < v) = decide (w < x) := congrArg Prod.snd eq
  have e := (Finite.equivFin G.edgeSet).injective a
  rcases Sym2.eq_iff.mp (congrArg Subtype.val e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · have := (show G.Adj u v from p).ne
    have z := decide_eq_decide.mp b
    change u < v ↔ v < u at z
    omega

theorem code_surjective : Function.Surjective (encodeDart (G := G)) := by
  rintro ⟨i,b⟩
  obtain ⟨⟨z,e⟩,rfl⟩ := (Finite.equivFin G.edgeSet).surjective i
  induction z using Sym2.inductionOn with
  | mk x y =>
    let a : Dart G := ⟨(x,y),G.mem_edgeSet.mp e⟩
    by_cases h : decide (x < y) = b
    · exact ⟨a,Prod.ext rfl h⟩
    · refine ⟨reverse a,?_⟩
      rw [reverse_code]
      exact Prod.ext rfl (show (!decide (x < y)) = b from
        (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ h)

noncomputable def code (G : SimpleGraph (Fin n)) : Dart G ≃ Plane.Dart (Nat.card G.edgeSet) :=
  Equiv.ofBijective encodeDart ⟨code_injective,code_surjective⟩

theorem reverse_decode (d : Plane.Dart (Nat.card G.edgeSet)) :
    (code G).symm (Plane.rev d) = reverse ((code G).symm d) := by
  apply (code G).injective
  rw [(code G).apply_symm_apply,show code G (reverse _) = _ from reverse_code _]
  exact congrArg Plane.rev ((code G).apply_symm_apply d).symm

noncomputable def move (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) :
    Equiv.Perm (Plane.Dart (Nat.card G.edgeSet)) :=
  (code G).symm.trans ((faceStep dfs ok).trans (code G))

theorem move_decode (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (d : Plane.Dart (Nat.card G.edgeSet)) :
    (code G).symm (move dfs ok d) = faceStep dfs ok ((code G).symm d) :=
  (code G).symm_apply_apply _

private theorem orbit_of_pow {α β : Type} (E : α ≃ β) (p : Equiv.Perm α) (q : β → β)
    (rel : ∀ d, E.symm (q d) = p (E.symm d)) (a b : β)
    (i : ℕ) (eq : (p ^ i) (E.symm a) = E.symm b) : Plane.Orbit q a b := by
  induction i generalizing b with
  | zero =>
    have h : E.symm a = E.symm b := eq
    rw [E.symm.injective h]
    exact .refl
  | succ i ih =>
    let z := E ((p ^ i) (E.symm a))
    have m : Plane.Orbit q a z := ih z (E.symm_apply_apply _).symm
    have t : q z = b := by
      apply E.symm.injective
      rw [rel,show E.symm z = _ from E.symm_apply_apply _]
      rw [pow_succ',Equiv.Perm.mul_apply] at eq
      exact eq
    rw [← t]
    exact .next m

noncomputable def vertex (G : SimpleGraph (Fin n)) (d : Plane.Dart (Nat.card G.edgeSet)) :=
  ((code G).symm d).val.1

theorem vertex_adj {G : SimpleGraph (Fin (n+1))} (u v : Fin (n+1)) :
    Plane.adj (vertex G) u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    rw [vertex,vertex,reverse_decode]
    exact ((code G).symm d).property
  · intro e
    let a : Dart G := ⟨(u,v),e⟩
    refine ⟨(code G) a,?_,?_⟩
    · rw [vertex,(code G).symm_apply_apply]
    · rw [vertex,reverse_decode,(code G).symm_apply_apply]; rfl

private theorem graph_connected {G : SimpleGraph (Fin (n+1))} (h : G.Connected) :
    Outside.Connected (Plane.adj (vertex G)) (fun _ => True) := by
  intro u v _ _
  obtain ⟨p⟩ := h.preconnected u v
  induction p with
  | nil => exact .stay trivial
  | cons e _ ih => exact .trans (.edge ((vertex_adj _ _).mpr e) trivial trivial) ih

section
variable {G : SimpleGraph (Fin (n+1))} {T : Forest (n+1)} {order : ContourOrder (n+1)}
  (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) (conn : G.Connected)
  (number : Faces dfs ok ≃ Fin (Nat.card (Back T G)+1))

noncomputable def transport : Plane.Rotation n (Nat.card G.edgeSet) (Nat.card (Back T G)) where
  tail := vertex G
  face a := number (Quotient.mk _ ((code G).symm a))
  step := move dfs ok
  injective _ _ e := (move dfs ok).injective e
  surjective := (move dfs ok).surjective
  follows a := by rw [vertex,vertex,move_decode,reverse_decode]; rfl
  stays a := by
    rw [move_decode]
    exact congrArg number (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr
      (Equiv.Perm.SameCycle.refl _ _)))
  rotation a b h := by
    obtain ⟨j,_,eq⟩ := spin_orbit dfs ok ((code G).symm a) ((code G).symm b) h
    exact orbit_of_pow (code G) (spin dfs ok) _
      (fun d => by rw [move_decode,reverse_decode,spin_is_face_after_reverse]) a b j eq
  faceCycle a b h := by
    classical
    have eq : (faceStep dfs ok).SameCycle ((code G).symm a) ((code G).symm b) :=
      Quotient.exact (number.injective h)
    let _ : Fintype (Dart G) := Fintype.ofFinite _
    obtain ⟨j,_,_,p⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ eq
    exact orbit_of_pow (code G) (faceStep dfs ok) _ (move_decode dfs ok) a b j p
  hasFace i := by
    obtain ⟨q,rfl⟩ := number.surjective i
    obtain ⟨a,rfl⟩ := Quotient.exists_rep q
    exact ⟨code G a,by rw [(code G).symm_apply_apply]⟩
  connected := graph_connected conn

include dfs ok conn
theorem spherical_rotation (edge : Nonempty (Dart G))
    (na : Nonalternating (contourWord T order)) :
    ∃ M : Plane.Rotation n (Nat.card G.edgeSet) (Nat.card (Back T G)),
      M.Spherical ∧ (∀ u v, M.H u v ↔ G.Adj u v) ∧
      (∀ a, M.tail a = ((code G).symm a).val.1) ∧
      (∀ a, (code G).symm (M.step a) = faceStep dfs ok ((code G).symm a)) := by
  obtain ⟨r,one⟩ := single_root dfs conn
  let E := (Finite.equivFin (Faces dfs ok)).trans (finCongr (face_count dfs ok one edge na))
  refine ⟨transport dfs ok conn E,?_,fun u v => vertex_adj u v,fun _ => rfl,move_decode dfs ok⟩
  have h := euler dfs ok conn edge na
  rw [face_count dfs ok one edge na] at h
  exact h

end

open GraphMinor.Compute GraphMinor.Compute.PlanarityRam

/-- The bits computed on the RAM determine an admissible LR coloring.
Using its signed contour we construct a spherical rotation of the given
graph in the combinatorial language used by the structural proof. -/
theorem recover_rotation {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (h : CSR G x) (plane : Planar G) (conn : G.Connected)
    (edge : Nonempty (Dart G)) (w : ℕ) (hw : wordSize 42 (n+1) ≤ w)
    (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w recoverProgram s t steps ∧ steps ≤ 14000*(n+1+1) ∧
      ∃ (search : Search) (color : Coloring (n+1)),
        depthFirstSearch (List.ofFn (rowView (n+1) x)).toArray = some search ∧
        SearchAt (n+1) (2*Nat.card G.edgeSet) t search ∧
        OutgoingAt (n+1) t (bucketOrder (n+1) search.edges) ∧
        (∀ i, i < search.edges.size → ∀ u v : Fin (n+1),
          search.edges[i]!.source = u.val → search.edges[i]!.target = v.val →
          (t.arrs outArr)[i]? = some (Undo.bit (color (u,v)))) ∧
        ∃ good : Signed G (search.forest (n+1)) color,
        ∃ M : Plane.Rotation n (Nat.card G.edgeSet) (Nat.card (Back (search.forest (n+1)) G)),
          M.Spherical ∧ (∀ u v, M.H u v ↔ G.Adj u v) ∧
          (∀ a, M.tail a = ((code G).symm a).val.1) ∧
          ∀ a, (code G).symm (M.step a) = faceStep good.1 good.2.2.2.1 ((code G).symm a) := by
  obtain ⟨t,k,run,tm,search,col,dfs,record,ord,good,signs⟩ := recoverProgram_spec h plane w hw s input
  exact ⟨_,_,run,tm,_,_,dfs,record,ord,signs,good,
    spherical_rotation good.1 good.2.2.2.1 conn edge good.2.2.2.2.2⟩

namespace Physical
variable {m m' f : ℕ}

private theorem transfer {α β : Type} {F : α → α} {Q : β → β} {a b : α}
    (h : Plane.Orbit F a b) (E : α ≃ β) (comm : ∀ x, Q (E x) = E (F x)) :
    Plane.Orbit Q (E a) (E b) := by
  induction h with
  | refl => exact .refl
  | next _ ih => rw [← comm];exact .next ih

private theorem transfer' {α β : Type} {F : α → α} {Q : β → β}
    (E : α ≃ β) (comm : ∀ y, E.symm (Q y) = F (E.symm y))
    {a b : β} (p : Plane.Orbit F (E.symm a) (E.symm b)) : Plane.Orbit Q a b := by
  have eq (x : α) : Q (E x) = E (F x) := by
    apply E.symm.injective
    rw [comm,E.symm_apply_apply,E.symm_apply_apply]
  simpa only [E.apply_symm_apply] using transfer p E eq

variable (M : Plane.Rotation n m f) (E : Plane.Dart m ≃ Plane.Dart m')
    (rev : ∀ a, E (Plane.rev a) = Plane.rev (E a))

include rev in
theorem tail_adj (u v : Fin (n+1)) :
    Plane.adj (fun d => M.tail (E.symm d)) u v ↔ M.H u v := by
  constructor
  · rintro ⟨d,rfl,rfl⟩
    refine ⟨E.symm d,rfl,?_⟩
    dsimp only
    rw [← E.apply_symm_apply d,← rev,E.symm_apply_apply,E.symm_apply_apply]
  · rintro ⟨d,rfl,rfl⟩
    refine ⟨E d,by simp only [E.symm_apply_apply],?_⟩
    simp only [← rev,E.symm_apply_apply]

def relabel (rev : ∀ a, E (Plane.rev a) = Plane.rev (E a)) : Plane.Rotation n m' f where
  tail a := M.tail (E.symm a)
  face a := M.face (E.symm a)
  step a := E (M.step (E.symm a))
  injective _ _ h := E.symm.injective (M.injective _ _ (E.injective h))
  surjective a := by
    obtain ⟨d,h⟩ := M.surjective (E.symm a)
    exact ⟨E d,by rw [E.symm_apply_apply,h,E.apply_symm_apply]⟩
  follows a := by
    rw [E.symm_apply_apply,M.follows]
    have eq : Plane.rev (E.symm a) = E.symm (Plane.rev a) := by
      apply E.injective
      rw [rev,E.apply_symm_apply,E.apply_symm_apply]
    rw [eq]
  stays a := by rw [E.symm_apply_apply,M.stays]
  rotation a b h := by
    refine transfer' (F := fun d => M.step (Plane.rev d)) E ?_ (M.rotation _ _ h)
    intro y
    have eq : Plane.rev (E.symm y) = E.symm (Plane.rev y) := by
      apply E.injective
      rw [rev,E.apply_symm_apply,E.apply_symm_apply]
    simp only [E.symm_apply_apply,eq]
  faceCycle a b h := transfer' E (fun _ => E.symm_apply_apply _) (M.faceCycle _ _ h)
  hasFace i := by
    obtain ⟨a,ha⟩ := M.hasFace i
    exact ⟨E a,by rw [E.symm_apply_apply,ha]⟩
  connected := by
    have eq := funext fun x => funext fun y => propext (tail_adj M E rev x y)
    rw [eq]
    exact M.connected

theorem same_edge_count (E : Plane.Dart m ≃ Plane.Dart m') : m = m' := by
  have h := Fintype.card_congr E
  simp [Plane.Dart] at h
  omega

def idx (d : Plane.Dart m) : ℕ := 2*d.1.val + d.2.toNat

def Arrays (t : State) (M : Plane.Rotation n m f) : Prop :=
  ∀ a, (t.arrs 220)[idx a]? = some (idx (M.step (Plane.rev a))) ∧
       (t.arrs 221)[idx a]? = some (idx (M.step a))

open GraphMinor.LRPlanarity Flex

theorem recorded_rotation {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    {search : Search} {order : ContourOrder (n+1)} {number : Numbering G search} {t : State}
    (p : Result G x search order number t)
    (conn : G.Connected) (edge : Nonempty (Dart G)) :
    ∃ R : Plane.Rotation n search.edges.size (Nat.card (Back (search.forest (n+1)) G)),
      R.Spherical ∧ (∀ u v, R.H u v ↔ G.Adj u v) ∧ Arrays t R ∧
      ∀ d, R.tail (number.asEquiv d) = d.val.1 := by
  obtain ⟨M,sphere,adj,tail,step⟩ :=
    spherical_rotation p.dfs p.valid conn edge p.nonalternating
  let E := (code G).symm.trans number.asEquiv
  have flip (d : Dart G) : number.asEquiv (reverse d) = Plane.rev (number.asEquiv d) := by
    apply Prod.ext
    · have eq := congrArg Prod.fst (number.rev d)
      exact Fin.ext eq
    · have eq := congrArg Prod.snd (number.rev d)
      exact eq
  have rev (a) : E (Plane.rev a) = Plane.rev (E a) := by
    change number.asEquiv ((code G).symm (Plane.rev a)) = _
    rw [reverse_decode,flip]
    rfl
  let R := relabel M E rev
  have next (d : Dart G) :
      R.step (number.asEquiv d) = number.asEquiv (faceStep p.dfs p.valid d) := by
    change number.asEquiv ((code G).symm
      (M.step ((code G) (number.asEquiv.symm (number.asEquiv d))))) = _
    rw [number.asEquiv.symm_apply_apply,step,(code G).symm_apply_apply]
  refine ⟨R,?_,fun x y => (tail_adj M E rev x y).trans (adj x y),?_,?_⟩
  · unfold Plane.Rotation.Spherical at *
    rw [← same_edge_count E]
    exact sphere
  · intro a
    obtain ⟨d,rfl⟩ := number.asEquiv.surjective a
    rw [← flip,next,next]
    exact p.arrays d
  · intro d
    change M.tail ((code G) (number.asEquiv.symm (number.asEquiv d))) = _
    rw [number.asEquiv.symm_apply_apply,tail,(code G).symm_apply_apply]

def Endpoints (t : State) (M : Plane.Rotation n m f) : Prop :=
  t.regs 37 = m ∧
    ∀ a : Plane.Dart m,
      (t.arrs (if a.2 then 37 else 36))[a.1.val]? = some (M.tail a).val

theorem endpoints {G : SimpleGraph (Fin (n+1))} {x : List ℕ} (h : CSR G x)
    {search : Search} {order : ContourOrder (n+1)} {number : Numbering G search} {t : State}
    (p : Result G x search order number t)
    {R : Plane.Rotation n search.edges.size f}
    (tail : ∀ d, R.tail (number.asEquiv d) = d.val.1) :
    Endpoints t R := by
  refine ⟨p.search.2.2.2.1,?_⟩
  intro a
  obtain ⟨d,rfl⟩ := number.asEquiv.surjective a
  rw [tail]
  obtain ⟨bound,arc⟩ := number.spec d
  obtain ⟨src,dst,_⟩ := (facts h p.computed).record bound
  let i := (number.name d).1
  have lt : i < search.edges.size := bound
  have fst : (t.arrs Field.tail.array)[i]? = some (arcOfIdx (n+1) search i).1.val := by
    rw [p.search.2.2.2.2.2.2.2.2.1.get (by simpa)]
    simp only [List.getElem_map,Array.getElem_toList,Option.some.injEq]
    exact (getElem!_pos search.edges i lt ▸ src)
  have snd : (t.arrs Field.head.array)[i]? = some (arcOfIdx (n+1) search i).2.val := by
    rw [p.search.2.2.2.2.2.2.2.2.2.1.get (by simpa)]
    simp only [List.getElem_map,Array.getElem_toList,Option.some.injEq]
    exact (getElem!_pos search.edges i lt ▸ dst)
  change (t.arrs (if (number.name d).2 then 37 else 36))[i]? = some d.val.1.val
  rw [← arc,Token.arc]
  split
  · exact snd
  · exact fst

/-- The machine writes both permutations and the endpoint table of
a spherical DFlat rotation of the input graph. Its only supplied data
are the CSR words in array zero. -/
theorem ram_rotation {G : SimpleGraph (Fin (n+1))} {x : List ℕ}
    (h : CSR G x) (plane : Planar G) (conn : G.Connected) (edge : Nonempty (Dart G))
    (w : ℕ) (hw : wordSize 42 (n+1) ≤ w) (s : State) (input : s.arrs inArr = x) :
    ∃ t steps, Exec w rotationProgram s t steps ∧ steps ≤ 16000*(n+1+1) ∧
      ∃ (m f : ℕ) (R : Plane.Rotation n m f),
        m = Nat.card G.edgeSet ∧ R.Spherical ∧ (∀ u v, R.H u v ↔ G.Adj u v) ∧
        Endpoints t R ∧ Arrays t R := by
  obtain ⟨t,steps,ex,tm,search,order,E,p⟩ := rotationProgram_spec h plane conn edge w hw s input
  obtain ⟨R,sph,adj,serial,tail⟩ := recorded_rotation p conn edge
  have size := same_edge_count (E.asEquiv.symm.trans (code G))
  exact ⟨_,_,ex,tm,_,_,R,size,sph,adj,endpoints h p tail,serial⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem retained {s t : State} {w k : ℕ} (run : Exec w rotationProgram s t k) :
    t.arrs inArr = s.arrs inArr :=
  run.arrs_eq_of_not_mem_writtenArrs (by decide +kernel)

/-- Remaining program obligation. All supplied tables, including the
rotation, are actual arrays. The graph and the proof witnesses are only
used to specify the relation between those arrays and valid outputs. -/
def EmbeddedTarget : Prop :=
  ∃ (P : Cmd) (C c : ℕ), 1 ≤ C ∧ 1 ≤ c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin (n+1))) (x : List ℕ), Planar G →
    G.Connected → Nonempty (Dart G) → CSR G x →
    ∀ m f, ∀ R : Plane.Rotation n m f, m = Nat.card G.edgeSet →
      R.Spherical → (∀ u v, R.H u v ↔ G.Adj u v) →
    ∀ w, wordSize c (n+1) ≤ w → ∀ s : State, s.arrs inArr = x →
      Endpoints s R → Arrays s R →
      ∃ t k, Exec w P s t k ∧ k ≤ C * fourColoringTimeScale (n+1) ∧ IsFourColoringOutput G (t.arrs outArr)

/-- This equivalence prices embedding reconstruction and the connected
components reduction, and leaves the connected embedded algorithm. -/
theorem target_iff_embedded : HasNLogNFourColoringAlgorithm ↔ EmbeddedTarget := by
  rw [Parts.target_iff_edge]
  constructor
  · rintro ⟨P,C,c,hC,hc,run⟩
    refine ⟨P,C,c,hC,hc,?_⟩
    intro n G x plane conn edge h _ _ _ _ _ _ w width s input _ _
    exact run _ G x plane conn edge h w width s input
  · rintro ⟨P,C,c,hC,hc,run⟩
    refine ⟨.seq rotationProgram P,16000+C,42+c,by omega,by omega,?_⟩
    intro n G x plane conn edge h w width s input
    cases n with
    | zero => exact Fin.elim0 (Classical.choice conn.nonempty)
    | succ n =>
      have wide := Nat.le_trans (wordSize_mono_left (show 42 ≤ 42+c by omega) _) width
      have rest := Nat.le_trans (wordSize_mono_left (show c ≤ 42+c by omega) _) width
      obtain ⟨t,k,ex,tm,m,f,R,count,sph,adj,ends,arrays⟩ :=
        ram_rotation h plane conn edge w wide s input
      obtain ⟨z,l,go,time,result⟩ := run n G x plane conn edge h m f R count sph adj w rest t
        ((retained ex).trans input) ends arrays
      have := Parts.budget_ge (n+1)
      exact ⟨_,_,ex.seq go,by rw [Nat.add_mul];omega,result⟩

end Physical

end DFlat.Ram
