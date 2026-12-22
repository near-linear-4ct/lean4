import DFlat.Plane.CutSideBoundary

/-! A side with a triangular boundary needs no extra vertex. Its
boundary becomes one face, so both recursive problems shrink even
when one of the components consists of a single vertex. -/
namespace DFlat.Plane.Rotation
open Outside Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {s : G.Sides ds} {q : Bool} {a b : Dart e}

namespace Border

variable (r : Rim G ds q) (c : G.Cycle ds) (ex : s.Exact)
def faces (s : G.Sides ds) (q : Bool) := none :: (s.faces q).map some

private def project (s : G.Sides ds) (r : Rim G ds q) (d : Dart e) :=
  if d.1 ∈ s.edgeIds q then d else r.out (G.tail d)

include ex in
theorem around (a b : Dart e) (ha : a.1 ∈ s.edgeIds q)
    (hb : b.1 ∈ s.edgeIds q) (eq : G.tail a = G.tail b) :
    Orbit (fun d => step s r (rev d)) a b := by
  let p := fun d => step s r (rev d)
  have localStep (d : Dart e) :
      Orbit p (project s r d) (project s r (G.step (rev d))) := by
    by_cases inc : s.on q (rev d)
    · have m : d.1 ∈ s.edgeIds q := s.mem_id.mpr (.inr inc)
      have n := Cap.next_in s inc
      rw [project,ite_eq_left m,project,ite_eq_left (s.mem_id.mpr (.inl n)),← step_in s r inc]
      exact .next .refl
    have move : Orbit p (project s r d) (r.out (G.tail d)) := by
      unfold project
      split
      · have h : p d = r.out (G.tail d) := by rw [show p d = _ from step_out s r inc,head,rev_rev]
        rw [← h]
        exact .next .refl
      exact .refl
    have back : G.tail (G.step (rev d)) = G.tail d := by simp [G.follows]
    rw [show project s r (G.step (rev d)) = r.out (G.tail d) by
      unfold project
      split
      · next h =>
        have out := (s.outer_iff ex).mpr ⟨h,by simpa [Sides.on,G.stays] using inc⟩
        exact (r.first _ out).symm.trans (congrArg r.out back)
      · rw [back]]
    exact move
  have traverse : ∀ d, Orbit (fun i => G.step (rev i)) a d →
      Orbit p (project s r a) (project s r d) := by
    intro d h
    induction h with
    | refl => exact .refl
    | @next d _ ih => exact ih.follow (localStep d)
  simpa only [project,ite_eq_left ha,ite_eq_left hb] using traverse b (G.rotation a b eq)

include c ex in
private theorem outside_orbit (ha : outer ds q a) (hb : outer ds q b) :
    Orbit (step s r) a b := by
  have h : ∀ x, Orbit r.move (G.tail a) x → x ∈ ds.map G.tail ∧
      Orbit (step s r) a (r.out x) := by
    intro x p
    induction p with
    | refl => exact ⟨(ha.nodes c).1,by rw [r.first a ha];exact .refl⟩
    | @next x _ ih =>
      have m := r.outer x ih.1
      refine ⟨(m.nodes c).2,?_⟩
      have z := Orbit.next ih.2
      rwa [step_out s r ((s.outer_iff ex).mp m).2] at z
  have p := (h _ (r.walk c (ha.nodes c).1 (hb.nodes c).1)).2
  rwa [r.first _ hb] at p

include c ex in
theorem along (a b : Dart e) (ha : a.1 ∈ s.edgeIds q)
    (hb : b.1 ∈ s.edgeIds q) (eq : face s q a = face s q b) :
    Orbit (step s r) a b := by
  by_cases p : s.on q a
  · by_cases m : s.on q b
    · rw [face_in s p,face_in s m] at eq
      have h : ∀ d, Orbit G.step a d → s.on q d ∧ Orbit (step s r) a d := by
        intro d path
        induction path with
        | refl => exact ⟨p,.refl⟩
        | next _ ih => exact ⟨Cap.next_in s ih.1,by rw [← step_in s r ih.1];exact .next ih.2⟩
      exact (h b (G.faceCycle _ _ (Option.some.inj eq))).2
    · rw [face_in s p,face_out s m] at eq
      contradiction
  · by_cases m : s.on q b
    · rw [face_out s p,face_in s m] at eq
      contradiction
    exact outside_orbit r c ex ((s.outer_iff ex).mpr ⟨ha,p⟩) ((s.outer_iff ex).mpr ⟨hb,m⟩)

def chart (t : G.Triangulated) (cy : G.Cycle ds) (free : G.Chordless ds)
    (exactCut : s.Exact) (r : Rim G ds q) (len : ds.length = 3) :
    Chart (s.vertices q) (s.edgeIds q) (faces s q) (s.restrict q) where
  tail := G.tail
  face := face s q
  step := step s r
  node := fun d h => s.mem_vertices.mpr ((s.edge_iff (d:=d) free).mp h).2.1
  label := by
    intro d _
    by_cases h : s.on q d
    · rw [face_in s h]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (s.mem_faces.mpr h))
    · rw [face_out s h]
      exact .head _
  valid := by
    intro d m
    by_cases h : s.on q d
    · rw [step_in s r h]
      exact s.mem_id.mpr (.inl (Cap.next_in s h))
    have out := (s.outer_iff (a:=d) exactCut).mpr ⟨m,h⟩
    rw [step_out s r h]
    exact ((s.outer_iff exactCut).mp (r.outer _ (out.nodes cy).2)).1
  follows := by
    intro d m
    by_cases h : s.on q d
    · rw [step_in s r h]
      exact G.follows _
    have out := (s.outer_iff (a:=d) exactCut).mpr ⟨m,h⟩
    rw [step_out s r h]
    exact r.start _ (out.nodes cy).2
  stays := by
    intro d m
    by_cases h : s.on q d
    · rw [step_in s r h,face_in s (Cap.next_in s h),face_in s h,G.stays]
    have out := (s.outer_iff (a:=d) exactCut).mpr ⟨m,h⟩
    rw [step_out s r h,face_out s h,
      face_out s ((s.outer_iff exactCut).mp (r.outer _ (out.nodes cy).2)).2]
  triangle := triangle r exactCut len cy t
  around := around r exactCut
  along := along r cy exactCut
  covers := by
    intro label hl
    rcases List.mem_cons.mp hl with rfl|m
    · obtain ⟨d,hd⟩ := cy.nonempty
      have edge := r.outer (G.tail d) (List.mem_map_of_mem hd)
      have k := (s.outer_iff exactCut).mp edge
      exact ⟨r.out (G.tail d),k.1,face_out s k.2⟩
    · obtain ⟨l,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨d,rfl⟩ := G.hasFace l
      exact ⟨d,s.mem_id.mpr (.inl (s.mem_faces.mp h)),face_in s (s.mem_faces.mp h)⟩
  adj := by
    intro x y
    constructor
    · rintro ⟨⟨d,rfl,rfl⟩,a,b⟩
      exact ⟨d,(s.edge_iff (d:=d) free).mpr ⟨⟨d,rfl,rfl⟩,a,b⟩,rfl,rfl⟩
    · rintro ⟨d,m,rfl,rfl⟩
      exact (s.edge_iff (d:=d) free).mp m
  conn := by
    simpa only [Connected,funext fun z => propext (s.mem_vertices (v:=z) (q:=q))] using s.closed_connected cy q
  loopless := fun d _ => t.noLoop d
  unique := fun a b _ _ => t.unique a b

end Border
end DFlat.Plane.Rotation
