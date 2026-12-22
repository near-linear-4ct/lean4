import DFlat.Plane.CutSideRim

namespace DFlat.Plane.Rotation.Cap
open Cut
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}
    {q : Bool} {x y : Fin (n+1)} {a b : Dart e}

abbrev Id (_G : Rotation n e f) := Fin e ⊕ Fin (n+1)
abbrev Label (_G : Rotation n e f) := Fin (f+1) ⊕ Fin (n+1)
abbrev D (G : Rotation n e f) := Arc (Id G)

variable (s : G.Sides ds) (q : Bool)

def edges : List (Id G) :=
  (s.edgeIds q).map Sum.inl ++ (ds.map G.tail).map Sum.inr

def faces : List (Label G) :=
  (s.faces q).map Sum.inl ++ (ds.map G.tail).map Sum.inr

theorem disjoint_sum {α β : Type} {l : List α} {r : List β} (a : l.Nodup) (b : r.Nodup) :
    (l.map (@Sum.inl α β) ++ r.map Sum.inr).Nodup := by
  rw [List.nodup_append]
  exact ⟨mapped _ (fun _ _ h => Sum.inl.inj h) a,
    mapped _ (fun _ _ h => Sum.inr.inj h) b,by simp⟩

theorem nodup_edges (c : G.Cycle ds) : (edges s q).Nodup :=
  disjoint_sum (s.edge_nodup q) c.simple

theorem nodup_faces (c : G.Cycle ds) : (faces s q).Nodup :=
  disjoint_sum (s.face_nodup q) c.simple

@[simp] theorem edge_length : (edges s q).length = (s.edgeIds q).length + ds.length := by
  simp [edges]

@[simp] theorem face_length : (faces s q).length = (s.faces q).length + ds.length := by
  simp [faces]

variable {q}

abbrev old (G : Rotation n e f) (d : Dart e) : D G := (.inl d.1,d.2)
abbrev up (G : Rotation n e f) (v : Fin (n+1)) : D G := (.inr v,false)
abbrev down (G : Rotation n e f) (v : Fin (n+1)) : D G := (.inr v,true)
theorem casesD (G : Rotation n e f) (d : D G) :
    (∃ a, d = old G a) ∨ (∃ x, d = up G x) ∨ ∃ x, d = down G x := by
  obtain ⟨i,b⟩ := d
  rcases i with i|x
  · exact .inl ⟨(i,b),rfl⟩
  cases b
  · exact .inr (.inl ⟨x,rfl⟩)
  · exact .inr (.inr ⟨x,rfl⟩)

@[simp] theorem flip_old (d : Dart e) : flip (old G d) = old G (rev d) := rfl
@[simp] theorem flip_up (v : Fin (n+1)) : flip (up G v) = down G v := rfl
@[simp] theorem flip_down (v : Fin (n+1)) : flip (down G v) = up G v := rfl

def tail (G : Rotation n e f) : D G → Option (Fin (n+1))
  | (.inl i,b) => some (G.tail (i,b))
  | (.inr x,false) => some x
  | (.inr _,true) => none

@[simp] theorem tail_old (a : Dart e) : tail G (old G a) = some (G.tail a) := rfl
@[simp] theorem tail_up (x : Fin (n+1)) : tail G (up G x) = some x := rfl
@[simp] theorem tail_down (x : Fin (n+1)) : tail G (down G x) = none := rfl

@[simp] theorem old_mem : (old G a).1 ∈ edges s q ↔ a.1 ∈ s.edgeIds q := by simp [edges]
@[simp] theorem up_mem : (up G x).1 ∈ edges s q ↔ x ∈ ds.map G.tail := by simp [edges]
@[simp] theorem down_mem : (down G x).1 ∈ edges s q ↔ x ∈ ds.map G.tail := by simp [edges]

variable (r : Rim G ds q)

def step (s : G.Sides ds) (r : Rim G ds q) : D G → D G
  | (.inl i,b) => if s.faceColor (G.face (i,b)) = q then old G (G.step (i,b)) else up G (G.head (i,b))
  | (.inr x,false) => down G (r.prev x)
  | (.inr x,true) => old G (r.out x)

def face (s : G.Sides ds) (r : Rim G ds q) : D G → Label G
  | (.inl i,b) => if s.faceColor (G.face (i,b)) = q then .inl (G.face (i,b)) else .inr (G.tail (i,b))
  | (.inr x,false) => .inr (r.prev x)
  | (.inr x,true) => .inr x

@[simp] theorem step_up (x) : step s r (up G x) = down G (r.prev x) := rfl
@[simp] theorem step_down (x) : step s r (down G x) = old G (r.out x) := rfl
@[simp] theorem face_up (x) : face s r (up G x) = .inr (r.prev x) := rfl
@[simp] theorem face_down (x) : face s r (down G x) = .inr x := rfl

theorem step_in (h : s.on q a) : step s r (old G a) = old G (G.step a) :=
  ite_eq_left h
theorem step_out (h : ¬ s.on q a) : step s r (old G a) = up G (G.head a) :=
  ite_eq_right h
theorem face_in (h : s.on q a) : face s r (old G a) = .inl (G.face a) :=
  ite_eq_left h
theorem face_out (h : ¬ s.on q a) : face s r (old G a) = .inr (G.tail a) :=
  ite_eq_right h

theorem next_in (h : s.on q a) : s.on q (G.step a) := by rwa [Sides.on,G.stays]

theorem adjacency (free : G.Chordless ds) (q : Bool) (u v) :
    s.cap q u v ↔ ∃ d : D G, d.1 ∈ edges s q ∧ tail G d = u ∧ tail G (flip d) = v := by
  constructor
  · cases u <;> cases v
    · exact False.elim
    · intro m
      exact ⟨down G _,(down_mem s).mpr m,rfl,rfl⟩
    · intro m
      exact ⟨up G _,(up_mem s).mpr m,rfl,rfl⟩
    · rintro ⟨⟨d,rfl,rfl⟩,a,b⟩
      exact ⟨old G d,(old_mem s).mpr ((s.edge_iff free).mpr ⟨⟨d,rfl,rfl⟩,a,b⟩),rfl,rfl⟩
  · rintro ⟨d,h,rfl,rfl⟩
    rcases casesD G d with ⟨a,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
    · exact (s.edge_iff free).mp ((old_mem s).mp h)
    · exact (up_mem s).mp h
    · exact (down_mem s).mp h

variable {s}
theorem loopless (t : G.Triangulated) (d : D G) : tail G d ≠ tail G (flip d) := by
  rcases casesD G d with ⟨a,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · exact fun e => t.noLoop a (Option.some.inj e)
  · simp
  · simp

theorem unique (t : G.Triangulated) (a b : D G)
    (h : tail G a = tail G b) (k : tail G (flip a) = tail G (flip b)) : a = b := by
  rcases casesD G a with ⟨p,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases casesD G b with ⟨d,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩ <;>
      simp only [tail_old,tail_up,tail_down,flip_old,flip_up,flip_down,Option.some.injEq] at h k
  · rw [t.unique p d h k]
  all_goals first | contradiction | rw [h] | rw [k]

end DFlat.Plane.Rotation.Cap
