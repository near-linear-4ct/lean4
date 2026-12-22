import DFlat.Plane.CellPull
import DFlat.Plane.Solve

/-! Interpret the modes of Lemmas 13.1 and 13.2 on a single ring.
The resulting request can be installed in the cell on either side. -/
namespace DFlat.Plane.Rotation.Laminar.CellModes
open Outside DFlat.Cycles Tile

structure RingRequest (V : Type) where
  kind : Kind
  start : V
  drop : Option V

variable {V : Type} {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

structure RingRequest.Valid (G : Rotation n e f) (ds : List (Dart e))
    (q : RingRequest (Fin (n+1))) : Prop where
  size : rim q.kind = ds.length
  start_on : q.start ∈ ds.map G.tail
  drop_ok : ∀ y, q.drop = some y → hub q.kind = false ∧ y ∈ ds.map G.tail ∧
    y ≠ q.start ∧ ¬G.H q.start y

def RingRequest.rule [DecidableEq V] (q : RingRequest V) (boundary : List V) : Replacement V :=
  match q.drop with
  | some y => .identify q.start y
  | none =>
    if hub q.kind then .apex boundary
    else .chords q.start (boundary.filter (· != q.start))

section Requests
variable {L : List (List (Dart e))} {c : Part n L} {p : Placement G c}

def ofRequests (q : Requests p) (i : Label L) : RingRequest (Fin (n+1)) :=
  ⟨p.kind i,p.start i,q.drop i⟩

@[simp] theorem ofRequests_rule (q : Requests p) (i : Label L) :
    (ofRequests q i).rule (i.val.map G.tail) = q.rule i := by
  cases h : q.drop i <;> simp [RingRequest.rule,Requests.rule,ofRequests,h]

theorem ofRequests_valid (q : Requests p) (i : Label L) (hi : IncidentRing c i) :
    (ofRequests q i).Valid G i.val :=
  ⟨p.size i hi,p.onRing i hi,fun y h => (q.valid i y h).2⟩
end Requests

def square (x y z w : V) : Four.Diagonal → Four.Mode → RingRequest V
  | .first, .equal => ⟨1,x,some z⟩
  | .first, .different => ⟨1,x,none⟩
  | .second, .equal => ⟨1,y,some w⟩
  | .second, .different => ⟨1,y,none⟩

theorem square_spec (cy : G.Cycle ds) (free : G.Chordless ds) {x y z w : Fin (n+1)}
    (boundary : ds.map G.tail = [x,y,z,w]) (j : Four.Diagonal) (mode : Four.Mode) :
    (square x y z w j mode).Valid G ds ∧ hub (square x y z w j mode).kind = false ∧
      ∀ c : Fin (n+1) → Color, ((square x y z w j mode).rule (ds.map G.tail)).allows c →
        Four.accepts j mode (c x) (c y) (c z) (c w) := by
  have len : ds.length = 4 := by simpa using congrArg List.length boundary
  have points := cy.simple
  simp only [boundary,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at points
  have zx : z ≠ x := by grind
  have wy : w ≠ y := by grind
  have mx : x ∈ ds.map G.tail := by simp [boundary]
  have my : y ∈ ds.map G.tail := by simp [boundary]
  have mz : z ∈ ds.map G.tail := by simp [boundary]
  have mw : w ∈ ds.map G.tail := by simp [boundary]
  have arcs := boundary_arcs cy boundary
  have nxz : ¬G.H x z := Solve.noChord free mx mz
    (by rw [arcs]; simp [chain]; grind) (by rw [arcs]; simp [chain]; grind)
  have nyw : ¬G.H y w := Solve.noChord free my mw
    (by rw [arcs]; simp [chain]; grind) (by rw [arcs]; simp [chain]; grind)
  have rimSize : rim 1 = ds.length := len.symm
  cases j with
  | first =>
    cases mode with
    | equal =>
      refine ⟨⟨rimSize,mx,?_⟩,rfl,fun _ h => h⟩
      intro u h
      have eq : z = u := Option.some.inj h
      subst u
      exact ⟨rfl,mz,zx,nxz⟩
    | different =>
      refine ⟨⟨rimSize,mx,fun _ h => by contradiction⟩,rfl,?_⟩
      intro c h
      exact (h z (List.mem_filter.mpr ⟨mz,by simpa [square] using zx⟩)).symm
  | second =>
    cases mode with
    | equal =>
      refine ⟨⟨rimSize,my,?_⟩,rfl,fun _ h => h⟩
      intro u h
      have eq : w = u := Option.some.inj h
      subst u
      exact ⟨rfl,mw,wy,nyw⟩
    | different =>
      refine ⟨⟨rimSize,my,fun _ h => by contradiction⟩,rfl,?_⟩
      intro c h
      exact (h w (List.mem_filter.mpr ⟨mw,by simpa [square] using wy⟩)).symm

def pentagon (r : Five.Ring V) : Five.Mode → RingRequest V
  | .single => ⟨2,r.a,none⟩
  | .equal => ⟨2,r.a,some r.c⟩
  | .three => ⟨4,r.a,none⟩

private theorem five_positions (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem pentagon_spec (cy : G.Cycle ds) (free : G.Chordless ds)
    {r s : Five.Ring (Fin (n+1))} (boundary : ds.map G.tail = r.vertices)
    (shift : Five.Shift r s) (mode : Five.Mode) :
    (pentagon s mode).Valid G ds ∧
      ∀ c : Fin (n+1) → Color, ((pentagon s mode).rule (ds.map G.tail)).allows c ↔
        Five.Matches mode (c ∘ s.atPos) := by
  have len : ds.length = 5 := by simpa [Five.Ring.vertices] using congrArg List.length boundary
  have mem (x : Fin (n+1)) : x ∈ s.vertices ↔ x ∈ ds.map G.tail := by rw [shift.invariant,boundary]
  have ma : s.a ∈ ds.map G.tail := (mem _).mp (by simp [Five.Ring.vertices])
  have mc : s.c ∈ ds.map G.tail := (mem _).mp (by simp [Five.Ring.vertices])
  have diag := Solve.rotated shift cy free boundary
  have sizeFan : rim 2 = ds.length := len.symm
  have sizeHub : rim 4 = ds.length := len.symm
  cases mode with
  | equal =>
    refine ⟨⟨sizeFan,ma,?_⟩,fun _ => Iff.rfl⟩
    intro u eq
    have same : s.c = u := Option.some.inj eq
    subst u
    exact ⟨rfl,mc,diag.1,diag.2⟩
  | single =>
    refine ⟨⟨sizeFan,ma,fun _ h => by contradiction⟩,?_⟩
    have points : s.vertices.Nodup := by
      have nd := cy.simple
      rw [boundary] at nd
      rcases shift with rfl|rfl|rfl|rfl|rfl <;> simp [Five.Ring.vertices,Five.Ring.rot] at nd ⊢ <;> grind
    have each (i : Fin 5) : s.atPos i ∈ s.vertices := by
      rcases five_positions i with rfl|rfl|rfl|rfl|rfl
      · change s.a ∈ s.vertices; simp [Five.Ring.vertices]
      · change s.b ∈ s.vertices; simp [Five.Ring.vertices]
      · change s.c ∈ s.vertices; simp [Five.Ring.vertices]
      · change s.d ∈ s.vertices; simp [Five.Ring.vertices]
      · change s.e ∈ s.vertices; simp [Five.Ring.vertices]
    have distinct (i : Fin 5) (ne : i ≠ 0) : s.atPos i ≠ s.a := by
      simp [Five.Ring.vertices] at points
      rcases five_positions i with rfl|rfl|rfl|rfl|rfl <;> simp [Five.Ring.atPos] at * <;> grind
    intro c
    constructor
    · intro h i ne
      exact h _ (List.mem_filter.mpr ⟨(mem _).mp (each i),by simpa [pentagon] using distinct i ne⟩)
    · intro h x hx
      obtain ⟨on,ne⟩ := List.mem_filter.mp hx
      obtain ⟨i,rfl⟩ := Five.Ring.index ((mem x).mpr on)
      exact h i (fun eq => by subst i; simp [pentagon,Five.Ring.atPos] at ne)
  | three =>
    refine ⟨⟨sizeHub,ma,fun _ h => by contradiction⟩,?_⟩
    intro c
    apply Iff.trans ?_ (Five.apex_iff s c)
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a,fun x hx => h x ((mem x).mp hx)⟩
    · rintro ⟨a,h⟩
      exact ⟨a,fun x hx => h x ((mem x).mpr hx)⟩

end DFlat.Plane.Rotation.Laminar.CellModes
