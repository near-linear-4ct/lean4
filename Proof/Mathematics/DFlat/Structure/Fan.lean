import DFlat.Structure.Bounds
import DFlat.Components

/-!
Local certificates for the outer-boundary path condition, Lemma 3.1(ii).
A ring vertex meets at most four internal vertices. At every internal vertex
incident with a ring edge's two endpoints, the internal neighbors are covered
by a walk avoiding the vertex. Both properties are checked on patch.edges.
-/
namespace DFlat.Structure
open Trace Outside

def insideNeighbors (g : Patch) (v : Nat) :=
  (neighbors g v).filter fun x => g.ring ≤ x && x < g.ring + g.inner

def outsideNeighbors (g : Patch) (v : Nat) :=
  (neighbors g v).filter fun x => x < g.ring

def links (g : Patch) : List Nat → Bool
  | x :: y :: ys => (neighbors g x).contains y && links g (y :: ys)
  | _ => true

def localFan (g : Patch) (v : Nat) (path : List Nat) :=
  if path.isEmpty then
    let ext := outsideNeighbors g v
    ext.all fun x => ext.all fun y => x == y || !(neighbors g x).contains y
  else
    (insideNeighbors g v).all (fun x => path.contains x) &&
    (path.all (fun x => (g.ring ≤ x && x < g.ring + g.inner) && x != v) && links g path)

def fans (g : Patch) : Nat → List (List Nat) → Bool
  | v, [] => v == g.ring + g.inner
  | v, path :: paths => localFan g v path && fans g (v+1) paths

def checkFans (g : Patch) (paths : List (List Nat)) :=
  (List.range g.ring).all (fun x => (insideNeighbors g x).length ≤ 4) &&
  fans g g.ring paths

def fanBatch : List Patch → List (List (List Nat)) → Bool
  | [], [] => true
  | g::gs, paths::ps => checkFans g paths && fanBatch gs ps
  | _, _ => false

def FansVerified (g : Patch) : Prop := ∃ paths, checkFans g paths = true

def ListVerified (gs : List Patch) : Prop := ∀ g ∈ gs, FansVerified g

theorem fanBatch_sound {gs : List Patch} (ps : List (List (List Nat)))
    (ok : fanBatch gs ps = true) : ListVerified gs := by
  induction gs generalizing ps with
  | nil => simp [ListVerified]
  | cons g gs ih =>
    cases ps with
    | nil => simp [fanBatch] at ok
    | cons paths ps =>
      simp only [fanBatch,Bool.and_eq_true] at ok
      intro f hf
      rcases List.mem_cons.mp hf with rfl|h
      · exact ⟨paths,ok.1⟩
      · exact ih ps ok.2 _ h

theorem listVerified_append {xs ys : List Patch}
    (a : ListVerified xs) (b : ListVerified ys) : ListVerified (xs ++ ys) := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · exact a _ h
  · exact b _ h

end DFlat.Structure
