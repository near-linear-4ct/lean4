import DFlat.Plane.BoardAssemble
import DFlat.Plane.Delete

/-! Deleting a hub exposes the numbered polygon in disk order.
Use the actual spoke darts in the assembled sphere. -/
namespace DFlat.Plane.Tile.Board.Filling
open Outside
variable {n e f : Nat} {G : Rotation n e f} {B : Board G}
    (F : B.Filling) (j : J f)
noncomputable section

abbrev Node := Fin (B.vertices.length-1+1)
def point (i : Nat) : Node (B:=B) := F.vi.key (.inl (G.tail ((B.poly j).dart i)))
def pole : Node (B:=B) := F.vi.key (.inr j)
def spoke (i : Nat) := Cut.code F.ei (.inr (j,i),false)
def openGraph := delete F.result.H (fun x => x = F.pole j)

theorem spoke_label (hubbed : hub (B.kind j) = true) {i} (hi : i < rim (B.kind j)) :
    Cut.arc F.ei (F.spoke j i) = (.inr (j,i),false) := by
  apply Cut.arc_code
  apply (B.mem_edges _).mpr
  change i < added (B.kind j)
  simp [added,hubbed,hi]

theorem spoke_ends (hubbed : hub (B.kind j) = true) {i} (hi : i < rim (B.kind j)) :
    F.result.tail (F.spoke j i) = F.pole j ∧ F.result.head (F.spoke j i) = F.point j i := by
  have add : i < added (B.kind j) := by simp [added,hubbed,hi]
  have bound := (counts (B.kind j)).2.1
  have ne : i ≠ 5 := by omega
  have read := F.spoke_label j hubbed hi
  have a := B.new_ends (j:=j) add
  constructor
  · rw [← F.vi.key_read (F.result.tail _),F.tails,read,a.1]
    simp [pivot,hubbed,vertex,pole]
  · rw [Rotation.head,← F.vi.key_read (F.result.tail _),F.tails,Cut.arc_rev,read]
    change F.vi.key (B.tail (.inr (j,i),true)) = _
    rw [a.2]
    simp [target,hubbed,vertex,point,ne]

theorem point_ne (hubbed : hub (B.kind j) = true) {i} (hi : i < rim (B.kind j)) :
    F.point j i ≠ F.pole j := by
  obtain ⟨a,b⟩ := F.spoke_ends j hubbed hi
  rw [← a,← b]
  exact (F.tri.noLoop _).symm

private theorem face_numbers (b : Kind) (star : hub b = true) (i : Nat) (hi : i < rim b) :
    face b (extra b i false) = face b (extra b (successor b i) true) ∧
    successor b i < rim b := by
  have check : ∀ b : Kind, hub b = true → ∀ i : Fin 5, i.val < rim b →
      face b (extra b i.val false) = face b (extra b (successor b i.val) true) ∧
      successor b i.val < rim b := by decide +kernel
  have := (counts b).2.1
  exact check b star ⟨i,by omega⟩ hi

theorem consecutive (hubbed : hub (B.kind j) = true) {i} (hi : i < rim (B.kind j)) :
    F.result.face (F.spoke j i) = F.result.face (rev (F.spoke j (successor (B.kind j) i))) := by
  obtain ⟨same,bound⟩ := face_numbers _ hubbed i hi
  rw [← F.fi.key_read (F.result.face _),← F.fi.key_read (F.result.face (rev _)),F.faces,F.faces,
    Cut.arc_rev,F.spoke_label j hubbed hi,F.spoke_label j hubbed bound]
  change F.fi.key (j,face (B.kind j) (extra (B.kind j) i false)) =
    F.fi.key (j,face (B.kind j) (extra (B.kind j) (successor (B.kind j) i) true))
  rw [same]

def follows (b : Kind) : List Nat → Prop
  | [] | [_] => True
  | i::u::xs => successor b i = u ∧ follows b (u::xs)

theorem threaded (hubbed : hub (B.kind j) = true) (xs : List Nat)
    (valid : ∀ i ∈ xs, i < rim (B.kind j)) (chain : follows (B.kind j) xs) :
    F.result.Thread (xs.map (F.spoke j)) := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    cases xs with
    | nil => trivial
    | cons u xs =>
      have next := F.consecutive j hubbed (valid i List.mem_cons_self)
      rw [chain.1] at next
      exact ⟨next,ih (fun x h => valid x (List.mem_cons_of_mem _ h)) chain.2⟩

def indices (b : Kind) : List Nat := if rim b = 4 then [1,2,3,0] else [1,2,3,4,0]

private theorem enumeration (b : Kind) (h : hub b = true) :
    (indices b).Nodup ∧ (∀ i ∈ indices b, i < rim b) ∧ follows b (indices b) := by
  have size : rim b = 4 ∨ rim b = 5 := by
    have test : ∀ b : Kind, hub b = true → rim b = 4 ∨ rim b = 5 := by decide
    exact test b h
  rcases size with eq|eq <;> simp [indices,eq,follows,successor] <;> decide

theorem order (hubbed : hub (B.kind j) = true) {es : List (Node (B:=B) × Node (B:=B))}
    (heads : es.map Prod.snd = (indices (B.kind j)).map (F.point j)) :
    DiskOrder (F.openGraph j) es := by
  obtain ⟨nd,valid,chain⟩ := enumeration _ hubbed
  let xs := indices (B.kind j)
  have inj : (xs.map (F.spoke j)).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro i u hi hu ne eq
    have e := (F.spoke_label j hubbed (valid i hi)).symm.trans
      ((congrArg (Cut.arc F.ei) eq).trans (F.spoke_label j hubbed (valid u hu)))
    exact ne (by simpa using e)
  refine Rotation.deletion_order (G:=F.result) (I:=fun x => x = F.pole j) F.tri.sphere
    ?_ ?_ inj (F.threaded j hubbed _ valid chain) ?_
  · rintro _ _ rfl rfl
    exact .stay rfl
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have ends := F.spoke_ends j hubbed (valid i hi)
    exact ⟨ends.1,by rw [ends.2];exact F.point_ne j hubbed (valid i hi)⟩
  · rw [heads,List.map_map]
    suffices eq : xs.map (F.point j) = xs.map (F.result.head ∘ F.spoke j) by
      rw [show indices (B.kind j) = xs from rfl,eq];exact List.Sublist.refl _
    exact List.map_congr_left fun i hi => (F.spoke_ends j hubbed (valid i hi)).2.symm

end
end DFlat.Plane.Tile.Board.Filling
