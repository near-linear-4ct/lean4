import DFlat.Plane.Solve
import RestoreConnected
import RestoreChoice

/-! Existence of a proper four-coloring via the structural theorem.
A single obstructing cycle is sufficient for termination. This induction
does not give the nearly linear time bound of Theorem 1.1. -/
namespace DFlat.Structure
open Plane Plane.Rotation Plane.Rotation.Solve Outside Restore

private theorem subcolor {n e f m : Nat} {G : Rotation n e f} (t : G.Triangulated)
    (small : Smaller (n+1)) (lt : m < n+1)
    (v : Fin m → Fin (n+1)) (inj : ∀ i j, v i = v j → i = j)
    (conn : Connected (fun i j => G.H (v i) (v j)) (fun _ => True))
    (edge : ∀ i, ∃ j, G.H (v i) (v j)) :
    ∃ c, Coloring (fun i j => G.H (v i) (v j)) c := by
  cases m with
  | zero => exact ⟨fun _ => 0,fun i => Fin.elim0 i⟩
  | succ m =>
    obtain ⟨j,adj⟩ := edge 0
    obtain ⟨_,_,R,ok,sph,exactEdges,_⟩ :=
      G.restrict_induced t.sphere ⟨t.noLoop,t.unique⟩ v inj ⟨0,j,adj⟩ conn
    obtain ⟨c,hc⟩ := basic small lt ok sph
    exact ⟨c,fun i j e => hc _ _ ((exactEdges _ _).mpr e)⟩

theorem step_color {n e f : Nat} {G : Rotation n e f}
    (t : G.Triangulated) (small : Smaller (n+1)) : Colored G := by
  rcases Restore.structural_branch t with ⟨l,many,items,_⟩|cfg
  · have pos : 0 < l.length := by
      by_cases d : l.length = 0
      · rw [d,Nat.mul_zero] at many;omega
      · omega
    obtain ⟨ds,mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    obtain ⟨⟨obs,free⟩,_⟩ := items ds mem
    exact Solve.cycle small t obs free
  · obtain ⟨xs,_,valid,sep,_,size,_,restore⟩ := cfg
    have lt : (remaining xs).length < n+1 := by
      apply Nat.lt_of_not_ge
      intro hi
      have := Nat.mul_le_mul_left familyBound hi
      omega
    have ok := fun p h => (valid p h).1.1
    obtain ⟨c,hc⟩ := subcolor t small lt (embed xs) (fun _ _ => embed_inj)
      (residual_connected ok sep) (incident ok sep)
    obtain ⟨full,proper,_⟩ := restore c hc
    exact ⟨full,proper⟩

theorem triangulation_four_color {n e f : Nat} {G : Rotation n e f} (t : G.Triangulated) :
    ∃ paint : Fin (n+1) → Fin 4, ∀ i j, G.H i j → paint i ≠ paint j := by
  suffices all : ∀ N, Smaller N from all (n+2) G (by omega) t
  intro N
  induction N with
  | zero => intro n e f G lt;omega
  | succ N ih =>
    intro n e f G lt tri
    apply step_color tri
    intro k i j H h
    exact ih H (by omega)

#print axioms triangulation_four_color
end DFlat.Structure
