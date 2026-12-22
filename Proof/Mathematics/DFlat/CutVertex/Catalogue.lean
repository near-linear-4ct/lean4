import DFlat.CutVertex.Blocks
import DFlat.CutVertex.Host
import DFlat.CutVertex.Tables

namespace DFlat.CutVertex
open Structure Plane Orientation AllD

theorem simple (c : Fin 8202) : SimpleAt (catalogue c) := by
  unfold catalogue
  split
  · next h => exact (bounds ⟨c.val,h⟩).simple
  split
  · intro x hx
    have eq : x = 3 := by simp [Internal,Small.triangle] at hx; omega
    subst x
    refine ⟨by decide +kernel,?_⟩
    intro y adj
    simp [adjacent,Small.triangle] at adj
    simp [Small.triangle]
    omega
  · intro x hx
    have eq : x = 4 := by simp [Internal,Small.square] at hx; omega
    subst x
    refine ⟨by decide +kernel,?_⟩
    intro y adj
    simp [adjacent,Small.square] at adj
    simp [Small.square]
    omega

theorem ensure (c : Fin 8202) (o : Order (catalogue c) (rows c)) :
    Local (catalogue c) (rows c) :=
  ⟨o,simple c,(catalogue_properties c).diameter,checked c⟩

end DFlat.CutVertex
