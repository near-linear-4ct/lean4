import DFlat.Cartwheel.NineFan

namespace DFlat.Cartwheel.Minor
open Plane Rules Rules.Rotation Rules.Wheel
variable {n e f d : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem extend (t : G.Triangulated) (hd : d = 7 ∨ d = 8) (deg : t.graph.degree x = d)
    {v : Nat → Fin (n+1)} {l : List Nat} (r : v 0 = x)
    (_perm : ((rim d).map v).Perm (t.graph.nb x))
    (spin : ∀ p ∈ turns (rim d), Turn G x (v p.1) (v p.2))
    (lo : ∀ i ∈ rim d, 5 ≤ t.graph.degree (v i))
    (word : (rim d).map (stamp t ∘ v) = l) :
    ∃ F : Nat → Fin (n+1), (∀ i, i ≤ d → F i = v i) ∧
      ∀ p ∈ Fan.triangles l, Turn G (F p.1) (F p.2.1) (F p.2.2) := by
  exact Fan.extendFor t (by omega) deg r _perm spin lo word

end DFlat.Cartwheel.Minor
