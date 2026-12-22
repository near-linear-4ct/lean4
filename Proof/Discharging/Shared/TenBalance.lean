import TenApply
import DFlat.Cartwheel.TenLedger
import MiddlePacks

namespace DFlat.Cartwheel.Tree
open Rules Structure

theorem verified_prices : PricesCorrect Minor.income Minor.payment := by
  intro n e f G t x F w i hd deg root letters angles low hi
  exact ⟨Minor.upper t hd deg root letters angles low hi,
    Minor.lower t hd deg root letters angles low hi⟩

theorem netChecked {ws : List (List Nat)} {cs : List Clauses}
    (safe : cs.length = ws.length ∧ ∀ p ∈ ws.zip cs, Safe p.1 p.2)
    (tested : Complete ledger (ws.zip cs)) :
    ∀ w ∈ ws, Impossible w := by
  apply netPack verified_prices safe
  intro p hp
  simpa [ledger_eq, accounts] using tested p hp

theorem appendChecked {as bs : List (List (List Nat))}
    (ha : ∀ w ∈ as.flatten, Impossible w) (hb : ∀ w ∈ bs.flatten, Impossible w) :
    ∀ w ∈ (as ++ bs).flatten, Impossible w := by
  intro w h
  rw [List.flatten_append] at h
  exact (List.mem_append.mp h).elim (ha w) (hb w)

theorem middle_of_checked {n e f d : Nat} {G : Plane.Rotation n e f}
    {x : Fin (n+1)} (all : ∀ w ∈ (middlePacks d).flatten, Impossible w)
    (t : G.Triangulated) (choice : d = 7 ∨ d = 8)
    (deg : t.graph.degree x = d)
    (pos : 0 < t.graph.finalCharge (phi t) x ∨
      (0 ≤ t.graph.finalCharge (phi t) x ∧ ∀ y ∈ t.graph.nb x, t.graph.degree y ≤ 6)) :
    found G (t.graph.Ball x 2) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨v,num,b,mb,m⟩ := at_middle_pack t choice deg no
  exact no (all _ (List.mem_flatten.mpr ⟨b,mb,m⟩) n e f d t choice deg num rfl pos)

end DFlat.Cartwheel.Tree
