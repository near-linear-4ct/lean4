import SingleChecker

namespace DFlat.Cartwheel.Cover
open Structure Trace

theorem getLeft {α : Type} {as bs : List α} {i n : Nat}
    (length : as.length = n) (bound : i < n) :
    (as ++ bs)[i]? = as[i]? :=
  List.getElem?_append_left (length.symm ▸ bound)

theorem getRight {α : Type} {as bs : List α} {i n : Nat}
    (length : as.length = n) (bound : n ≤ i) :
    (as ++ bs)[i]? = bs[i-n]? := by
  rw [List.getElem?_append_right (length.symm ▸ bound), length]

theorem cachedPatch (i : Nat) (bound : i < 8200) {p : Patch}
    (checked : AllD.patches[i]? = some p) :
    catalogue (Fin.ofNat 8202 i) = p := by
  have lt : i < 8202 := by omega
  unfold catalogue AllD.entry
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt lt, dif_pos bound]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans checked)

theorem cachedSchedule (i : Nat) (bound : i < 8200) {s : Schedule}
    (checked : Structure.schedules[i]? = some s) :
    Structure.schedule (Fin.ofNat 8202 i) = s := by
  have lt : i < 8202 := by omega
  unfold Structure.schedule
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt lt, dif_pos bound]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans checked)

end DFlat.Cartwheel.Cover
