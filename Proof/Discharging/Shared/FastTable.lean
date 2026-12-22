import PackedTables

namespace DFlat.Cartwheel.Cover
open Plane Rules Rules.Wheel Structure Trace

theorem get_from_block {α : Type} {xs block : List α} {start count i off : Nat}
    (same : (xs.drop start).take count = block) (lt : off < count)
    (index : start + off = i) (bound : i < xs.length) {value : α}
    (entry : block[off]? = some value) : xs[i]'bound = value := by
  rw [← same, List.getElem?_take_of_lt lt, List.getElem?_drop, index,
    List.getElem?_eq_getElem bound] at entry
  exact Option.some.inj entry

theorem catalogue_from_block {block : List Patch} {start count i off : Nat}
    (same : (AllD.patches.drop start).take count = block) (lt : off < count)
    (index : start + off = i) (valid : i < 8200) {value : Patch}
    (entry : block[off]? = some value) :
    catalogue (Fin.ofNat 8202 i) = value := by
  have indexEq : (Fin.ofNat 8202 i).val = i := Nat.mod_eq_of_lt (by omega)
  have valid' : (Fin.ofNat 8202 i).val < 8200 := by rwa [indexEq]
  unfold catalogue
  rw [dite_eq_left valid']
  unfold AllD.entry
  simpa only [indexEq] using get_from_block same lt index (AllD.count.symm ▸ valid) entry

theorem schedule_from_block {block : List Schedule} {start count i off : Nat}
    (same : (schedules.drop start).take count = block) (lt : off < count)
    (index : start + off = i) (valid : i < 8200) {value : Schedule}
    (entry : block[off]? = some value) :
    schedule (Fin.ofNat 8202 i) = value := by
  have indexEq : (Fin.ofNat 8202 i).val = i := Nat.mod_eq_of_lt (by omega)
  have valid' : (Fin.ofNat 8202 i).val < 8200 := by rwa [indexEq]
  unfold schedule
  rw [dite_eq_left valid']
  simpa only [indexEq] using get_from_block same lt index (schedule_count.symm ▸ valid) entry

structure ProbeRow where
  id : Fin 8202
  patch : Patch
  spokes : Schedule
  patch_eq : catalogue id = patch
  spokes_eq : schedule id = spokes

def fitsExplicit (k : Key) (m : Probe.Evidence) (r : ProbeRow) :=
  m.id == r.id &&
  Probe.check r.patch r.spokes.1 r.spokes.2 m (Fan.triangles k.base) &&
  (Probe.needs r.patch m).all (meets k)

theorem fits_of_explicit {k : Key} {m : Probe.Evidence} {r : ProbeRow}
    (ok : fitsExplicit k m r = true) : fits k m = true := by
  simp only [fitsExplicit, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨id,check⟩,needs⟩ := ok
  simpa only [fits, Structure.start, Structure.rest, id, r.patch_eq, r.spokes_eq, Bool.and_eq_true] using And.intro check needs

def checkExplicit : List Key → List Probe.Evidence → List ProbeRow → Bool
  | [], [], [] => true
  | k::ks, m::ms, r::rs => fitsExplicit k m r && checkExplicit ks ms rs
  | _, _, _ => false

theorem checkedExplicit {ks : List Key} (ms : List Probe.Evidence) (rs : List ProbeRow)
    (ok : checkExplicit ks ms rs = true) : Packed ks := by
  apply table_sound ms
  induction ks generalizing ms rs with
  | nil => cases ms <;> cases rs <;> first | rfl | contradiction
  | cons k ks ih =>
    cases ms <;> cases rs
    all_goals try contradiction
    next m ms r rs =>
      obtain ⟨thisRow, remaining⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨fits_of_explicit thisRow, ih ms rs remaining⟩

end DFlat.Cartwheel.Cover
