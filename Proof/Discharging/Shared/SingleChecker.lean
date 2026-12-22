import PackedTables

namespace DFlat.Cartwheel.Cover
open Structure Trace

theorem cachedFits {k : Key} {m : Probe.Evidence} {g : Patch} {s : Schedule}
    (patch : catalogue m.id = g) (schedule : Structure.schedule m.id = s)
    (ok : (Probe.check g s.1 s.2 m (Fan.triangles k.base) &&
      (Probe.needs g m).all (meets k)) = true) : fits k m = true := by
  simpa only [fits, Structure.start, Structure.rest, patch, schedule] using ok

theorem packedNil : Packed [] := by simp [Packed]

theorem packedCons {k : Key} {m : Probe.Evidence} {ks : List Key}
    (ok : fits k m = true) (rest : Packed ks) : Packed (k :: ks) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact sound ok
  · exact rest x h

end DFlat.Cartwheel.Cover
