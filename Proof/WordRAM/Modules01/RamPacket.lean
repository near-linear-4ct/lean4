import RamStreamSpec

/-! Packet separators retain the boundaries of consecutive word streams,
including empty streams. Patch assignments have separate fixed-width
record boundaries within each packet. -/

namespace DFlat.Ram.Local
open DFlat.Trace

/-- A data word follows each 1 tag, and a 0 tag ends the packet. -/
def packet (xs : List ℕ) : List ℕ :=
  xs.flatMap (fun a => [1,a]) ++ [0]

/-- Decode packets in order, taking each data word literally. A malformed
suffix contributes no complete packet. -/
def decodePackets : List ℕ → List (List ℕ)
  | [] => []
  | 0 :: ws => [] :: decodePackets ws
  | 1 :: a :: ws =>
    match decodePackets ws with
    | [] => []
    | xs :: xss => (a :: xs) :: xss
  | _ => []

private theorem decode_packet_append (xs ws : List ℕ) :
    decodePackets (packet xs ++ ws) = xs :: decodePackets ws := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change decodePackets (1 :: a :: (packet xs ++ ws)) = (a :: xs) :: decodePackets ws
    simp only [decodePackets,ih]

theorem decodePackets_flatMap (xss : List (List ℕ)) :
    decodePackets (xss.flatMap packet) = xss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => rw [List.flatMap_cons,decode_packet_append,ih]

theorem packet_injective :
    Function.Injective (fun xss : List (List ℕ) => xss.flatMap packet) := by
  intro as bs h
  simpa only [decodePackets_flatMap] using congrArg decodePackets h

/-- Equal patch streams agree on every recorded vertex of corresponding
assignments. Positive width makes each assignment contribute a record. -/
theorem record_flatMap_agrees {n : ℕ} (g : Patch) (positive : 0 < g.ring + g.inner)
    {as bs : List (Find.MapV n)} (same : as.flatMap (record g) = bs.flatMap (record g)) :
    List.Forall₂ (Find.agrees g) as bs := by
  have width (v : Find.MapV n) : (record g v).length = g.ring + g.inner := by
    simp [record]
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact .nil
    | cons b bs =>
      have lengths := congrArg List.length same
      simp only [List.flatMap_nil,List.flatMap_cons,List.length_nil,List.length_append,width] at lengths
      omega
  | cons a as ih =>
    cases bs with
    | nil =>
      have lengths := congrArg List.length same
      simp only [List.flatMap_nil,List.flatMap_cons,List.length_nil,List.length_append,width] at lengths
      omega
    | cons b bs =>
      rw [List.flatMap_cons,List.flatMap_cons] at same
      have first := congrArg (List.take (g.ring + g.inner)) same
      rw [List.take_left' (width a),List.take_left' (width b)] at first
      have rest := congrArg (List.drop (g.ring + g.inner)) same
      rw [List.drop_left' (width a),List.drop_left' (width b)] at rest
      exact .cons (record_eq_agrees first) (ih rest)

#print axioms decodePackets_flatMap
#print axioms packet_injective
#print axioms record_flatMap_agrees

end DFlat.Ram.Local
