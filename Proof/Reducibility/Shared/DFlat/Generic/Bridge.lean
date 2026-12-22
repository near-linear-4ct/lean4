import DFlat.Generic.Columns
import DFlat.Generic.Chunk

namespace DFlat.Slice
open Probe Trace Trit

/-- Construct the witness from the ternary conversion itself. No second
table of words, interior assignments, or inverse addresses is needed. -/
def table (r : Nat) (cnv : List Layer) := transport cnv (finish (r-1))

structure Routing (r : Nat) (gs : List Feasible.Shape) (cnv net : List Layer) : Prop where
  layout : Good gs
  conversion : disjoint cnv = true
  switches : disjoint net = true
  image : cnv.foldl exchange (domain (r-1)) = validMask gs
  lanes : checkShapes r (table r cnv) 0 gs = true
  cycle : checkCycle (validMask gs) net (table r cnv) = true

structure Program (g : Patch) (as : List Event) (b : Basis) : Prop where
  legalSteps : legal empty as
  equations : Checks g (as.foldl after empty) b
  cycles : Faithful g (as.foldl after empty)

def seed (as : List Event) (cnv : List Layer) := initial (compile empty as) cnv

variable {r p : Nat} {gs : List Feasible.Shape} {cnv net : List Layer}
  {g : Patch} {as : List Event} {b : Basis}

theorem Program.length (h : Program g as b) : g.ring-1+1 = g.ring := by
  have := h.equations.1
  omega

theorem Routing.source_valid (h : Routing r gs cnv net) (p : Nat) :
    (domain (r-1)).testBit (source cnv p) = (validMask gs).testBit p := by
  rw [←network_read h.conversion,h.image]

theorem Routing.onto (h : Routing r gs cnv net) (hr : r-1+1 = r)
    {w : Word} (len : w.length=r) (ha : Alphabet w) (hc : closed w = true) :
    ∃ p, (validMask gs).testBit p = true ∧ read (table r cnv) p = w := by
  obtain ⟨hd,he⟩ := encode_at (n:=r-1) (len.trans hr.symm) ha hc
  refine ⟨source cnv.reverse (basisCode w),?_⟩
  rw [←h.source_valid,table,transported h.conversion,source_reverse h.conversion]
  exact ⟨hd,he⟩

theorem seed_iff (prog : Program g as b) (h : Routing g.ring gs cnv net)
    (hp : (validMask gs).testBit p = true) :
    (seed as cnv).testBit p = true ↔ ∃ extra, proper g (read (table g.ring cnv) p) extra = true := by
  obtain ⟨hl,ha,hc,he⟩ := decode_at ((h.source_valid p).trans hp)
  rw [seed,initial,network_read h.conversion,table,transported h.conversion]
  have eq := initial_iff prog.legalSteps prog.equations prog.cycles (hl.trans prog.length) ha hc
  rw [he] at eq
  exact eq

theorem certified {k : Nat} (prog : Program g as b) (h : Routing g.ring gs cnv net)
    (covered : Verified gs net (seed as cnv) k (validMask gs)) :
    Certified g k := by
  intro w len ha hc
  obtain ⟨p,hp,rfl⟩ := h.onto prog.length len ha hc
  have hw := ((covered p hp).wins h.layout).boundary h.layout
  refine game_of_decoder (f:=read (table g.ring cnv)) h.layout ?_ ?_ hp hw
  · intro m pos hs
    have hl : (table g.ring cnv).length=g.ring := by
      simp [table,transport,finish,columns,prog.length]
    simpa only [Nat.zero_add] using shape_spec h.layout hl hs 0 h.lanes
  · intro v hv
    refine ⟨⟨?_,?_⟩,(seed_iff prog h hv).mp⟩
    · simp [rotates,(cycle_prev h.switches h.cycle hv).2]
    · simp [rotates,cycle_next h.switches h.cycle hv]

theorem certify_chunk {k : Nat} (prog : Program g as b) (h : Routing g.ring gs cnv net)
    (ok : checkChunk gs net (validMask gs) k (seed as cnv) = true) :
    Certified g k := by
  apply certified prog h
  simpa only [Nat.zero_add] using
    chunk_verified h.layout h.switches (start gs net (seed as cnv)) ok

end DFlat.Slice
