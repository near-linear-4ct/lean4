import RamDelete
import RamTwoPass

/-! For an arbitrary ordered list of accepted assignments, eliminate
exactly the interiors. The packet includes every degree needed to skip
to the next selected vertex via the read-only degrees table. -/
namespace DFlat.Ram.Mask
open GraphMinor.Compute GraphMinor.Compute.PlanarityRam Local Physical Plane
variable {n e f w a : ℕ} {G : Rotation n e f} {r : G.Rows} {s : State}

def around (r : G.Rows) (x) := ((r.incident x).map G.head).map Fin.val
def piece (B : Book) (p : MatchAt n) : Piece (n+1) :=
  ⟨supportOf B p, encodeAt B p⟩

theorem emitted (r : G.Rows) (B : Book) (p : MatchAt n) :
    emitOne (offer B r p) = (piece B p).encode (around r) := by
  simp only [emitOne,offer,item,neighbourhood,Piece.encode,piece,words,chunks,List.flatMap_map,
    List.map_flatMap,List.map_cons,around]

theorem size_piece (B : Book) (small : ∀ i, Structure.Size (B i).g)
    (p : MatchAt n) :
    (piece B p).vs.length ≤ 19 ∧ (piece B p).payload.length ≤ 41 := by
  have := small p.1
  unfold Structure.Size at this
  simp only [piece,supportOf,encodeAt,List.length_append,tag_size,record,List.length_map,
    List.length_range,Structure.vertices,List.length_range']
  omega

theorem list_cost (B : Book) (small : ∀ i, Structure.Size (B i).g)
    (ps : List (MatchAt n)) : cost (ps.map (piece B)) ≤ 1830 * ps.length + 3 := by
  unfold cost calls
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨x,y⟩ := size_piece B small p
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,
      List.length_cons,List.length_cons]
    omega

def surviving (B : Book) (ps : List (MatchAt n)) := left (ps.map (piece B))

theorem remains (B : Book) (ps : List (MatchAt n)) (x) :
    surviving B ps x = true ↔ ¬∃ p ∈ ps, x ∈ supportOf B p := by
  simp [surviving,left,calls,piece,List.flatMap_map]

/-- Only the prefix returned by Written is inspected. No assumption
on uninitialized words after that prefix is required. -/
theorem extract (B : Book) (small : ∀ i, Structure.Size (B i).g) (ps : List (MatchAt n))
    (ne : a ≠ 227) (order : s.regs 30 = n+1) (fit : n+1+10 < 2^w)
    (deg : Degrees s G) (h : ∀ i, ((r.incident i).length = Rotation.Sparse.degree G i))
    (out : Written s a (ps.map (offer B r))) (words : s.regs 147 < 2^w) :
    ∃ t k, Exec w (eraseProgram a) s t k ∧ k ≤ 15*(n+1)+15+1830*ps.length ∧
      (∀ i, (t.arrs 227)[i.val]? = some (surviving B ps i).toNat) ∧
      (∀ j : ℕ, j ≠ 157 → t.regs j = s.regs j) ∧ (∀ j : ℕ, j ≠ 227 → t.arrs j = s.arrs j) := by
  have nb (i) : (s.arrs 223)[i.val]? = some (around r i).length := by
    simp [deg i,around,h]
  obtain ⟨_,len,data⟩ := out
  have eq : (ps.map (offer B r)).flatMap emitOne =
      (ps.map (piece B)).flatMap (Piece.encode (around r)) := by
    simp only [List.flatMap_map,emitted]
  rw [eq] at len data
  obtain ⟨t,k,ex,time,post⟩ := delete _ _ ne order fit nb len data words
  have bound := list_cost B small ps
  exact ⟨_,_,ex,by omega,post⟩

#print axioms extract
end DFlat.Ram.Mask
