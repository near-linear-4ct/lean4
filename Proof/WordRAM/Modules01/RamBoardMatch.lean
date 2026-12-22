import RamBoardMeaning
import DFlat.Plane.CellPull

/-! Identify recorded chord positions with the equality requests. -/
namespace DFlat.Ram.Board
open Plane Tile Rotation.Laminar Classical
variable {n e f m k l : Nat} {G : Rotation n e f} {H : Rotation m k l}
  {L : List (List (Plane.Dart e))} {root : Fin (n+1)} {D : Domains n L}
  {c : Part n L} {v : Fin (m+1) → Fin (n+1)} {keep : Fin e → Prop}
  {cuts : ∀ i : Label L, Cut G root i.val} {r : G.Restriction H v keep}
  {p : Placement G c} (t : CellLayout p r cuts)
  {o : t.board.Ordering} (F : t.board.OrderedFilling o) (q : Requests p) (drop : J l → Nat)

def DropWitness (i : Label L) (y : Fin (n+1)) (j : J l) (d : Nat) : Prop :=
    BoundaryFace r i.val (pieceSide c (cuts i)) j ∧
      d < added (t.board.kind j) ∧ drop j = d+3 ∧
        v (H.tail ((t.board.poly j).dart (d+2))) = y

structure DropRows : Prop where
  complete : ∀ i y, q.drop i = some y → ∃ j d, DropWitness t drop i y j d
  sound : ∀ j d, d < added (t.board.kind j) → drop j = d+3 →
    ∃ i y, q.drop i = some y ∧ DropWitness t drop i y j d

private theorem chord_names (faces : CellFaces D c cuts r)
    {i : Label L} {y : Fin (n+1)} {j : J l} {d : Nat}
    (selected : q.drop i = some y) (witness : DropWitness t drop i y j d) :
    let a := F.ei.key (.inr (j,d))
    t.name F.toFilling (F.result.tail (a,false)) = some (p.start i) ∧
      t.name F.toFilling (F.result.tail (a,true)) = some y := by
  obtain ⟨on,fit,_,name⟩ := witness
  obtain ⟨eq,start⟩ := t.atRing faces on
  have fan : hub (t.board.kind j) = false := eq ▸ (q.valid _ _ selected).2.1
  let k' := t.board.kind j
  have good (b : Bool) := ((extra_ok k' d b).2.1).mpr fit
  have atD (b : Bool) : t.board.atD j (extra k' d b) = (.inr (j,d),b) := by
    have h := extra_ok k' d b
    rw [Tile.Board.atD,ite_eq_right (Nat.not_lt_of_ge h.1),h.2.2.1,h.2.2.2]
  have starts (b : Bool) : fromV k' (extra k' d b) = if b then d+2 else 0 := by
    have h := extra_ok k' d b
    unfold fromV
    rw [ite_eq_right (Nat.not_lt_of_ge h.1),h.2.2.1,h.2.2.2]
    cases b <;> simp [k',fan]
  have get (b : Bool) :
      F.result.tail (F.ei.key (.inr (j,d)),b) =
        F.vi.key (.inl (H.tail ((t.board.poly j).dart (if b then d+2 else 0)))) := by
    have lt0 := (counts k').1
    have ltr : d+2 < rim k' := by
      change d < added k' at fit
      unfold added at fit
      rw [show hub k' = false from fan] at fit
      simp only [Bool.false_eq_true,↓reduceIte] at fit
      omega
    have rim : (if b then d+2 else 0) < rim k' := by
      cases b
      · exact Nat.lt_of_lt_of_le (by decide : 0 < 3) lt0
      · exact ltr
    have h := F.tail_code ((t.board.locate_at (good b)).2)
    rw [atD b] at h
    change F.result.tail (F.ei.key (.inr (j,d)),b) = _ at h
    rw [h,← atD b,t.board.tail_at (good b),starts b,t.board.rim_vertex rim]
  dsimp only
  rw [get false,get true]
  exact ⟨(t.name_old F.toFilling _).trans (congrArg some start),
    (t.name_old F.toFilling _).trans (congrArg some name)⟩

theorem kill_eq (faces : CellFaces D c cuts r) (rows : DropRows t q drop)
    (a : Fin t.board.edges.length) :
    kill (drop:=drop) F a = t.kill F.toFilling q a := by
  apply Bool.eq_iff_iff.mpr
  rw [CellLayout.kill,decide_eq_true_eq]
  constructor
  · intro selected
    cases name : F.ei.read a with
    | inl x =>
      simp [kill,name] at selected
    | inr x =>
      rcases x with ⟨j,d⟩
      have m := F.ei.valid a
      rw [name] at m
      have hd : d < added (t.board.kind j) := (t.board.mem_edges _).mp m
      have eq : drop j = d+3 := by simpa [kill,name] using selected
      obtain ⟨i,y,sel,hit⟩ := rows.sound j d hd eq
      have pair := chord_names t F q drop faces sel hit
      rw [← name,F.ei.key_read] at pair
      exact ⟨i,_,_,pair.1,pair.2,.inl ⟨rfl,sel⟩⟩
  · rintro ⟨i,x,y,hx,hy,same⟩
    have verify {z} (sel : q.drop i = some z) :
        ∃ b : Fin t.board.edges.length, kill (drop:=drop) F b = true ∧
          t.name F.toFilling (F.result.tail (b,false)) = some (p.start i) ∧
          t.name F.toFilling (F.result.tail (b,true)) = some z := by
      obtain ⟨j,d,witness⟩ := rows.complete i z sel
      refine ⟨F.ei.key (.inr (j,d)),?_,chord_names t F q drop faces sel witness⟩
      rw [kill,F.ei.read_key _ ((t.board.mem_edges (.inr (j,d))).mpr witness.2.1),decide_eq_true_eq]
      exact witness.2.2.1
    rcases same with ⟨rfl,sel⟩|⟨rfl,sel⟩
    · obtain ⟨b,good,head,tail⟩ := verify sel
      have eq := F.tri.unique (a,false) (b,false)
        (t.name_inj F.toFilling hx head) (t.name_inj F.toFilling hy tail)
      have eq' : a = b := congrArg Prod.fst eq
      simpa only [eq'] using good
    · obtain ⟨b,good,head,tail⟩ := verify sel
      have eq := F.tri.unique (a,false) (b,true)
        (t.name_inj F.toFilling hx tail) (t.name_inj F.toFilling hy head)
      have eq' : a = b := congrArg Prod.fst eq
      simpa only [eq'] using good

end DFlat.Ram.Board
