import DFlat.Flat.Single
import DFlat.Cartwheel.TenStamp

/-!
Two adjacent labelled fans. Start by matching the shared dart. A
command adds one correspondence by walking to the third vertex in
a pair of oriented triangles. There is no assumption that slots are
distinct in the host triangulation.
-/
namespace DFlat.Flat.Pair
open Plane Cartwheel Rules Rules.Rotation Rules.Wheel
abbrev Link := Nat × Nat
abbrev Move := Link × Link × Link
abbrev Input := State × Nat × State × Nat

def run (l r : Triples) : List Move → List Link → Option (List Link)
  | [], known => some known
  | (a,b,c)::ms, known =>
    if known.contains a && known.contains b &&
      l.contains (a.1,b.1,c.1) && r.contains (a.2,b.2,c.2)
    then run l r ms (c::known) else none

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {x y : Fin (n+1)} {F H : Nat → Fin (n+1)} {a b : State}
    {known pairs : List Link} {ms : List Move}

def Agree (F H : Nat → Fin (n+1)) (ls : List Link) :=
  ∀ p ∈ ls, F p.1 = H p.2

theorem forced (p : a.Realizes t x F) (q : b.Realizes t y H)
    (same : Agree F H known)
    (h : run (Fan.triangles a.word) (Fan.triangles b.word) ms known = some pairs) :
    Agree F H pairs := by
  induction ms generalizing known with
  | nil => exact (show known = pairs from Option.some.inj h) ▸ same
  | cons m ms ih =>
    obtain ⟨u,v,w⟩ := m
    rw [run] at h
    split at h
    · next ok =>
      simp only [Bool.and_eq_true,List.contains_iff_mem] at ok
      obtain ⟨⟨⟨hu,hv⟩,l⟩,r⟩ := ok
      have lhs : Turn G (F u.1) (F v.1) (F w.1) := p.spin _ l
      rw [same _ hu,same _ hv] at lhs
      apply ih _ h
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact lhs.next t (q.spin _ r)
      · exact same i m
    contradiction

def vertex (F H : Nat → Fin (n+1)) (i : Nat) := if i < 64 then F i else H (i-64)
def right (ps : List Link) (i : Nat) :=
  match ps.find? (fun p => p.2 == i) with
  | some p => if p.1 < 64 then p.1 else 64+i
  | none => 64+i

def spun (ps : List Link) (a b : State) :=
  Fan.triangles a.word ++ (Fan.triangles b.word).map
    (fun p => (right ps p.1,right ps p.2.1,right ps p.2.2))

def short (a : State) := (Fan.triangles a.word).all fun p =>
  p.1 < 64 && p.2.1 < 64 && p.2.2 < 64

theorem right_image (same : Agree F H pairs) (i : Nat) :
    vertex F H (right pairs i) = H i := by
  unfold right
  split
  · next p e =>
    have eq := same p (List.mem_of_find?_eq_some e)
    have hi := List.find?_some e
    simp only [beq_iff_eq] at hi
    split
    · next lt => simpa [vertex,lt,hi] using eq
    · simp [vertex,show ¬ 64+i<64 by omega]
  · simp [vertex,show ¬ 64+i<64 by omega]

theorem spins (p : a.Realizes t x F) (q : b.Realizes t y H) (same : Agree F H pairs)
    (small : short a = true) : ∀ u ∈ spun pairs a b,
      Turn G (vertex F H u.1) (vertex F H u.2.1) (vertex F H u.2.2) := by
  intro u hu
  rcases List.mem_append.mp hu with l|r
  · have k := List.all_eq_true.mp small u l
    simp only [Bool.and_eq_true,decide_eq_true_eq] at k
    simpa only [vertex,ite_eq_left k.1.1,ite_eq_left k.1.2,ite_eq_left k.2] using p.spin u l
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp r
  simpa only [right_image same] using q.spin z m

def edge (a : State) (i j : Nat) :=
  (Fan.triangles a.word).any fun p => p.1 == i && p.2.1 == j
def bounded (a : State) (j : Nat) :=
  j ≤ 5*a.word.length && a.hi j ≤ 8
def close (a : State) (i : Nat) :=
  i == 0 || (bounded a i &&
    (edge a 0 i || (Fan.triangles a.word).any fun p =>
      p.2.1 == i && bounded a p.1 && edge a 0 p.1))

private theorem arc (p : a.Realizes t x F) {i j} (h : edge a i j = true) :
    F j ∈ t.graph.nb (F i) := by
  obtain ⟨q,m,hq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at hq
  rw [← hq.1,← hq.2]
  exact (t.adjacency _ _).mpr (p.spin q m).edge

private theorem low (p : a.Realizes t x F) {i} (h : bounded a i = true) :
    t.graph.degree (F i) ≤ 8 := by
  simp only [bounded,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.le_trans (p.bounds i h.1).2 h.2

theorem ball (p : a.Realizes t x F) {i} (h : close a i = true) : t.graph.Ball x 2 (F i) := by
  simp only [close,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  rcases h with rfl|⟨lo,e|⟨u,m,⟨a,b⟩,c⟩⟩
  · rw [p.root]
    exact ⟨.self _,.inl rfl⟩
  · rw [← p.root]
    exact ⟨.step (.self 1) (.inl rfl) (arc p e),.inr (low p lo)⟩
  · rw [← p.root,← a]
    exact ⟨.step (.step (.self 0) (.inl rfl) (arc p c)) (.inr (low p b))
      ((t.adjacency _ _).mpr (p.spin u m).edge),.inr (low p (a.symm ▸ lo))⟩

end DFlat.Flat.Pair
