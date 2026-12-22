import DFlat.Cycles.Local

namespace DFlat.Plane.Rotation
variable {n e f : Nat} {G : Rotation n e f} {ds : List (Dart e)}

/-- The rows are the vertex rotations read from the embedding.
Completeness of the rows is the only order assumption for this search. -/
structure Rows (G : Rotation n e f) where
  incident : Fin (n+1) → List (Dart e)
  mem : ∀ x d, d ∈ incident x ↔ G.tail d = x
  size : ∀ (h : G.Triangulated) x, (incident x).length = h.graph.degree x

namespace Rows
variable (r : Rows G)

def segment {G : Rotation n e f} : Fin (n+1) → List (Dart e) → Fin (n+1) → Bool
  | v, [], w => v == w
  | v, d::ds, w => G.tail d == v && segment (G:=G) (G.head d) ds w

theorem segment_ok (x y) : segment (G:=G) x ds y = true ↔ G.Walk x ds y := by
  induction ds generalizing x with
  | nil => simp [segment,Walk]
  | cons a l ih => simp only [segment,Walk,Bool.and_eq_true,beq_iff_eq,ih]

def simple (G : Rotation n e f) (ds : List (Dart e)) :=
  decide (3 ≤ ds.length) && decide (ds.map G.tail).Nodup &&
  match ds with
  | [] => false
  | d::_ => segment (G:=G) (G.tail d) ds (G.tail d)

theorem simple_ok : simple G ds = true ↔ G.Cycle ds := by
  constructor
  · intro h
    simp only [simple,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1.1,?_,h.1.2⟩
    cases ds with
    | nil => exact False.elim (by simpa using h.1.1)
    | cons d ds => exact ⟨_,(segment_ok _ _).mp h.2⟩
  · rintro ⟨len,⟨x,path⟩,nd⟩
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have eq : G.tail d = x := path.1
      subst x
      simp only [simple,decide_eq_true len,decide_eq_true nd,(segment_ok _ _).mpr path,
        Bool.and_true]

def low (ds : List (Dart e)) :=
  ds.all (fun a => (r.incident (G.tail a)).length ≤ 12)

def noChord (ds : List (Dart e)) :=
  ds.all fun a => (r.incident (G.tail a)).all fun b =>
    !(ds.map G.tail).contains (G.head b) || ds.contains b || ds.contains (rev b)

theorem noChord_ok : r.noChord ds = true ↔ G.Chordless ds := by
  simp only [noChord,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,List.contains_iff_mem,r.mem]
  constructor
  · intro h b x y
    obtain ⟨a,m,eq⟩ := List.mem_map.mp x
    rcases h a m b eq.symm with (no|inD)|inR
    · exact False.elim (no (List.contains_iff_mem.mpr y))
    · exact .inl inD
    · exact .inr inR
  · intro h a m b eq
    by_cases t : G.head b ∈ ds.map G.tail
    · exact (h b (List.mem_map.mpr ⟨_,m,eq.symm⟩) t).imp_left Or.inr
    · exact .inl (.inl (mt List.contains_iff_mem.mp t))

def inspect (G : Rotation n e f) (ds : List (Dart e)) (q : Bool) :=
  let side := if q then ds else ds.map rev
  side.all (fun d => !(ds.map G.tail).contains (G.opposite d)) &&
    (ds.length != 5 || side.any (fun a => side.any (fun b => G.opposite a != G.opposite b)))

theorem inspect_ok (q) : inspect G ds q = true ↔ G.Seen ds q := by
  let side := if q then ds else ds.map rev
  have mem (d) : d ∈ side ↔ borders ds q d := by
    cases q
    · simp only [side,borders,Bool.false_eq_true,ite_false,List.mem_map]
      constructor
      · rintro ⟨a,ha,rfl⟩; simpa
      · exact fun h => ⟨_,h,rev_rev _⟩
    · rfl
  change (side.all _ && (_ || side.any _)) = true ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
    Bool.eq_false_iff,List.any_eq_true,bne_iff_ne,mem,Seen,off]
  grind

def check (ds : List (Dart e)) :=
  decide (ds.length ≤ 5) && r.low ds && simple G ds && r.noChord ds &&
    inspect G ds false && inspect G ds true

theorem valid (t : G.Triangulated) :
    r.check ds = true ↔ G.Obstructing ds ∧ G.Chordless ds ∧
      ∀ v ∈ ds.map G.tail, t.graph.degree v ≤ 12 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,noChord_ok,simple_ok,inspect_ok]
  have eq : r.low ds = true ↔ ∀ v ∈ ds.map G.tail, t.graph.degree v ≤ 12 := by
    simp only [low,List.all_eq_true,decide_eq_true_eq,r.size t,List.mem_map]
    grind
  constructor
  · rintro ⟨⟨⟨⟨⟨len,h⟩,cy⟩,free⟩,a⟩,b⟩
    exact ⟨(obstructing_iff t cy free).mpr ⟨len,by intro q;cases q <;> assumption⟩,free,eq.mp h⟩
  · rintro ⟨obs,free,l⟩
    have h := (obstructing_iff t obs.1 free).mp obs
    exact ⟨⟨⟨⟨⟨h.1,eq.mpr l⟩,obs.1⟩,free⟩,h.2 _⟩,h.2 _⟩
/-- Only inspect a prefix when rejecting a high-degree vertex. -/
def boundedRow (x : Fin (n+1)) :=
  let xs := (r.incident x).take 13
  if xs.length ≤ 12 then xs else []

theorem boundedRow_le (x) : (r.boundedRow x).length ≤ 12 := by
  simp only [boundedRow]
  split <;> simp_all

theorem boundedRow_mem (t : G.Triangulated) (x) (d) :
    d ∈ r.boundedRow x ↔ G.tail d = x ∧ t.graph.degree x ≤ 12 := by
  by_cases h : (r.incident x).length ≤ 12
  · have lt : (r.incident x).length ≤ 13 := by omega
    rw [boundedRow,List.take_of_length_le lt]
    simp [h,r.mem,← r.size t]
  · simp [boundedRow,List.length_take,h,← r.size t,show ¬ min 13 (r.incident x).length ≤ 12 by omega]

def walks (x : Fin (n+1)) : Nat → List (List (Dart e))
  | 0 => [[]]
  | k+1 => (r.boundedRow x).flatMap fun d => (walks (G.head d) k).map (d::·)

theorem walks_le (x k) : (r.walks x k).length ≤ 12^k := by
  induction k generalizing x with
  | zero => simp [walks]
  | succ k ih =>
    rw [walks,Nat.pow_succ]
    exact Nat.le_trans (Charge.flatBound _ _ (by intro d _; rw [List.length_map]; exact ih _))
      (Nat.mul_le_mul_left _ (r.boundedRow_le _))

theorem generates (t : G.Triangulated) {x y} (p : G.Walk x ds y)
    (low : ∀ v ∈ ds.map G.tail, t.graph.degree v ≤ 12) :
    ds ∈ r.walks x ds.length := by
  induction ds generalizing x with
  | nil => simp [walks]
  | cons a ds ih =>
    rw [List.length_cons,walks,List.mem_flatMap]
    exact ⟨a,(r.boundedRow_mem t x a).mpr ⟨p.1,low x (List.mem_map.mpr ⟨a,List.mem_cons_self,p.1⟩)⟩,
      List.mem_map.mpr ⟨ds,ih p.2 (fun v m => low v (List.mem_cons_of_mem _ m)),rfl⟩⟩

def candidates (x : Fin (n+1)) := r.walks x 3 ++ r.walks x 4 ++ r.walks x 5

theorem candidates_le (x) : (r.candidates x).length ≤ 271296 := by
  rw [candidates,List.length_append,List.length_append]
  have a := r.walks_le x 3
  have b := r.walks_le x 4
  have c := r.walks_le x 5
  omega

def search := ((List.finRange (n+1)).flatMap r.candidates).filter r.check

theorem output_bound : r.search.length ≤ 271296 * (n+1) := by
  rw [search]
  exact Nat.le_trans (List.length_filter_le _ _) (by
    simpa using (Charge.flatBound r.candidates 271296
      (s := List.finRange (n+1)) (fun x _ => r.candidates_le x)))

theorem search_iff (t : G.Triangulated) :
    ds ∈ r.search ↔ G.Obstructing ds ∧ G.Chordless ds ∧
      ∀ v ∈ ds.map G.tail, t.graph.degree v ≤ 12 := by
  rw [search,List.mem_filter,r.valid t]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,walk⟩ := h.1.1.closed
  refine List.mem_flatMap.mpr ⟨x,List.mem_finRange _,?_⟩
  have ok := r.generates t walk h.2.2
  have := h.1.1.length
  have := h.1.2.1
  rw [candidates,List.mem_append,List.mem_append]
  have size : ds.length = 3 ∨ ds.length = 4 ∨ ds.length = 5 := by omega
  rcases size with e|e|e <;> rw [e] at ok <;> grind

end Rows
end DFlat.Plane.Rotation
