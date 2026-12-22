import DFlat.Cartwheel.NineRules
import DFlat.Cartwheel.MinorFan
import DFlat.Rules.Locality

/-! Signed transfer bounds for degree 7 and 8.
For the incoming direction a partial traversal gives necessary conditions.
For outgoing transfers the traversal must succeed and every facial corner
must also check. The compiler's instruction sequence and coverage of the
original rule are both verified below. -/
namespace DFlat.Cartwheel.Minor
open Plane Rules Rules.Rotation Rules.Wheel Flow

structure Step where
  a : Nat
  b : Nat
  back : Bool
  k : Nat
  lo : Nat
  hi : Nat

structure Program where
  weight : Nat
  lo : Nat
  hi : Nat
  targetLo : Nat
  targetHi : Nat
  ops : List Step
  faces : Triples

def expandFaces (tr : Triples) : Triples :=
  tr.flatMap fun p => [p,(p.2.1,p.2.2,p.1),(p.2.2,p.1,p.2.1)]

def enough (r : Rule) (tr : Triples) (seen : List Nat) :=
  (List.range' 1 r.rows.length).all fun i => seen.contains i &&
    (r.row i).ns.all fun j => j == 0 || (
      ((i == 1 && j == 2) || (i == 2 && j == 1) ||
        tr.any (fun p => p.1 == i && (p.2.1 == j || p.2.2 == j))) &&
      [false,true].all fun back =>
        let k := r.spin back i j
        k == 0 || tr.contains (if back then (i,k,j) else (i,j,k)))

def admissible (r : Rule) (tr : Triples) (seen : List Nat) : List Step → Bool
  | [] => enough r (expandFaces tr) seen
  | op::ops =>
    ((((seen.contains op.a && seen.contains op.b) && !(seen.contains op.k)) &&
      (op.b != 0 && op.k != 0 && r.spin op.back op.a op.b == op.k)) &&
      test r op.lo op.hi op.k) &&
    admissible r tr (op.k :: seen) ops

def verifies (r : Rule) (p : Program) :=
  ((r.amount == p.weight && test r p.lo p.hi 1) && test r p.targetLo p.targetHi 2) &&
  admissible r p.faces [1,2] p.ops

def audited : List Rule → List Program → Bool
  | [], [] => true
  | r::rs, p::ps => verifies r p && audited rs ps
  | _, _ => false

abbrev Locations := Nat → Nat

def init (a b i : Nat) := if i=1 then a else b

def save (u : Locations) (k i j : Nat) := if j=k then i else u j

def scanned (us : Locations) (tri : Triples) (faces : Triples) :=
  faces.all fun p => tri.contains (us p.1,us p.2.1,us p.2.2)

def inspect (out : Bool) (d : List Nat) (tri faces : Triples) (u : Locations) :
    List Step → Option (List Requirement)
  | [] => if out && !(scanned u tri faces) then none else some []
  | op::rest =>
    match corner tri (u op.a) (u op.b) op.back with
    | none => if out then none else some []
    | some i => attach d i op.lo op.hi (inspect out d tri faces (save u op.k i) rest)

def probe (out : Bool) (d : List Nat) (tri : Triples) (a b : Nat) (p : Program) :=
  let x := (d[a]?).getD 0
  let y := (d[b]?).getD 0
  if (p.lo ≤ x && x ≤ p.hi) && (p.targetLo ≤ y && y ≤ p.targetHi) then
    (inspect out d tri p.faces (init a b) p.ops).map (Charge.mk p.weight)
  else none

def applyAll (out : Bool) (d : List Nat) (tri : Triples) (a b : Nat) (ps : List Program) :=
  ps.filterMap (probe out d tri a b)

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
    {r : Rule} {p : Program} {F : Nat → Fin (n+1)}
    {tri faces : Triples} {d : List Nat} {i j k lo hi : Nat}

structure MapData (t : G.Triangulated) (F : Nat → Fin (n+1)) (d : List Nat) (tri : Triples) : Prop where
  exactAt : ∀ i, i < d.length → (d[i]?).getD 0 = stamp t (F i)
  angles : ∀ p ∈ tri, Turn G (F p.1) (F p.2.1) (F p.2.2)
  minimum : ∀ y, t.graph.Ext (F 0) 2 y → 5 ≤ t.graph.degree y

def amount (t : G.Triangulated) (F : Nat → Fin (n+1)) (i : Nat) := max 5 (stamp t (F i))

def Paid (t : G.Triangulated) (F : Nat → Fin (n+1)) (q : Option (List Requirement)) :=
  ∃ l, q = some l ∧ ∀ p ∈ l, accepts (amount t F) p

private theorem permitted {v : Fin (n+1)} (h : test r lo hi j = true)
    (m : (r.row j).allows (t.graph.degree v)) :
    5 ≤ hi ∧ lo ≤ stamp t v ∧ stamp t v ≤ hi := by
  simp only [Flow.test,Flow.upper,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  unfold Rules.Row.allows at m
  unfold stamp; split at h <;> omega

private theorem caught {back : Bool} {a b c : Nat}
    (spin : ∀ p ∈ tri, Turn G (F p.1) (F p.2.1) (F p.2.2))
    (seen : corner tri a b back = some c) : (frame t).step back (F a) (F b) (F c) := by
  obtain ⟨p,hp,eq⟩ := List.exists_of_findSome?_eq_some seen
  have current := spin p hp
  cases back <;> simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq] at eq
  all_goals unfold Frame.step; simp only [frame,Bool.false_eq_true,↓reduceIte]; grind

private theorem attach_upper {tail : Option (List Requirement)}
    (chart : MapData t F d tri)
    (h : 5 ≤ hi ∧ lo ≤ stamp t (F i) ∧ stamp t (F i) ≤ hi)
    (ok : Paid t F tail) : Paid t F (attach d i lo hi tail) := by
  obtain ⟨l,rfl,m⟩ := ok
  unfold attach
  split
  · next lt =>
    rw [chart.exactAt _ lt]
    simp only [h.2.1,h.2.2,decide_true,Bool.and_self,↓reduceIte]
    exact ⟨l,rfl,m⟩
  split
  · exact ⟨l,rfl,m⟩
  · refine ⟨_,rfl,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · change lo ≤ max 5 (stamp t (F i)) ∧ max 5 (stamp t (F i)) ≤ hi
      omega
    exact m _ mem

theorem incoming_ok {a b : Nat} {g : Nat → Fin (n+1)}
    (data : MapData t F d tri) (ha : a < d.length) (hb : b < d.length)
    (ok : verifies r p = true) (m : Match (frame t) (F a) (F b) r g) :
    ∃ req, probe false d tri a b p = some ⟨r.amount,req⟩ ∧
      ∀ q ∈ req, accepts (amount t F) q := by
  simp only [verifies,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨wt,A⟩,B⟩,prog⟩ := ok
  have h₁ := permitted A (m.degree 1)
  have h₂ := permitted B (m.degree 2)
  rw [m.source] at h₁
  rw [m.target] at h₂
  have aux (ops : List Step) (seen : List Nat) (u : Locations)
      (allowed : admissible r p.faces seen ops = true)
      (eq : ∀ k ∈ seen, g k = F (u k)) :
      Paid t F (inspect false d tri p.faces u ops) := by
    induction ops generalizing u seen with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons op rest ih =>
      simp only [admissible,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,beq_iff_eq,
        Bool.not_eq_true'] at allowed
      obtain ⟨⟨⟨⟨⟨x,y⟩,new⟩,⟨⟨hn,hz⟩,step⟩⟩,fit⟩,tail⟩ := allowed
      rw [inspect]
      split
      · exact ⟨[],rfl,by simp⟩
      next pos loc =>
        have ruleStep := m.face op.back op.a op.b hn (by rw [step]; exact hz)
        rw [step,eq _ x,eq _ y] at ruleStep
        have now := Frame.forced ruleStep (caught data.angles loc)
        have limit := permitted fit (m.degree _)
        rw [now] at limit
        apply attach_upper data limit
        apply ih _ _ tail
        intro k hk
        rcases List.mem_cons.mp hk with rfl|mem
        · simpa [save] using now
        · have diff : k ≠ op.k := by
            rintro rfl; simp [mem] at new
          simpa [save,diff] using eq _ mem
  obtain ⟨req,run,spec⟩ := aux p.ops [1,2] (init a b) prog (by
    intro k hk; simp at hk; rcases hk with rfl|rfl
    · exact m.source
    · exact m.target)
  refine ⟨req,?_,spec⟩
  simp [probe,data.exactAt a ha,data.exactAt b hb,h₁,h₂,run,wt]

private theorem clipped {q : Nat}
    (h : Flow.test r lo hi j = true) (p : lo ≤ q ∧ q ≤ hi) : (r.row j).allows q := by
  simp only [Flow.test,Flow.upper,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  unfold Rules.Row.allows; split at h <;> omega

private theorem clipped_at (h : Flow.test r lo hi j = true)
    (p : lo ≤ stamp t (F i) ∧ stamp t (F i) ≤ hi) :
    (r.row j).allows (amount t F i) := by
  apply clipped h
  have pos : 5 ≤ hi := by
    simp only [Flow.test,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
  unfold amount
  omega

private theorem attach_lower {tail : Option (List Requirement)} (data : MapData t F d tri)
    (h : Flow.test r lo hi j = true) (ok : Paid t F (attach d i lo hi tail)) :
    (r.row j).allows (amount t F i) ∧ Paid t F tail := by
  unfold attach at ok
  split at ok
  · next lt =>
    dsimp only at ok
    split at ok
    · next hit =>
      simp only [Bool.and_eq_true,decide_eq_true_eq,data.exactAt _ lt] at hit
      exact ⟨clipped_at h hit,ok⟩
    · obtain ⟨l,h,_⟩ := ok; contradiction
  split at ok
  · next easy =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at easy
    exact ⟨clipped h (by unfold amount stamp; omega),ok⟩
  obtain ⟨l,eq,all⟩ := ok
  obtain ⟨q,mem,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨clipped h (all _ List.mem_cons_self),
    q,mem,fun _ a => all _ (List.mem_cons_of_mem _ a)⟩

def realizes (r : Rule) (F : Nat → Fin (n+1)) (t : G.Triangulated)
    (a b : Nat) (slots : Locations) :=
  slots 1 = a ∧ slots 2 = b ∧
  (∀ i ∈ List.range' 1 r.rows.length, (r.row i).allows (amount t F (slots i))) ∧
  (∀ i j, j ≠ 0 → j ∈ (r.row i).ns → G.H (F (slots i)) (F (slots j))) ∧
  (∀ back i j, j ≠ 0 → r.spin back i j ≠ 0 →
    (frame t).step back (F (slots i)) (F (slots j)) (F (slots (r.spin back i j))))

private theorem outside {i : Nat} (h : i ∉ List.range' 1 r.rows.length) :
    r.row i = ⟨0,0,[]⟩ := by
  unfold Rule.row
  split
  · rfl
  · have lt : r.rows.length ≤ i-1 := by
      apply Classical.byContradiction
      intro small
      exact h (List.mem_range'.mpr ⟨i-1, by omega, by omega⟩)
    simp [List.getElem?_eq_none lt]

private theorem after_mem {j} (l : List Nat) (h : after j l ≠ 0) : j ∈ l := by
  induction l with
  | nil => simp [after] at h
  | cons a l ih =>
    cases l with
    | nil => simp [after] at h
    | cons b l =>
      rw [after] at h
      split at h
      · subst a; simp
      · exact List.mem_cons_of_mem _ (ih h)

private theorem spin_mem (r : Rule) (dir : Bool) (i j : Nat) (h : r.spin dir i j ≠ 0) :
    j ∈ (r.row i).ns := by
  have m := after_mem (j:=j) ((if dir then (r.row i).ns.reverse else (r.row i).ns) ++
    (if dir then (r.row i).ns.reverse else (r.row i).ns).take 1) h
  have q := (List.mem_append.mp m).elim id List.mem_of_mem_take
  cases dir <;> simpa using q

private theorem end_ok {a b : Nat} {seen : List Nat} {u : Locations}
    (data : MapData t F d tri) (edge : G.H (F a) (F b))
    (ok : enough r (expandFaces faces) seen = true)
    (root1 : u 1 = a) (root2 : u 2 = b)
    (allow : ∀ i ∈ seen, (r.row i).allows (amount t F (u i)))
    (final : scanned u tri faces = true) : realizes r F t a b u := by
  have moves : ∀ q ∈ expandFaces faces,
      Turn G (F (u q.1)) (F (u q.2.1)) (F (u q.2.2)) := by
    intro q hq
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp hq
    have turn : Turn G (F (u p.1)) (F (u p.2.1)) (F (u p.2.2)) :=
      data.angles _ (List.contains_iff_mem.mp (List.all_eq_true.mp final p hp))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact turn
    · exact (turn.rotate t).rotate t
    · exact turn.rotate t
  have domain (i j) (m : j ∈ (r.row i).ns) : i ∈ List.range' 1 r.rows.length := by
    apply Classical.byContradiction
    intro no
    rw [outside no] at m; contradiction
  simp only [enough,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    List.any_eq_true,List.contains_iff_mem] at ok
  refine ⟨root1,root2,fun i hi => allow _ (ok i hi).1,?_,?_⟩
  · intro i j hj m
    rcases (((ok i (domain i j m)).2 j m).resolve_left hj).1 with
        (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨p,hp,rfl,e⟩
    · rwa [root1,root2]
    · rw [root1,root2]
      obtain ⟨d,s,e⟩ := edge
      exact ⟨rev d,e,by rw [rev_rev]; exact s⟩
    rcases e with rfl|rfl
    · exact (moves p hp).edge
    · exact (moves p hp).again.choose_spec.edge
  · intro back i j hj hk
    have mem := spin_mem _ _ _ _ hk
    have h := (((ok i (domain i j mem)).2 j mem).resolve_left hj).2
    have hb : back ∈ [false,true] := by cases back <;> simp
    have e := (h back hb).resolve_left hk
    cases back <;> exact moves _ e

theorem emerges {a b : Nat} {req : List Requirement} {weight : Nat}
    (data : MapData t F d tri) (ha : a < d.length) (hb : b < d.length)
    (edge : G.H (F a) (F b)) (ok : verifies r p = true)
    (output : probe true d tri a b p = some ⟨weight,req⟩)
    (yes : ∀ q ∈ req, accepts (amount t F) q) :
    weight = r.amount ∧ ∃ u, realizes r F t a b u := by
  simp only [verifies,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨wt,A⟩,B⟩,prog⟩ := ok
  unfold probe at output
  dsimp only at output
  split at output
  next good =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,data.exactAt a ha,data.exactAt b hb] at good
    obtain ⟨z,run,eq⟩ := Option.map_eq_some_iff.mp output
    obtain ⟨rfl,rfl⟩ := Charge.mk.inj eq
    have aux (ops : List Step) (seen : List Nat) (u : Locations)
        (allowed : admissible r p.faces seen ops = true)
        (paid : Paid t F (inspect true d tri p.faces u ops))
        (root : u 1 = a ∧ u 2 = b ∧ 1 ∈ seen ∧ 2 ∈ seen)
        (fits : ∀ i ∈ seen, (r.row i).allows (amount t F (u i))) :
        ∃ u, realizes r F t a b u := by
      induction ops generalizing u seen with
      | nil =>
        obtain ⟨l,h,_⟩ := paid
        rw [inspect] at h
        split at h
        · contradiction
        next good =>
          exact ⟨u,end_ok data edge allowed root.1 root.2.1 fits (by simpa using good)⟩
      | cons op rest ih =>
        simp only [admissible,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,beq_iff_eq,
          Bool.not_eq_true'] at allowed
        obtain ⟨⟨⟨⟨⟨x,y⟩,new⟩,⟨⟨hn,hz⟩,step⟩⟩,fit⟩,tail⟩ := allowed
        rw [inspect] at paid
        split at paid
        · obtain ⟨_,eq,_⟩ := paid; contradiction
        next pos loc =>
          obtain ⟨val,h⟩ := attach_lower data fit paid
          have prior (j) (m : j ∈ seen) : save u op.k pos j = u j := by
            have ne : j ≠ op.k := by rintro rfl; simp [m] at new
            simp [save,ne]
          refine ih _ _ tail h ⟨(prior _ root.2.2.1).trans root.1,
            (prior _ root.2.2.2).trans root.2.1,List.mem_cons_of_mem _ root.2.2.1,
            List.mem_cons_of_mem _ root.2.2.2⟩ ?_
          intro i hi
          rcases List.mem_cons.mp hi with rfl|m
          · simpa [save] using val
          · rw [prior _ m]; exact fits _ m
    refine ⟨wt.symm,aux p.ops [1,2] (init a b) prog ⟨_,run,yes⟩
      ⟨rfl,rfl,by simp,by simp⟩ ?_⟩
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact clipped_at A good.1
    · exact clipped_at B good.2
  contradiction

theorem realizes.applies {u : Locations} (h : realizes r F t 0 i u)
    (data : MapData t F d tri) (hr : r ∈ rules) :
    Applies (frame t) (F 0) (F i) r := by
  obtain ⟨a,b,deg,adj,face⟩ := h
  have info (j) (m : j ∈ List.range' 1 r.rows.length) := by
    have z := List.all_eq_true.mp (List.all_eq_true.mp Locality.all _ hr) _ m
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at z
    exact z
  have ext (j) (m : j ∈ List.range' 1 r.rows.length) : t.graph.Ext (F 0) 2 (F (u j)) := by
    have jnz : j ≠ 0 := by obtain ⟨h,_,e⟩ := List.mem_range'.mp m; omega
    have close := (info _ m).1.2
    simp only [Locality.close,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      bne_iff_ne,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq] at close
    rw [← a]
    rcases close with (rfl|e)|⟨k,mk,⟨⟨⟨knz,hk⟩,le⟩,mem⟩⟩
    · exact .self _
    · exact .step (.self 1) (.inl rfl) ((t.adjacency _ _).mpr (adj _ _ jnz e))
    · have inside : k ∈ List.range' 1 r.rows.length := by
        apply Classical.byContradiction
        intro bad
        rw [outside bad] at mem
        contradiction
      have le' := (deg k inside).2.resolve_left hk
      unfold amount stamp at le'
      have cap : t.graph.degree (F (u k)) ≤ 8 := by omega
      exact .step (.one ((t.adjacency _ _).mpr (adj _ _ knz mk))) (.inr cap)
        ((t.adjacency _ _).mpr (adj _ _ jnz mem))
  refine ⟨F ∘ u,congrArg F a,congrArg F b,?_,adj,face⟩
  intro j
  by_cases m : j ∈ List.range' 1 r.rows.length
  · have lim := deg _ m
    have lo := data.minimum _ (ext j m)
    have hi := info _ m
    change (r.row j).allows (t.graph.degree (F (u j)))
    unfold Rules.Row.allows amount stamp at lim
    unfold Rules.Row.allows
    omega
  · rw [outside m]
    exact ⟨Nat.zero_le _,.inl rfl⟩

end DFlat.Cartwheel.Minor
