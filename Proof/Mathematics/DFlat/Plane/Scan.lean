import DFlat.Plane.Augment

/-! Single forward scan, including the newly appended darts. At a
non-triangular face only the next four steps and at most two adjacency
queries are needed to select a diagonal. The cursor is unchanged after
insertion. An already finished triangle is never disturbed. -/

namespace DFlat.Plane.Rotation.Scan
open DFlat.Plane.Rotation.Insert
variable {n e f : Nat} {G : Rotation n e f}

def done (G : Rotation n e f) (a : Dart e) := G.step (G.step (G.step a)) = a

theorem next_iff (x : Dart e) : done G (G.step x) ↔ done G x :=
  ⟨G.injective _ _,congrArg G.step⟩

theorem safe {a} (p : G.Diagonal a) {x} (hx : done G x) :
    (inserted p).step (old x) = old (G.step x) := by
  have bad : ¬ done G a := by
    intro ha
    have eq : d G a = a := ha
    have nod : [a,G.step a,c G a,d G a].Nodup := p.distinct
    rw [eq] at nod
    simp at nod
  exact (inserted_updates p).2.2.2.2.2.2.2.1 x
    (fun eq => bad (eq ▸ hx))
    (fun eq => bad ((next_iff a).mp ((next_iff (G.step a)).mp (show done G (c G a) from eq ▸ hx))))

theorem stable {a} (p : G.Diagonal a) {x} (hx : done G x) :
    done (inserted p) (old x) := by
  have hy := (next_iff x).mpr hx
  have hz := (next_iff _).mpr hy
  unfold done
  rw [safe p hx,safe p hy,safe p hz,show G.step (G.step (G.step x)) = x from hx]

def available (G : Rotation n e f) (a : Dart e) :=
  G.head a ≠ G.head (c G a) ∧ ¬ G.H (G.head a) (G.head (c G a))

theorem iff_available (h : G.Simple) (ord : 4 ≤ n+1) {a} (long : ¬ done G a) :
    G.Diagonal a ↔ available G a := by
  refine ⟨fun d => ⟨d.ne,d.fresh⟩,fun yes => ⟨?_,yes.1,yes.2⟩⟩
  obtain ⟨l,face⟩ := h.starts (by omega) long
  have sub : [a,G.step a,c G a,d G a].Sublist (a::G.step a::c G a::d G a::l) := by
    repeat' apply List.Sublist.cons_cons
    exact List.nil_sublist _
  exact sub.nodup face.1

/-- If the first two candidates fail, no lookup is needed for the last. -/
inductive Chosen (G : Rotation n e f) (x : Dart e) : Dart e → Prop
  | first (ok : available G x) : Chosen G x x
  | second (skip : ¬available G x) (ok : available G (G.step x)) : Chosen G x (G.step x)
  | third (skip : ¬available G x) (skip' : ¬available G (G.step x)) : Chosen G x (c G x)

theorem choice (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) {x} (long : ¬done G x) :
    ∃ a, Chosen G x a ∧ G.Diagonal a := by
  have more : ¬done G (G.step x) := fun ok => long ((next_iff x).mp ok)
  by_cases p : available G x
  · exact ⟨_,.first p,(iff_available h ord long).mpr p⟩
  by_cases q : available G (G.step x)
  · exact ⟨_,.second p q,(iff_available h ord more).mpr q⟩
  refine ⟨_,.third p q,?_⟩
  have cases := h.diagonal s (by omega) (a:=G.step x) more
  rw [G.prev_step] at cases
  exact (cases.resolve_left (fun d => p ⟨d.ne,d.fresh⟩)).resolve_left (fun d => q ⟨d.ne,d.fresh⟩)

def index (x : Dart e) := 2*x.1.val + x.2.toNat

theorem bound (x : Dart e) : index x < 2*e := by
  rcases x with ⟨⟨i,hi⟩,b⟩
  cases b <;> simp [index] <;> omega

theorem unique {x y : Dart e} (eq : index x = index y) : x = y := by
  rcases x with ⟨⟨i,hi⟩,b⟩
  rcases y with ⟨⟨j,hj⟩,b'⟩
  cases b <;> cases b' <;> simp [index] at * <;> omega

theorem exists_at {i : Nat} (p : i < 2*e) : ∃ x : Dart e, index x = i := by
  let k : Fin e := ⟨i/2,by omega⟩
  by_cases b : i%2=0
  · exact ⟨(k,false),by simp [index,k];omega⟩
  · exact ⟨(k,true),by simp [index,k];omega⟩

def Prefix (G : Rotation n e f) (i : Nat) := ∀ x, index x < i → done G x

theorem keep {a i} (p : G.Diagonal a) (pre : Prefix G i) (lim : i ≤ 2*e) :
    Prefix (inserted p) i := by
  intro x small
  rcases kinds x with ⟨b,rfl⟩ | rfl | rfl
  · exact stable p (pre b small)
  · simp [index,P] at small;omega
  · simp [index,Q] at small;omega

/-- One iteration tests the current dart. Move forward on a triangle,
and otherwise insert a diagonal and test again at the same index. -/
inductive Run : {e f : Nat} → Rotation n e f → Nat → Nat →
    {m g : Nat} → Rotation n m g → Prop
  | halt {e f : Nat} (G : Rotation n e f) : Run G (2*e) 0 G
  | skip {e f i steps m g : Nat} {G : Rotation n e f} {M : Rotation n m g}
      (x : Dart e) (ix : index x = i) (ok : done G x)
      (rest : Run G (i+1) steps M) : Run G i (steps+1) M
  | add {e f i steps m g : Nat} {G : Rotation n e f} {M : Rotation n m g}
      (x : Dart e) (ix : index x = i) (long : ¬done G x)
      {a} (pick : Chosen G x a) (p : G.Diagonal a)
      (rest : Run (inserted p) i steps M) : Run G i (steps+1) M

theorem Run.count {m g i k} {M : Rotation n m g} (p : Run G i k M) :
    ∃ j, G.Augments j M ∧ k+i = 2*m+j := by
  induction p with
  | halt => exact ⟨0,.done _,by omega⟩
  | skip _ _ _ _ ih =>
    obtain ⟨j,h,eq⟩ := ih
    exact ⟨j,h,by omega⟩
  | add _ _ _ _ d _ ih =>
    obtain ⟨j,h,eq⟩ := ih
    exact ⟨j+1,.add d h,by omega⟩

theorem finish (ord : 4 ≤ n+1) (fuel : Nat) :
    ∀ {e f : Nat} {G : Rotation n e f} {i}, G.Simple → G.Spherical → i ≤ 2*e → Prefix G i →
      fuel + i + e = 3*(3*(n+1)-6) →
      ∃ m g, ∃ M : Rotation n m g, Run G i fuel M ∧ M.Triangulated := by
  induction fuel with
  | zero =>
    intro e f G i h s le pre eq
    have sz := h.edge_bound s (by omega)
    have ix : i = 2*e := by omega
    subst i
    exact ⟨_,_,G,.halt _,s,ord,h.noLoop,h.unique,fun a => pre a (bound a)⟩
  | succ k ih =>
    intro e f G i h s le pre eq
    have lt : i < 2*e := by
      apply Classical.byContradiction
      intro bad
      have tr : G.Triangulated :=
        ⟨s,ord,h.noLoop,h.unique,fun a => pre a (by have := bound a;omega)⟩
      have := tr.size_exact
      omega
    obtain ⟨x,ix⟩ := exists_at lt
    by_cases ok : done G x
    · have next : Prefix G (i+1) := by
        intro y hy
        by_cases q : index y < i
        · exact pre y q
        rw [unique (x:=y) (y:=x) (by omega)]
        exact ok
      obtain ⟨m,g,M,run,tr⟩ := ih h s lt next (by omega)
      exact ⟨m,g,M,.skip x ix ok run,tr⟩
    · obtain ⟨a,choose,p⟩ := choice h s ord ok
      obtain ⟨m,g,M,run,tr⟩ :=
        ih (inserted_simple h p) (inserted_spherical s p) (by omega) (keep p pre le) (by omega)
      exact ⟨m,g,M,.add x ix ok choose p run,tr⟩

/-- N = n+1, E = e. Exactly 2(3N-6) cursor advances and 3N-6-E
insertions. The bound counts loop iterations, not RAM instructions. -/
theorem single_pass (h : G.Simple) (s : G.Spherical) (ord : 4 ≤ n+1) :
    ∃ m g, ∃ M : Rotation n m g, M.Triangulated ∧
      Run G 0 (3*(3*(n+1)-6)-e) M ∧ G.Augments (3*(n+1)-6-e) M := by
  have sz := h.edge_bound s (by omega)
  obtain ⟨m,g,M,r,t⟩ := finish ord (3*(3*(n+1)-6)-e) (i:=0) h s
    (by omega) (fun _ l => by omega) (by omega)
  obtain ⟨j,aug,nj⟩ := r.count
  have mval := t.size_exact
  rw [show j = 3*(n+1)-6-e by omega] at aug
  exact ⟨m,g,M,t,r,aug⟩

end DFlat.Plane.Rotation.Scan
