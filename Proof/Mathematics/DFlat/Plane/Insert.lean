import DFlat.Plane.Diagonal

/-! Split a face by joining opposite corners of three successive
edges. Keep every old edge number and append the new edge. The vertex
sets of the two sides can overlap anywhere along the old facial walk. -/

namespace DFlat.Plane.Rotation
open Outside
variable {n e f : Nat} {G : Rotation n e f} {a : Dart e}

namespace Insert
variable (G : Rotation n e f) (a : Dart e)

abbrev c := G.step (G.step a)
abbrev d := G.step (c G a)
def old (x : Dart e) : Dart (e+1) := (x.1.castSucc,x.2)
def P (e : Nat) : Dart (e+1) := (Fin.last e,true)
def Q (e : Nat) : Dart (e+1) := (Fin.last e,false)

@[simp] theorem old_rev (x : Dart e) : rev (old x) = old (rev x) := rfl
@[simp] theorem revP (e : Nat) : rev (P e) = Q e := rfl
@[simp] theorem revQ (e : Nat) : rev (Q e) = P e := rfl
@[simp] theorem old_inj {x y : Dart e} : old x = old y ↔ x = y := by simp [old,Prod.ext_iff,Fin.castSucc_inj]
@[simp] theorem notP (x : Dart e) : old x ≠ P e := by
  intro eq
  have hi : x.1.val = e := congrArg (fun i => i.1.val) eq
  omega
@[simp] theorem notQ (x : Dart e) : old x ≠ Q e := by
  intro eq
  have hi : x.1.val = e := congrArg (fun i => i.1.val) eq
  omega

theorem kinds (x : Dart (e+1)) : (∃ v, x = old v) ∨ x = P e ∨ x = Q e := by
  obtain ⟨i,b⟩ := x
  cases i using Fin.lastCases with
  | last => cases b <;> simp [P,Q]
  | cast j => exact .inl ⟨(j,b),rfl⟩

def extend {α : Type} (g : Dart e → α) (p q : α) (x : Dart (e+1)) :=
  Fin.lastCases (motive := fun _ => α) (if x.2 then p else q)
    (fun i => g (i,x.2)) x.1

@[simp] theorem atOld {α : Type} (g : Dart e → α) (p q : α) (x : Dart e) :
    extend g p q (old x) = g x := by simp [extend,old]
@[simp] theorem atP {α : Type} (g : Dart e → α) (p q : α) :
    extend g p q (P e) = p := by simp [extend,P]
@[simp] theorem atQ {α : Type} (g : Dart e → α) (p q : α) :
    extend g p q (Q e) = q := by simp [extend,Q]

def tail := extend G.tail (G.head a) (G.head (c G a))

def step := extend (fun x => if x = a then P e else if x = c G a then Q e else old (G.step x))
  (old (d G a)) (old (G.step a))

def face := extend (fun x => if x = G.step a ∨ x = c G a then Fin.last (f+1)
  else (G.face x).castSucc) (G.face a).castSucc (Fin.last (f+1))

@[simp] theorem stepP : step G a (P e) = old (d G a) := atP _ _ _
@[simp] theorem stepQ : step G a (Q e) = old (G.step a) := atQ _ _ _
@[simp] theorem stepA : step G a (old a) = P e := by simp [step]

variable {G a} (h : G.Diagonal a)

private theorem split (h : G.Diagonal a) :
    a ≠ G.step a ∧ a ≠ c G a ∧ a ≠ d G a ∧ G.step a ≠ c G a ∧
      G.step a ≠ d G a ∧ c G a ≠ d G a := by
  have := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.mem_nil_iff,not_or] at this
  exact ⟨this.1.1,this.1.2.1,this.1.2.2.1,this.2.1.1,this.2.1.2.1,this.2.2.1.1⟩

include h
theorem stepC : step G a (old (c G a)) = Q e := by simp [step,(split h).2.1.symm]
theorem stepB : step G a (old (G.step a)) = old (c G a) := by
  simp [step,(split h).1.symm,(split h).2.2.2.1]

omit h in
theorem step_other {x : Dart e} (neq : x ≠ a) (nc : x ≠ c G a) :
    step G a (old x) = old (G.step x) := by simp [step,neq,nc]

theorem onto (x : Dart (e+1)) : ∃ y, step G a y = x := by
  rcases kinds x with ⟨v,rfl⟩|rfl|rfl
  · obtain ⟨u,rfl⟩ := G.surjective v
    by_cases eq : u = a
    · subst u;exact ⟨Q e,stepQ _ _⟩
    by_cases pc : u = c G a
    · subst u;exact ⟨P e,stepP _ _⟩
    exact ⟨old u,step_other eq pc⟩
  · exact ⟨old a,stepA _ _⟩
  · exact ⟨_,stepC h⟩

private theorem before_old (x : Dart e) (t : Dart (e+1)) (p : step G a t = old (G.step x)) :
    t = (if x = a then Q e else if x = c G a then P e else old x) := by
  rcases kinds t with ⟨v,rfl⟩|rfl|rfl
  · by_cases q : v = a
    · subst v;rw [stepA] at p; exact False.elim (notP _ p.symm)
    by_cases r : v = c G a
    · subst v;rw [stepC h] at p;exact False.elim (notQ _ p.symm)
    rw [step_other q r,old_inj] at p
    have eq := G.injective _ _ p
    subst x
    simp [q,r]
  · rw [stepP,old_inj] at p
    have eq := G.injective (c G a) x p
    subst x
    simp [(split h).2.1.symm]
  · rw [stepQ,old_inj] at p
    have eq := G.injective _ _ p
    subst x
    simp

theorem injective (x y : Dart (e+1)) (eq : step G a x = step G a y) : x = y := by
  have pre (z : Dart (e+1)) (t : Dart (e+1)) (p : step G a t = z) :
      (z = P e → t = old a) ∧ (z = Q e → t = old (c G a)) := by
    subst z
    rcases kinds t with ⟨v,rfl⟩|rfl|rfl
    · by_cases q : v = a
      · subst v;rw [stepA];simp [P,Q]
      by_cases r : v = c G a
      · subst v;rw [stepC h];simp [P,Q]
      rw [step_other q r];simp
    · simp
    · simp
  rcases kinds (step G a y) with ⟨v,q⟩|p|p
  · obtain ⟨u,rfl⟩ := G.surjective v
    exact (before_old h u _ (eq.trans q)).trans (before_old h u _ q).symm
  · exact ((pre _ _ eq).1 p).trans ((pre _ _ rfl).1 p).symm
  · exact ((pre _ _ eq).2 p).trans ((pre _ _ rfl).2 p).symm

theorem follows (x : Dart (e+1)) : tail G a (step G a x) = tail G a (rev x) := by
  rcases kinds x with ⟨v,rfl⟩|rfl|rfl
  · by_cases q : v = a
    · subst v;simp [tail]
    by_cases r : v = c G a
    · subst v;rw [stepC h];simp [tail]
    simp [step_other q r,tail,G.follows]
  · simp [tail,d,G.follows]
  · simp [tail,G.follows]

theorem stays (x : Dart (e+1)) : face G a (step G a x) = face G a x := by
  obtain ⟨ab,ac,_,bc,bd,cd⟩ := split h
  rcases kinds x with ⟨v,rfl⟩|rfl|rfl
  · by_cases q : v = a
    · subst v;simp [face,ab,ac]
    by_cases r : v = c G a
    · subst v;rw [stepC h];simp [face]
    by_cases b : v = G.step a
    · subst v;rw [stepB h];simp [face]
    have nb : G.step v ≠ G.step a := fun p => q (G.injective _ _ p)
    have nc : G.step v ≠ c G a := fun p => b (G.injective _ _ p)
    rw [step_other q r]
    simp [face,nb,nc,b,r,G.stays]
  · rw [stepP]
    simp only [face,atP,atOld]
    rw [ite_eq_right (fun p => p.elim bd.symm cd.symm)]
    simp [d,c,G.stays]
  · simp [face]

omit h in
private theorem join {α : Type} {p : α → α} {x y z} (u : Orbit p x y) (v : Orbit p y z) :
    Orbit p x z := by
  induction v with
  | refl => exact u
  | next _ ih => exact .next ih

abbrev spin (G : Rotation n e f) (a : Dart e) := fun x => step G a (rev x)

theorem rotation (x y : Dart (e+1)) (same : tail G a x = tail G a y) :
    Orbit (spin G a) x y := by
  have stretch (b : Dart e) :
      Orbit (spin G a) (old b) (old (G.step (rev b))) := by
    by_cases p : rev b = a
    · have arc : spin G a (spin G a (old b)) = old (G.step (rev b)) := by
        simp [spin,p]
      rw [← arc]
      exact .next (.next .refl)
    by_cases q : rev b = c G a
    · have arc : spin G a (spin G a (old b)) = old (G.step (rev b)) := by
        simp only [spin,old_rev,q,stepC h,revQ,stepP]
      rw [← arc]
      exact .next (.next .refl)
    have arc : spin G a (old b) = old (G.step (rev b)) := by
      rw [spin,old_rev,step_other p q]
    rw [← arc]
    exact .next .refl
  have oldPath {v w} (p : Orbit (fun b => G.step (rev b)) v w) :
      Orbit (spin G a) (old v) (old w) := by
    induction p with
    | refl => exact .refl
    | next _ ih => exact join ih (stretch _)
  have first : ∃ v, tail G a x = G.tail v ∧ Orbit (spin G a) x (old v) := by
    rcases kinds x with ⟨v,rfl⟩|rfl|rfl
    · exact ⟨v,by simp [tail],.refl⟩
    · exact ⟨G.step a,by simp [tail,G.follows],by
        have p : spin G a (P e) = old (G.step a) := by simp [spin]
        rw [← p]; exact .next .refl⟩
    · exact ⟨d G a,by simp [tail,d,G.follows],by
        have p : spin G a (Q e) = old (d G a) := by simp [spin]
        rw [← p]; exact .next .refl⟩
  have last : ∃ w, tail G a y = G.tail w ∧ Orbit (spin G a) (old w) y := by
    rcases kinds y with ⟨v,rfl⟩|rfl|rfl
    · exact ⟨v,by simp [tail],.refl⟩
    · exact ⟨rev a,by simp [tail],by
        have p : spin G a (old (rev a)) = P e := by simp [spin]
        rw [← p];exact .next .refl⟩
    · exact ⟨rev (c G a),by simp [tail],by
        have p : spin G a (old (rev (c G a))) = Q e := by simp [spin,stepC h]
        rw [← p];exact .next .refl⟩
  obtain ⟨v,sv,xv⟩ := first
  obtain ⟨w,sw,wy⟩ := last
  exact join (join xv (oldPath (G.rotation _ _ (sv.symm.trans (same.trans sw))))) wy

def project (G : Rotation n e f) (a x : Dart e) : Dart (e+1) :=
  if x = G.step a ∨ x = c G a then P e else old x

omit h in
theorem project_face (G : Rotation n e f) (a x : Dart e) :
    face G a (project G a x) = (G.face x).castSucc := by
  by_cases m : x = G.step a ∨ x = c G a
  · rw [project,ite_eq_left m,face,atP]
    rcases m with rfl|rfl <;> simp [c,G.stays]
  · simp [project,face,m]

theorem project_orbit {x y} (p : Orbit G.step x y) :
    Orbit (step G a) (project G a x) (project G a y) := by
  obtain ⟨ab,ac,_,bc,bd,cd⟩ := split h
  induction p with
  | refl => exact .refl
  | @next x _ ih =>
    refine join ih ?_
    by_cases l : x = G.step a
    · subst x
      have eq : project G a (G.step (G.step a)) = project G a (G.step a) := by
        simp [project,c]
      rw [eq]
      exact .refl
    by_cases q : x = c G a
    · subst x
      change Orbit _ (project G a (c G a)) (project G a (d G a))
      have eq : project G a (d G a) = step G a (project G a (c G a)) := by
        simp [project,bd.symm,cd.symm]
      rw [eq]
      exact .next .refl
    have im : project G a x = old x := by simp [project,q,l]
    by_cases r : x = a
    · subst x
      rw [im]
      have eq : project G a (G.step a) = step G a (old a) := by simp [project]
      rw [eq];exact .next .refl
    have miss : G.step x ≠ G.step a := fun e => r (G.injective _ _ e)
    have miss' : G.step x ≠ c G a := fun e => l (G.injective _ _ e)
    have eq : project G a (G.step x) = step G a (old x) := by
      simp [project,miss,miss',step_other r q]
    rw [im,eq];exact .next .refl

private theorem triangle {x : Dart (e+1)} (p : face G a x = Fin.last (f+1)) :
    Orbit (step G a) (Q e) x ∧ Orbit (step G a) x (Q e) := by
  have fromB : step G a (old (G.step a)) = old (c G a) := stepB h
  have toB : Orbit (step G a) (Q e) (old (G.step a)) := by
    rw [← stepQ G a];exact .next .refl
  have toC := join toB (show Orbit (step G a) (old (G.step a)) (old (c G a)) by
    rw [← fromB];exact .next .refl)
  have fromC : Orbit (step G a) (old (c G a)) (Q e) := by rw [← stepC h];exact .next .refl
  rcases kinds x with ⟨v,rfl⟩|rfl|rfl
  · rw [face,atOld] at p
    split at p
    · rename_i q
      rcases q with rfl|rfl
      · exact ⟨toB,join (by rw [← fromB];exact .next .refl) fromC⟩
      · exact ⟨toC,fromC⟩
    · have e : (G.face v).val = f+1 := congrArg Fin.val p
      omega
  · rw [face,atP] at p
    have e : (G.face a).val = f+1 := congrArg Fin.val p
    omega
  · exact ⟨.refl,.refl⟩

omit h in
private theorem from_old {x : Dart (e+1)} (p : face G a x ≠ Fin.last (f+1)) :
    ∃ v, project G a v = x := by
  rcases kinds x with ⟨v,rfl⟩|rfl|rfl
  · refine ⟨v,?_⟩
    have miss : ¬(v = G.step a ∨ v = c G a) := fun m => p (by rw [face,atOld,ite_eq_left m])
    exact ite_eq_right miss
  · exact ⟨G.step a,by simp [project]⟩
  · exact False.elim (p (atQ _ _ _))

theorem faceCycle (x y : Dart (e+1)) (eq : face G a x = face G a y) :
    Orbit (step G a) x y := by
  by_cases isNew : face G a x = Fin.last (f+1)
  · exact join (triangle h isNew).2 (triangle h (eq.symm.trans isNew)).1
  obtain ⟨v,rfl⟩ := from_old isNew
  obtain ⟨w,rfl⟩ := from_old (fun k => isNew (eq.trans k))
  rw [project_face,project_face,Fin.castSucc_inj] at eq
  exact project_orbit h (G.faceCycle v w eq)

omit h in
theorem hasFace (G : Rotation n e f) (a : Dart e) (i : Fin (f+1+1)) : ∃ x, face G a x = i := by
  cases i using Fin.lastCases with
  | last => exact ⟨Q e,atQ _ _ _⟩
  | cast j =>
    obtain ⟨x,rfl⟩ := G.hasFace j
    exact ⟨project G a x,project_face _ _ _⟩

omit h in
theorem add_adj (G : Rotation n e f) (a : Dart e) (x y : Fin (n+1)) (edge : G.H x y) :
    adj (tail G a) x y := by
  obtain ⟨b,rfl,rfl⟩ := edge
  exact ⟨old b,atOld _ _ _ _,by rw [old_rev,tail,atOld]⟩

omit h in
theorem connected (G : Rotation n e f) (a : Dart e) :
    Connected (adj (tail G a)) (fun _ => True) := by
  intro x y _ _
  have p := G.connected x y trivial trivial
  induction p with
  | stay h => exact .stay h
  | edge e h k => exact .edge (add_adj G a _ _ e) h k
  | rev _ ih => exact ih.rev
  | trans _ _ ih jh => exact ih.trans jh

end Insert

open DFlat.Plane.Rotation.Insert

/-- Insert a diagonal at the two prescribed occurrences of the chosen
facial walk, without changing any vertex number. -/
def inserted (p : G.Diagonal a) : Rotation n (e+1) (f+1) where
  tail := Insert.tail G a
  face := Insert.face G a
  step := Insert.step G a
  injective := Insert.injective p
  surjective := Insert.onto p
  follows := Insert.follows p
  stays := Insert.stays p
  rotation := Insert.rotation p
  faceCycle := Insert.faceCycle p
  hasFace := Insert.hasFace G a
  connected := Insert.connected G a

theorem inserted_adj (p : G.Diagonal a) (u v : Fin (n+1)) :
    (inserted p).H u v ↔ G.H u v ∨
      (u = G.head a ∧ v = G.head (c G a)) ∨
      (u = G.head (c G a) ∧ v = G.head a) := by
  constructor
  · rintro ⟨d,x,y⟩
    change Insert.tail G a d = u at x
    change Insert.tail G a (rev d) = v at y
    rcases kinds d with ⟨b,rfl⟩|rfl|rfl
    · simp only [Insert.tail,atOld,old_rev] at x y
      exact .inl ⟨b,x,y⟩
    · simp only [Insert.tail,atP,atQ,revP] at x y
      exact .inr (.inl ⟨x.symm,y.symm⟩)
    · simp only [Insert.tail,atP,atQ,revQ] at x y
      exact .inr (.inr ⟨x.symm,y.symm⟩)
  · rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact add_adj G a u v h
    · exact ⟨P e,atP _ _ _,atQ _ _ _⟩
    · exact ⟨Q e,atQ _ _ _,atP _ _ _⟩

theorem inserted_simple (h : G.Simple) (p : G.Diagonal a) : (inserted p).Simple := by
  have miss (x : Dart e) (u : G.tail x = G.head a) (v : G.head x = G.head (c G a)) : False :=
    p.fresh ⟨x,u,v⟩
  have back (x : Dart e) (u : G.tail x = G.head (c G a)) (v : G.head x = G.head a) : False :=
    p.fresh ⟨rev x,v,by rw [rev_rev];exact u⟩
  constructor
  · intro d
    change Insert.tail G a d ≠ Insert.tail G a (rev d)
    rcases kinds d with ⟨b,rfl⟩|rfl|rfl <;>
      simp only [Insert.tail,atOld,old_rev,atP,atQ,revP,revQ]
    · exact h.noLoop _
    · exact p.ne
    · exact p.ne.symm
  · intro d k x y
    change Insert.tail G a d = Insert.tail G a k at x
    change Insert.tail G a (rev d) = Insert.tail G a (rev k) at y
    rcases kinds d with ⟨u,rfl⟩|rfl|rfl <;> rcases kinds k with ⟨v,rfl⟩|rfl|rfl <;>
      simp only [Insert.tail,atOld,old_rev,atP,atQ,revP,revQ] at x y
    · exact congrArg old (h.unique u v x y)
    · exact False.elim (miss u x y)
    · exact False.elim (back u x y)
    · exact False.elim (miss v x.symm y.symm)
    · rfl
    · exact False.elim (p.ne x)
    · exact False.elim (back v x.symm y.symm)
    · exact False.elim (p.ne x.symm)
    · rfl

theorem inserted_spherical (s : G.Spherical) (p : G.Diagonal a) : (inserted p).Spherical := by
  unfold Spherical at *
  omega

/-- Only two old successor entries change. The rotation successor
array is read at the reverse dart index of the face successor array. -/
theorem inserted_updates (p : G.Diagonal a) :
    let H := inserted p
    (∀ x, H.tail (old x) = G.tail x) ∧
    H.tail (P e) = G.head a ∧ H.tail (Q e) = G.head (c G a) ∧
    H.step (old a) = P e ∧ H.step (P e) = old (d G a) ∧
    H.step (old (c G a)) = Q e ∧ H.step (Q e) = old (G.step a) ∧
    (∀ x, x ≠ a → x ≠ c G a → H.step (old x) = old (G.step x)) ∧
    (∀ x, H.face (old x) =
      if x = G.step a ∨ x = c G a then Fin.last (f+1) else (G.face x).castSucc) ∧
    H.face (P e) = (G.face a).castSucc ∧ H.face (Q e) = Fin.last (f+1) :=
  ⟨fun _ => atOld _ _ _ _,atP _ _ _,atQ _ _ _,stepA _ _,stepP _ _,stepC p,stepQ _ _,
    fun _ x y => step_other x y,by simp [inserted,Insert.face],by simp [inserted,Insert.face],
    by simp [inserted,Insert.face]⟩

theorem insert_diagonal (h : G.Simple) (s : G.Spherical) (d : G.Diagonal a) :
    ∃ M : Rotation n (e+1) (f+1), M.Simple ∧ M.Spherical ∧ (∀ x y, G.H x y → M.H x y) :=
  ⟨inserted d,inserted_simple h d,inserted_spherical s d,add_adj G a⟩

end DFlat.Plane.Rotation
