import DFlat.Find.Routes

namespace DFlat.Find
open Trace Plane Plane.Rotation Structure

variable {n e f : Nat} {G : Rotation n e f} {t : G.Triangulated}
  {g : Patch} {v u : MapV n} {s : Spoke} {l : List Spoke}

private theorem recorded (r : G.Rows) (h : satisfies t g s l v)
    (ps : List Instruction) (proper : ∀ p ∈ ps, Internal g p.1 ∧ adjacent g p.1 p.2)
    (seen : List Nat) (start : MapV n) (agree : ∀ i ∈ seen, start i = v i)
    (ok : clean g) :
    ∃ w ∈ enumerate r seen start ps, ∀ i ∈ expand seen ps, w i = v i := by
  induction ps generalizing seen start with
  | nil => exact ⟨start,List.mem_cons_self,agree⟩
  | cons p ps ih =>
    have rest := fun a m => proper a (List.mem_cons_of_mem _ m)
    rw [enumerate,expand]
    split
    next m =>
      obtain ⟨hi,adj⟩ := proper p List.mem_cons_self
      have edge := (h.2.2.1 p.1 hi (v p.2)).mpr ⟨_,ok _ hi _ adj,adj,rfl⟩
      obtain ⟨d,hd,eq⟩ := edge
      have nd : d ∈ r.boundedRow (start p.1) := by
        rw [agree _ m.1,r.boundedRow_mem t]
        exact ⟨hd,h.2.2.2.2 _ ⟨p.1,hi.1,hi.2,rfl⟩⟩
      have ext : ∀ i ∈ p.2::seen, write start p.2 (G.head d) i = v i := by
        intro i mem
        by_cases same : i = p.2
        · subst i; exact (ite_eq_left rfl).trans eq
        · rw [write,ite_eq_right same]
          exact agree _ ((List.mem_cons.mp mem).resolve_left same)
      obtain ⟨w,x,y⟩ := ih rest _ _ ext
      exact ⟨w,List.mem_flatMap.mpr ⟨d,nd,x⟩,y⟩
    · exact ih rest _ _ agree

def agrees (g : Patch) (v u : MapV n) := ∀ i, i < g.ring+g.inner → u i = v i

theorem agrees.support (eq : agrees g v u) : interior g u = interior g v := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,a,b,h⟩
    exact ⟨i,a,b,(eq i b).symm.trans h⟩
  · rintro ⟨i,a,b,h⟩
    exact ⟨i,a,b,(eq i b).trans h⟩

theorem agrees.turns (eq : agrees g v u) (joinsS : joins g s)
    (rest : ∀ x ∈ l, joins g x) (h : G.Oriented v s l) : G.Oriented u s l := by
  induction l generalizing s with
  | nil => trivial
  | cons b bs ih =>
    have z := rest b List.mem_cons_self
    refine ⟨?_,ih z (fun x m => rest x (List.mem_cons_of_mem _ m)) h.2⟩
    have a := joinsS.2.1
    have c := z.2.1
    rw [eq s.1 joinsS.1.2,eq s.2 (by omega),eq _ (by split; exact z.1.2;omega)]
    exact h.1

theorem agrees.transport (eq : agrees g v u) (ok : clean g) (b : Belt g s l)
    (h : satisfies t g s l v) : satisfies t g s l u := by
  have inside (i) (hi : Internal g i) := eq i hi.2
  obtain ⟨m,star,nb,turn,low⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i j a c; rw [inside _ a,inside _ c]; exact m.inj _ _ a c
  · intro i j a c; rw [inside _ a,inside _ c]; exact m.edge _ _ a c
  · intro i j k hi ij ik
    rw [eq _ (ok _ hi _ ij),eq _ (ok _ hi _ ik)]
    exact star.localInj _ _ _ hi ij ik
  · intro i j hi hj e d
    rw [inside _ hi,inside _ hj]
    intro p q
    obtain ⟨k,hk,a,c,r⟩ := star.lift _ _ hi hj e d p q
    exact ⟨k,hk,a,c,(eq _ hk).trans r⟩
  · intro i hi y
    rw [inside _ hi,nb _ hi]
    constructor
    · rintro ⟨j,hj,p,q⟩
      exact ⟨j,hj,p,(eq _ hj).trans q⟩
    · rintro ⟨j,hj,p,q⟩
      exact ⟨j,hj,p,(eq _ hj).symm.trans q⟩
  · have j := b.linked s (by simp)
    exact turn.imp (eq.turns j b.linked) (eq.turns j b.linked)
  · rw [eq.support]
    exact low

def candidates (r : G.Rows) (g : Patch) (s : Spoke) (l : List Spoke) :=
  ((List.finRange (n+1)).flatMap fun x =>
    enumerate r [s.1] (fun _ => x) (routes g 5)).filter (check r g s l)

theorem complete (r : G.Rows) (ok : clean g) (b : Belt g s l) (d : BoundedDiameter g 4)
    (h : satisfies t g s l v) :
    ∃ u ∈ candidates r g s l, interior g u = interior g v ∧ agrees g v u := by
  have shape : ∀ p ∈ routes g 5, Internal g p.1 ∧ adjacent g p.1 p.2 :=
    fun p m => routes_mem m
  obtain ⟨u,p,q⟩ := recorded r h _ shape [s.1] (fun _ => v s.1)
    (by intro i m; rw [List.mem_singleton.mp m]) ok
  have a : agrees g v u := fun j hj => q j (covers b d hj)
  exact ⟨u,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,List.mem_finRange _,p⟩,
    (check_iff r t ok).mpr (a.transport ok b h)⟩,a.support,a⟩

theorem linear (r : G.Rows) (ok : clean g) (b : Belt g s l) (d : Size g) :
    (candidates r g s l).length ≤ 12^36 * (n+1) := by
  apply Nat.le_trans (List.length_filter_le _ _)
  have first := (b.linked s (by simp)).1.2
  have fits : ∀ p ∈ routes g 5, p.2 < g.ring+g.inner :=
    fun p m => ok _ (routes_mem m).1 _ (routes_mem m).2
  have row : ∀ x ∈ List.finRange (n+1), (enumerate r [s.1] (fun _ => x) (routes g 5)).length ≤
      12^36 := by
    intro x _
    apply Nat.le_trans (enum_bound r _ (by simp)
      (by intro i m; rw [List.mem_singleton.mp m];exact first) fits)
    unfold Size at d
    exact Nat.pow_le_pow_right (by decide) (by simp;omega)
  simpa using Charge.flatBound _ _ row

end DFlat.Find
