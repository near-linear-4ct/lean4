import DFlat.Plane.CutSideCone
import DFlat.Plane.EdgeBound

/-! A reusable conversion from explicitly labelled rotations to finite
index sets. Only the listed labels matter. -/
namespace DFlat.Plane
open Outside

theorem Orbit.follow {α : Type} {p : α → α} {a b c} (x : Orbit p a b) (y : Orbit p b c) :
    Orbit p a c := by
  induction y with
  | refl => exact x
  | next _ ih => exact .next ih

namespace Cut
variable {V E L : Type} {n m e f : Nat} {l : List V}

structure Index (l : List V) (n : Nat) where
  read : Fin n → V
  key : V → Fin n
  valid : ∀ x, read x ∈ l
  key_read : ∀ x, key (read x) = x
  read_key : ∀ x, x ∈ l → read (key x) = x

noncomputable def index (nd : l.Nodup) (len : l.length = n) (pos : 0 < n) : Index l n := by
  classical
  subst n
  have pick : ∀ a ∈ l, ∃ i : Fin l.length, l.get i = a := by
    intro a ha
    obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨i,h⟩,e⟩
  let atLabel (a : V) : Fin l.length := if m : a ∈ l then (pick a m).choose else ⟨0,pos⟩
  have inv (a) (h : a ∈ l) : l.get (atLabel a) = a := by
    rw [show atLabel a = _ from dite_eq_left h]
    exact (pick a h).choose_spec
  refine ⟨l.get,atLabel,fun i => List.getElem_mem i.isLt,?_,inv⟩
  intro i
  exact Fin.ext ((nd.getElem_inj).mp (inv _ (List.getElem_mem i.isLt)))

theorem Index.inj (l : List V) (v : Index l n) (i j) (h : v.read i = v.read j) : i = j := by
  simpa only [v.key_read] using congrArg v.key h

abbrev Arc (E : Type) := E × Bool
def flip (d : Arc E) : Arc E := (d.1,!d.2)
@[simp] theorem flip_flip (d : Arc E) : flip (flip d) = d := by simp [flip]

structure Chart (vs : List V) (es : List E) (fs : List L) (H : V → V → Prop) where
  tail : Arc E → V
  face : Arc E → L
  step : Arc E → Arc E
  node : ∀ d, d.1 ∈ es → tail d ∈ vs
  label : ∀ d, d.1 ∈ es → face d ∈ fs
  valid : ∀ d, d.1 ∈ es → (step d).1 ∈ es
  follows : ∀ d, d.1 ∈ es → tail (step d) = tail (flip d)
  stays : ∀ d, d.1 ∈ es → face (step d) = face d
  triangle : ∀ d, d.1 ∈ es → step (step (step d)) = d
  around : ∀ a b, a.1 ∈ es → b.1 ∈ es → tail a = tail b →
    Orbit (fun z => step (flip z)) a b
  along : ∀ a b, a.1 ∈ es → b.1 ∈ es → face a = face b → Orbit step a b
  covers : ∀ f ∈ fs, ∃ d, d.1 ∈ es ∧ face d = f
  adj : ∀ x y, H x y ↔ ∃ d, d.1 ∈ es ∧ tail d = x ∧ tail (flip d) = y
  conn : Connected H (· ∈ vs)
  loopless : ∀ a, a.1 ∈ es → tail a ≠ tail (flip a)
  unique : ∀ a b, a.1 ∈ es → b.1 ∈ es → tail a = tail b → tail (flip a) = tail (flip b) → a = b

variable {vs : List V} {es : List E} {fs : List L} {H : V → V → Prop}
    (c : Chart vs es fs H)
    (v : Index vs (n+1)) (w : Index es e) (r : Index fs (f+1))

def arc (w : Index es e) (d : Dart e) : Arc E := (w.read d.1,d.2)
def code (w : Index es e) (d : Arc E) : Dart e := (w.key d.1,d.2)

@[simp] theorem arc_valid (d : Dart e) : (arc w d).1 ∈ es := w.valid _
@[simp] theorem arc_rev (d : Dart e) : arc w (rev d) = flip (arc w d) := rfl
@[simp] theorem code_flip (d : Arc E) : code w (flip d) = rev (code w d) := rfl
@[simp] theorem code_arc (d : Dart e) : code w (arc w d) = d := by simp [code,arc,w.key_read]
theorem arc_code (d : Arc E) (p : d.1 ∈ es) : arc w (code w d) = d := by
  simp only [arc,code,w.read_key _ p]
theorem arc_inj {a b} (h : arc w a = arc w b) : a = b := by
  simpa only [code_arc] using congrArg (code w) h

def tail (d : Dart e) := v.key (c.tail (arc w d))
def face (d : Dart e) := r.key (c.face (arc w d))
def step (d : Dart e) := code w (c.step (arc w d))

@[simp] theorem read_tail (d : Dart e) : v.read (tail c v w d) = c.tail (arc w d) :=
  v.read_key _ (c.node _ (arc_valid _ _))
@[simp] theorem read_face (d : Dart e) : r.read (face c w r d) = c.face (arc w d) :=
  r.read_key _ (c.label _ (arc_valid _ _))
@[simp] theorem read_step (d : Dart e) : arc w (step c w d) = c.step (arc w d) :=
  arc_code _ _ (c.valid _ (arc_valid _ _))

theorem step3 (d : Dart e) : step c w (step c w (step c w d)) = d := by
  apply arc_inj w
  rw [read_step,read_step,read_step,c.triangle _ (arc_valid _ _)]

theorem adjacent (x y : Fin (n+1)) :
    adj (tail c v w) x y ↔ H (v.read x) (v.read y) := by
  rw [c.adj]
  constructor
  · rintro ⟨d,rfl,rfl⟩
    exact ⟨arc w d,arc_valid _ _,(read_tail _ _ _ _).symm,(read_tail c v w (rev d)).symm⟩
  · rintro ⟨d,h,ex,ey⟩
    refine ⟨code w d,?_,?_⟩ <;> apply v.inj <;>
      simp only [read_tail,arc_rev,arc_code w d h,ex,ey]

private theorem orbit {p : Arc E → Arc E} {g : Dart e → Dart e}
    (eq : ∀ a, arc w (g a) = p (arc w a)) {a b : Dart e}
    (h : Orbit p (arc w a) (arc w b)) : Orbit g a b := by
  suffices ∀ x, Orbit p (arc w a) x → ∃ y, Orbit g a y ∧ x = arc w y by
    obtain ⟨y,o,hy⟩ := this _ h
    exact arc_inj w hy ▸ o
  intro x z
  induction z with
  | refl => exact ⟨a,.refl,rfl⟩
  | next _ ih =>
    obtain ⟨y,o,rfl⟩ := ih
    exact ⟨_,.next o,(eq _).symm⟩

def number : Rotation n e f where
  tail := tail c v w
  face := face c w r
  step := step c w
  injective := by
    intro a b h
    simpa only [step3] using congrArg (fun z => step c w (step c w z)) h
  surjective := fun d => ⟨_,step3 c w d⟩
  follows := by
    intro d
    apply v.inj
    simp only [read_tail,read_step,c.follows _ (arc_valid _ _),arc_rev]
  stays := by
    intro d
    apply r.inj
    simp only [read_face,read_step,c.stays _ (arc_valid _ _)]
  rotation := by
    intro a b eq
    have h := congrArg v.read eq
    simp only [read_tail] at h
    exact orbit w (p:=fun d => c.step (flip d)) (g:=fun d => step c w (rev d))
      (fun d => read_step c w (rev d)) (c.around _ _ (arc_valid _ _) (arc_valid _ _) h)
  faceCycle := by
    intro a b eq
    have h := congrArg r.read eq
    simp only [read_face] at h
    exact orbit w (read_step c w) (c.along _ _ (arc_valid _ _) (arc_valid _ _) h)
  hasFace := by
    intro i
    obtain ⟨d,h,eq⟩ := c.covers _ (r.valid i)
    exact ⟨code w d,by apply r.inj; rw [read_face,arc_code w d h,eq]⟩
  connected := by
    have lift {x y} (p : Inside H (· ∈ vs) x y) :
        Inside (adj (tail c v w)) (fun _ => True) (v.key x) (v.key y) := by
      induction p with
      | stay => exact .stay trivial
      | edge h a b => exact .edge ((adjacent c v w _ _).mpr (by rwa [v.read_key _ a,v.read_key _ b])) trivial trivial
      | rev _ ih => exact ih.rev
      | trans _ _ a b => exact a.trans b
    intro x y _ _
    simpa only [v.key_read] using lift (c.conn _ _ (v.valid x) (v.valid y))

theorem number_tri (order : 4 ≤ n+1) (sphere : (number c v w r).Spherical) :
    (number c v w r).Triangulated := by
  refine ⟨sphere,order,?_,?_,step3 c w⟩
  · intro d eq
    have q := congrArg v.read eq
    change v.read (tail c v w d) = v.read (tail c v w (rev d)) at q
    rw [read_tail,read_tail,arc_rev] at q
    exact c.loopless _ (arc_valid _ _) q
  · intro a b eq h
    have q := congrArg v.read eq
    have p := congrArg v.read h
    change v.read (tail c v w a) = v.read (tail c v w b) at q
    change v.read (tail c v w (rev a)) = v.read (tail c v w (rev b)) at p
    simp only [read_tail,arc_rev] at q p
    exact arc_inj w (c.unique _ _ (arc_valid _ _) (arc_valid _ _) q p)

end Cut

/-- The same injection used for planar duality gives the Euler inequality
without assuming planarity. An unused bit would contradict surjectivity
in the source dimension. -/
theorem Rotation.euler_le {n e f} (G : Rotation n e f) : n + f ≤ e := by
  apply Classical.byContradiction
  intro no
  have lt : e < n+f := Nat.lt_of_not_ge no
  let path := fun x => Classical.choose (G.realize x)
  have hp (x) (i : Fin n) : G.boundary (path x) i.succ = x i :=
    Classical.choose_spec (G.realize x) i
  let pack := fun (x : Bits n) (y : Bits f) (j : Fin e) =>
    path x j ^^ G.cut (front false y) j
  have key (x : Bits n) (y : Bits f) (i : Fin n) :
      G.boundary (pack x y) i.succ = x i := by
    unfold pack
    rw [G.boundary_add,hp,G.cut_even,Bool.xor_false]
  let larger := fun (x : Bits n) (y : Bits f) (j : Fin (n+f)) =>
    if k : j.val < e then pack x y ⟨j.val,k⟩ else false
  have inj : ∀ x y x' y', larger x y = larger x' y' → x = x' ∧ y = y' := by
    intro x y x' y' p
    have eq : pack x y = pack x' y' := by
      funext j
      have h := congrFun p ⟨j.val,by omega⟩
      simpa [larger,j.isLt] using h
    have he : x = x' := by
      funext i
      rw [← key x y i,eq,key]
    subst x'
    exact ⟨rfl,G.cut_injective _ _ (funext fun i => Bool.xor_right_inj.mp (congrFun eq i))⟩
  obtain ⟨x,y,h⟩ := packed_onto rfl larger inj (fun _ => true)
  have := congrFun h ⟨e,lt⟩
  simp [larger] at this

end DFlat.Plane
