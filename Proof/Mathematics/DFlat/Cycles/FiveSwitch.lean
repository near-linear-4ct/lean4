import DFlat.Extension
import DFlat.Components

/-! Single-chain switches and planar separation for Lemma 13.2. -/
namespace DFlat.Cycles.Five
open Outside
variable {V : Type} {H : V → V → Prop} {c : V → Color}
    {x y u v : V} {A B : Color}

def pair (c : V → Color) (A B : Color) (v : V) := c v = A ∨ c v = B

abbrev Joined (H : V → V → Prop) (c : V → Color) (A B : Color) :=
  Inside H (pair c A B)

def exchange (A B t : Color) := if t = A then B else if t = B then A else t

noncomputable def flip (H : V → V → Prop) (c : V → Color) (A B : Color)
    (x v : V) := by
  classical
  exact if Joined H c A B x v then exchange A B (c v) else c v

/-- Exchange *one* bichromatic component, specified by a seed vertex. -/
def Single (H : V → V → Prop) (c d : V → Color) :=
  ∃ A B x, A ≠ B ∧ pair c A B x ∧ d = flip H c A B x

theorem ends {P : V → Prop} (p : Inside H P x y) : P x ∧ P y := by
  induction p with
  | stay h => exact ⟨h,h⟩
  | edge _ a b => exact ⟨a,b⟩
  | rev _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem flip_hit (h : Joined H c A B x y) :
    flip H c A B x y = exchange A B (c y) := by simp [flip,h]
theorem flip_miss (h : ¬ Joined H c A B x y) :
    flip H c A B x y = c y := by simp [flip,h]
theorem flip_out (h : c y ≠ A) (k : c y ≠ B) :
    flip H c A B x y = c y :=
  flip_miss fun e => (ends e).2.elim h k
theorem flip_seed (e : c x = A) : flip H c A B x x = B := by
  rw [flip_hit (.stay (Or.inl e))]
  simp [e,exchange]

theorem Single.proper {d : V → Color} (h : Single H c d) (hc : Coloring H c) :
    Coloring H d := by
  obtain ⟨a,b,z,_,_,rfl⟩ := h
  intro u v ed
  have ne := hc u v ed
  have inj : ∀ a b t s : Color, t ≠ s → exchange a b t ≠ exchange a b s := by decide
  have closure : ∀ a b t s : Color, (t=a ∨ t=b) → exchange a b t = s → s=a ∨ s=b := by decide
  by_cases p : Joined H c a b z u <;> by_cases q : Joined H c a b z v
  · rw [flip_hit p,flip_hit q]; exact inj _ _ _ _ ne
  · rw [flip_hit p,flip_miss q]
    intro eq
    exact q (p.trans (.edge ed (ends p).2 (closure _ _ _ _ (ends p).2 eq)))
  · rw [flip_miss p,flip_hit q]
    intro eq
    exact p (q.trans (Inside.edge ed (closure _ _ _ _ (ends q).2 eq.symm) (ends q).2).rev)
  · rw [flip_miss p,flip_miss q]; exact ne

/-- A newly saved coloring can branch from any previously saved coloring.
The list includes the input. Thus its length minus one counts single changes. -/
inductive Saved (H : V → V → Prop) (c : V → Color) : List (V → Color) → Prop
  | start (hc : Coloring H c) : Saved H c [c]
  | push {xs d z} (hist : Saved H c xs) (old : d ∈ xs) (mv : Single H d z) :
      Saved H c (z::xs)

theorem Saved.proper {xs : List (V → Color)} (hist : Saved H c xs) :
    ∀ d ∈ xs, Coloring H d := by
  induction hist with
  | start h => simpa
  | push _ old mv ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · exact mv.proper (ih _ old)
    · exact ih _ h

structure Ring (V : Type) where
  a : V
  b : V
  c : V
  d : V
  e : V

namespace Ring
def rot (r : Ring V) := Ring.mk r.b r.c r.d r.e r.a

def vertices (r : Ring V) := [r.a,r.b,r.c,r.d,r.e]
def arcs (r : Ring V) := chain r.a [r.b,r.c,r.d,r.e] r.a

def Disk (r : Ring V) (H : V → V → Prop) := Edges H r.arcs ∧ DiskOrder H r.arcs

variable {r : Ring V}

theorem Disk.rot (d : r.Disk H) : r.rot.Disk H := by
  let x := (r.a,r.b)
  let l := [(r.b,r.c),(r.c,r.d),(r.d,r.e),(r.e,r.a)]
  have h : DiskOrder H (x::l) := d.2
  change Edges H (l++[x]) ∧ DiskOrder H (l++[x])
  constructor
  · intro a ha
    apply d.1 a
    change a ∈ x::l
    simpa [or_comm] using ha
  · intro A B ha hb dis a b c d sub o p q r
    rcases List.sublist_append_iff.mp sub with ⟨ys,zs,eq,hy,hz⟩
    have cases : zs = [] ∨ zs = [x] := by
      rcases List.sublist_cons_iff.mp hz with old|⟨l,e,s⟩
      · exact Or.inl (List.sublist_nil.mp old)
      · exact Or.inr (by rw [e,List.sublist_nil.mp s])
    rcases cases with rfl|rfl
    · simp only [List.append_nil] at eq
      subst ys
      exact h A B ha hb dis a b c d (.cons _ hy) o p q r
    · have ee : ys = [a,b,c] ∧ x = d := by
        have hw : ys ++ [x] = [a,b,c] ++ [d] := eq.symm
        exact (List.append_inj hw (by have := congrArg List.length hw; simp at this; omega)).imp
          id (by simp)
      obtain ⟨rfl,rfl⟩ := ee
      exact h B A hb ha (fun u hv hu => dis u hu hv) x a b c (.cons_cons _ hy) r o p q

theorem disjoint_paths {u v w z : V} {P Q : V → Prop} {arcs : List (V × V)}
    (disk : DiskOrder H arcs) (dis : ∀ t, P t → Q t → False)
    {a b d e : V} (order : [(a,u),(b,v),(d,w),(e,z)].Sublist arcs)
    (p : Inside H P u w) (q : Inside H Q v z) : False := by
  have source (P : V → Prop) (u : V) : Connected H (Inside H P u) := by
    intro x y hx hy
    suffices ∀ {x y}, Inside H P x y → Inside H P u x →
        Inside H (Inside H P u) x y from this (hx.rev.trans hy) hx
    intro x y path
    induction path with
    | stay _ => exact fun h => .stay h
    | edge e hx hy => exact fun h => .edge e h (h.trans (.edge e hx hy))
    | rev p ih => exact fun h => (ih (h.trans p.rev)).rev
    | trans p _ ih jh => exact fun h => (ih h).trans (jh (h.trans p))
  exact disk _ _ (source P u) (source Q v) (fun t hp hq => dis t (ends hp).2 (ends hq).2)
    _ _ _ _ order (.stay (ends p).1) (.stay (ends q).1) p q

end Ring
end DFlat.Cycles.Five
