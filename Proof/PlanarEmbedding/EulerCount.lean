module

public import LiftFaces
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! An upper bound dual to PortEuler.lower. Face labels which agree
across every back edge must agree across tree edges as well: at the
deepest change, a rotation would have exactly one jump. -/

@[expose] public section
namespace DFlat.Ram.PortEuler
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.ContourWord

variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {order : ContourOrder n}
  {r v u : Fin n} {dfs : T.IsDFS G} {ok : ValidContourOrder T G order}

private theorem reach (a b : Dart G) (h : a.val.1 = b.val.1)
    (P : Dart G → Prop) (base : P a)
    (step : ∀ d, d.val.1 = a.val.1 → P d → P (spin dfs ok d)) : P b := by
  obtain ⟨k,_,eq⟩ := spin_orbit dfs ok a b h
  suffices ∀ j : ℕ, ((spin dfs ok ^ j) a).val.1 = a.val.1 ∧ P ((spin dfs ok ^ j) a) from
    eq ▸ (this k).2
  intro j
  induction j with
  | zero => exact ⟨rfl,base⟩
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ⟨ih.1,step _ ih.1 ih.2⟩

private theorem along (L : FaceLabel dfs ok) (a : Dart G) :
    L.val (spin dfs ok a) = L.val (reverse a) := L.property (reverse a)

private theorem lone (L : FaceLabel dfs ok) (a : Dart G)
    (all : ∀ d : Dart G, d.val.1 = a.val.1 → d ≠ a → L.val d = L.val (reverse d)) :
    L.val a = L.val (reverse a) := by
  apply reach (dfs := dfs) (ok := ok) (spin dfs ok a) a rfl
    (fun d => L.val d = L.val (reverse a)) (along L a)
  intro d e h
  by_cases eq : d = a
  · rw [eq,along]
  · exact (along L d).trans ((all d e eq).symm.trans h)

def backDart (b : Back T G) : Dart G := ⟨b.val,b.property.1⟩

private theorem onTree (L : FaceLabel dfs ok)
    (back : ∀ b : Back T G, L.val (backDart b) = L.val (reverse (backDart b))) :
    ∀ a : Dart G, T.parent a.val.1 = some a.val.2 → L.val a = L.val (reverse a) := by
  suffices ∀ k, ∀ a : Dart G, n-T.depth a.val.1 = k → T.parent a.val.1 = some a.val.2 →
      L.val a = L.val (reverse a) from fun a => this _ a rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨⟨u,v⟩,p⟩ eq parent
    change T.parent u = some v at parent
    change n - T.depth u = k at eq
    apply lone
    rintro ⟨⟨x,y⟩,e⟩ root ne
    change x = u at root
    subst x
    change G.Adj u y at e
    have distinct : T.parent u ≠ some y := by
      intro h
      have := Option.some.inj (h.symm.trans parent)
      subst y
      exact ne rfl
    by_cases child : T.parent y = some u
    · have d := (dfs.2.1 _ _ child).2
      have := SearchTree.depth_lt dfs y
      exact (ih (n - T.depth y) (by omega) ⟨(y,u),e.symm⟩ rfl child).symm
    rcases dfs.2.2 u y e with h|h
    · exact (back ⟨(y,u),e.symm,h,SearchTree.depth_lt_of_ancestor dfs h e.ne,child⟩).symm
    · exact back ⟨(u,y),e,h,SearchTree.depth_lt_of_ancestor dfs h e.ne.symm,distinct⟩

theorem constant (L : FaceLabel dfs ok) (one : roots T = [r])
    (back : ∀ b : Back T G, L.val (backDart b) = L.val (reverse (backDart b)))
    (a b : Dart G) : L.val a = L.val b := by
  have tree := onTree L back
  have same (d : Dart G) : L.val d = L.val (reverse d) := by
    obtain ⟨⟨u,v⟩,h⟩ := d
    change G.Adj u v at h
    by_cases p : T.parent u = some v
    · exact tree _ p
    by_cases q : T.parent v = some u
    · exact (tree ⟨(v,u),h.symm⟩ q).symm
    rcases dfs.2.2 u v h with e|e
    · exact (back ⟨(v,u),h.symm,e,SearchTree.depth_lt_of_ancestor dfs e h.ne,q⟩).symm
    · exact back ⟨(u,v),h,e,SearchTree.depth_lt_of_ancestor dfs e h.ne.symm,p⟩
  have atTail (d e : Dart G) (m : d.val.1 = e.val.1) : L.val d = L.val e := by
    exact reach (dfs := dfs) (ok := ok) d e m (fun x => L.val d = L.val x) rfl
      (fun x _ h => h.trans ((same x).trans (along L x).symm))
  have toRoot (d : Dart G) : ∃ u : Dart G, u.val.1 = r ∧ L.val u = L.val d := by
    obtain ⟨t,root,path⟩ := SearchTree.exists_root_ancestor dfs d.val.1
    have m := mem_roots.mpr root
    rw [one,List.mem_singleton] at m
    subst t
    suffices ∀ v : Fin n, T.Ancestor r v →
        ∀ z : Dart G, z.val.1 = v → ∃ u : Dart G, u.val.1 = r ∧ L.val u = L.val z from
      this _ path d rfl
    intro v h
    induction h with
    | refl => exact fun z e => ⟨z,e,rfl⟩
    | @tail v w h p ih =>
      intro z e
      let d' : Dart G := ⟨(v,w),(dfs.2.1 v w p).1⟩
      obtain ⟨u,x,y⟩ := ih d' rfl
      exact ⟨u,x,y.trans ((same d').trans (atTail _ z e.symm))⟩
  obtain ⟨x,hx,ex⟩ := toRoot a
  obtain ⟨y,hy,ey⟩ := toRoot b
  exact ex.symm.trans ((atTail x y (hx.trans hy.symm)).trans ey)

def pack (d : Dart G) (L : FaceLabel dfs ok) : Bool × (Back T G → Bool) :=
  (L.val d,fun b => L.val (backDart b) ^^ L.val (reverse (backDart b)))

theorem upper (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (one : roots T = [r]) (nontrivial : Nonempty (Dart G)) :
    Nat.card (FaceLabel dfs ok) ≤ 2^(Nat.card (Back T G)+1) := by
  classical
  obtain ⟨d⟩ := nontrivial
  have inj : Function.Injective (pack (dfs := dfs) (ok := ok) d) := by
    intro A B eq
    let L : FaceLabel dfs ok := ⟨fun u => A.val u ^^ B.val u,
      fun u => by simp only [A.property,B.property]⟩
    have back (b : Back T G) : L.val (backDart b) = L.val (reverse (backDart b)) := by
      have lemma1 : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide
      exact lemma1 _ _ _ _ (congrArg (fun x => x.2 b) eq)
    have h : A.val d = B.val d := congrArg Prod.fst eq
    apply Subtype.ext
    funext u
    have x := constant L one back u d
    simp only [L,h,Bool.xor_self] at x
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ x
  have card := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,Nat.card_fun,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card],
    Nat.mul_comm] at card
  rwa [Nat.pow_succ]

theorem face_label_count (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (one : roots T = [r]) (nontrivial : Nonempty (Dart G))
    (na : Nonalternating (contourWord T order)) :
    Nat.card (FaceLabel dfs ok) = 2^(Nat.card (Back T G)+1) :=
  Nat.le_antisymm (upper dfs ok one nontrivial) (lower dfs ok one nontrivial na)

abbrev Faces (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) :=
  Quotient (Equiv.Perm.SameCycle.setoid (faceStep dfs ok))

theorem label_orbit (L : FaceLabel dfs ok) (a b : Dart G)
    (m : (faceStep dfs ok).SameCycle a b) : L.val a = L.val b := by
  classical
  let : Fintype (Dart G) := Fintype.ofFinite _
  obtain ⟨k,_,_,rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq _ m
  suffices ∀ j : ℕ, L.val a = L.val ((faceStep dfs ok ^ j) a) from this k
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,L.property,← ih]

def labelEquiv (dfs : T.IsDFS G) (ok : ValidContourOrder T G order) :
    FaceLabel dfs ok ≃ (Faces dfs ok → Bool) where
  toFun L := Quotient.lift L.val (label_orbit L)
  invFun f := ⟨fun d => f (Quotient.mk _ d),fun _ =>
    congrArg f (Quotient.sound
      (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)))⟩
  left_inv _ := rfl
  right_inv _ := funext fun q => Quotient.inductionOn q (fun _ => rfl)

theorem face_count (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (one : roots T = [r]) (nontrivial : Nonempty (Dart G))
    (na : Nonalternating (contourWord T order)) :
    Nat.card (Faces dfs ok) = Nat.card (Back T G)+1 := by
  have h := face_label_count dfs ok one nontrivial na
  rw [Nat.card_congr (labelEquiv dfs ok), Nat.card_fun,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

end DFlat.Ram.PortEuler
