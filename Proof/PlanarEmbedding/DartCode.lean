module

public import WireAll
import GraphMinor.LRPlanarity.Search

/-! Relate physical ids to mathematical directed edges. Each edge
has a single record; the two directions correspond to its two parity
bits. No rotation or dart numbering is supplied as input. -/

@[expose] public section
namespace DFlat.Ram.Flex
open GraphMinor.Compute GraphMinor.LRPlanarity

variable {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {s : Search} {x : List ℕ}

def represents (s : Search) (d : Dart G) (a : Token) :=
  a.1 < s.edges.size ∧ Token.arc n s a = d.val

theorem represents.reverse' {d : Dart G} {a : Token} (h : represents s d a) :
    represents s (reverse d) (Token.rev a) := by
  refine ⟨h.1,?_⟩
  change _ = d.val.swap
  rw [← h.2]
  obtain ⟨i,_|_⟩ := a <;> simp [Token.arc,Token.rev]

private theorem record_exists (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) (d : Dart G) :
    ∃ a, represents s d a := by
  obtain ⟨i,ends,_⟩ := (searchRecordsStatement n G _ s h.rows eq).2 _ _ d.property
  obtain ⟨a,b,_⟩ := (facts h eq).record i.isLt
  rcases ends with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨(i,false),i.isLt,Prod.ext (Fin.ext (a.symm.trans u)) (Fin.ext (b.symm.trans v))⟩
  · exact ⟨(i,true),i.isLt,Prod.ext (Fin.ext (b.symm.trans v)) (Fin.ext (a.symm.trans u))⟩

theorem code_unique (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s)
    {d : Dart G} {a b : Token} (ma : represents s d a) (mb : represents s d b) : a = b := by
  let ends := fun i : Fin s.edges.size =>
    ((s.edges[i.val]!).source = d.val.1.val ∧ (s.edges[i.val]!).target = d.val.2.val) ∨
    ((s.edges[i.val]!).source = d.val.2.val ∧ (s.edges[i.val]!).target = d.val.1.val)
  have matchId (t : Token) (m : represents s d t) : ends ⟨t.1,m.1⟩ := by
    obtain ⟨i,_|_⟩ := t
    · obtain ⟨l,r,_⟩ := (facts h eq).record m.1
      have p : arcOfIdx n s i = d.val := m.2
      exact .inl ⟨l.trans (congrArg (fun z : Arc n => z.1.val) p),
        r.trans (congrArg (fun z : Arc n => z.2.val) p)⟩
    · obtain ⟨l,r,_⟩ := (facts h eq).record m.1
      have p : (arcOfIdx n s i).swap = d.val := m.2
      exact .inr ⟨l.trans (congrArg (fun z : Arc n => z.2.val) p),
        r.trans (congrArg (fun z : Arc n => z.1.val) p)⟩
  have e : a.1 = b.1 := congrArg Fin.val
    (((searchRecordsStatement n G _ s h.rows eq).2 _ _ d.property).unique (matchId a ma) (matchId b mb))
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  change i = j at e
  subst j
  by_cases same : p = q
  · rw [same]
  have diff : q = !p := by cases p <;> cases q <;> simp_all
  subst q
  have problem : d.val.swap = d.val :=
    (show represents s (reverse d) (i,!p) from ma.reverse').2.symm.trans mb.2
  exact False.elim (d.property.ne (congrArg Prod.snd problem))

structure Numbering (G : SimpleGraph (Fin n)) (s : Search) where
  name : Dart G → Token
  spec : ∀ d, represents s d (name d)
  complete : ∀ d a, represents s d a → name d = a
  all : ∀ a : Token, a.1 < s.edges.size → ∃ d, name d = a

theorem numbering (h : CSR G x)
    (eq : depthFirstSearch (List.ofFn (rowView n x)).toArray = some s) :
    Nonempty (Numbering G s) := by
  choose name proof using record_exists h eq
  refine ⟨⟨name,proof,fun d _ => code_unique h eq (proof d),?_⟩⟩
  intro a bound
  have f := facts h eq
  have adj : G.Adj (arcOfIdx n s a.1).1 (arcOfIdx n s a.1).2 := by
    rcases (f.record bound).2.2 with ⟨_,p,_⟩|⟨_,b⟩
    · exact (f.dfs.2.1 _ _ p).1
    · exact b.1
  have edge : G.Adj (Token.arc n s a).1 (Token.arc n s a).2 := by
    rw [Token.arc]
    split
    · exact adj.symm
    · exact adj
  exact ⟨⟨_,edge⟩,code_unique h eq (proof _) ⟨bound,rfl⟩⟩

theorem Numbering.rev (E : Numbering G s) (d : Dart G) :
    E.name (reverse d) = Token.rev (E.name d) :=
  E.complete _ _ (E.spec d).reverse'

theorem Numbering.inj (E : Numbering G s) : Function.Injective E.name := by
  intro a b eq
  apply Subtype.ext
  rw [← (E.spec a).2,← (E.spec b).2,eq]

noncomputable def Numbering.asEquiv (E : Numbering G s) : Dart G ≃ Fin s.edges.size × Bool :=
  Equiv.ofBijective (fun d => (⟨(E.name d).1,(E.spec d).1⟩,(E.name d).2)) (by
    constructor
    · intro a b e
      exact E.inj (Prod.ext (congrArg (fun x : Fin s.edges.size × Bool => x.1.val) e)
        (Prod.mk.inj e).2)
    · rintro ⟨i,b⟩
      obtain ⟨d,e⟩ := E.all (i.val,b) i.isLt
      exact ⟨d,Prod.ext (Fin.ext (congrArg Prod.fst e)) (show (E.name d).2 = b from (Prod.mk.inj e).2)⟩)

end DFlat.Ram.Flex
