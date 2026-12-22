import DFlat.Rules.Glued
import DFlat.Rules.Force

namespace DFlat.Rules.Propagation
open Plane Rotation
variable {n e f : Nat} {M : Plane.Rotation n e f} {h : M.Triangulated}
    {p : PC} {u v x y z : Fin (n+1)} {F : Nat → Fin (n+1)}

def Live (h : M.Triangulated) (u v : Fin (n+1)) (p : PC) :=
  ∀ i ∈ p.members, Active rules (Applies (frame h) u v) i

theorem rule {i : Nat} (r : Rule) (a : Active rules (Applies (frame h) u v) i)
    (eq : rules[i]? = some r) : Applies (frame h) u v r := by
  obtain ⟨b,e,hb⟩ := a
  rw [e] at eq
  exact Option.some.inj eq ▸ hb

theorem side {r : Rule} {f : Nat → Fin (n+1)} (m : Match (frame h) u v r f)
    (b : Bool) (i j k : Nat) (eq : r.spin b i j = k) (nj : j ≠ 0) (nk : k ≠ 0)
    (a : f i = x) (c : f j = y) : (frame h).step b x y (f k) := by
  subst x y k
  exact m.face _ _ _ nj nk

theorem transport {r : Rule} {f : Nat → Fin (n+1)} (m : Match (frame h) u v r f)
    (i j k : Nat) (eq : r.spin false i j = k) (nj : j ≠ 0) (nk : k ≠ 0)
    (a : f i = x) (c : f j = y) (d : f k = z) : Turn M x y z := by
  subst x y z
  exact m.forward _ _ _ nj nk eq

theorem align {r s : Rule} {f g : Nat → Fin (n+1)} (a : Match (frame h) u v r f)
    (b : Match (frame h) u v s g) (l k i j : Nat)
    (lpos : i ≠ 0) (kpos : j ≠ 0)
    (lo : follow r true 1 l 2 = i) (hi : follow s false 1 k 2 = j)
    (sum : l+k = 7) (degree : h.graph.degree u = 7) : f i = g j := by
  have e := (follow_sound a true 1 l 2 (lo ▸ lpos)).2
  have d := (follow_sound b false 1 k 2 (hi ▸ kpos)).2
  simp only [lo,hi,a.source,b.source,a.target,b.target,Bool.false_eq_true,↓reduceIte] at e d
  have c := e.chain d
  rw [sum] at c
  exact periodic h _ _ _ degree c

theorem interval {r s : Rule} {f g : Nat → Fin (n+1)} (a : Match (frame h) u v r f)
    (b : Match (frame h) u v s g) (i j : Nat) (ea : f i = x) (eb : g j = x)
    (l k : Nat) (el : (r.row i).lo = l) (ek : (s.row j).hi = k) :
    l ≤ h.graph.degree x ∧ (k = 0 ∨ h.graph.degree x ≤ k) := by
  have la := (a.degree i).1
  have kb := (b.degree j).2
  rw [ea,el] at la
  rw [eb,ek] at kb
  exact ⟨la,kb⟩

theorem close5 {a b c d e : Fin (n+1)} (h : M.Triangulated)
    (deg : h.graph.degree u = 5) (p : Turn M u a b) (q : Turn M u b c)
    (r : Turn M u c d) (s : Turn M u d e) : Turn M u e a := by
  obtain ⟨i,j,k,l,_,t1,t2,t3,t4,t5⟩ := cycle5 h deg p.edge
  have := t1.next h p
  subst i
  have := t2.next h q
  subst j
  have := t3.next h r
  subst k
  have := t4.next h s
  subst l
  exact t5

theorem close7 {a b c d e f g : Fin (n+1)} (h : M.Triangulated)
    (deg : h.graph.degree u = 7) (p : Turn M u a b) (q : Turn M u b c)
    (r : Turn M u c d) (s : Turn M u d e) (t : Turn M u e f) (i : Turn M u f g) :
    Turn M u g a := by
  obtain ⟨w,j⟩ := i.again
  have eq := periodic h u a w deg (.first p (.first q (.first r (.first s
    (.first t (.first i (.first j .stop)))))))
  exact eq.symm ▸ j

def All {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ All P xs

theorem All.mem {α : Type} {P : α → Prop} {xs : List α}
    (p : All P xs) (x : α) (m : x ∈ xs) : P x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact p.1
    · exact ih p.2 m

def Labels (M : Plane.Rotation n e f) (F : Nat → Fin (n+1)) (i : Nat) (r : Row) :=
  All (fun j => M.H (F i) (F j) ∧
    (let k := after j (r.ns ++ r.ns.take 1)
     if k = 0 then True else Turn M (F i) (F j) (F k))) (r.ns.filter fun j => j != 0)

def Verified (h : M.Triangulated) (p : PC) (v : Fin (n+1)) (F : Nat → Fin (n+1)) :=
  All (fun i => (p.rule.row i).allows (h.graph.degree (F i)) ∧ h.graph.Ext v 2 (F i) ∧
    Labels M F i (p.rule.row i)) (List.range' 1 p.rule.rows.length)

private theorem activeRow {r : Rule} {i : Nat} (h : r.row i ≠ ⟨0,0,[]⟩) :
    i ∈ List.range' 1 r.rows.length := by
  by_cases z : i = 0
  · simp [Rule.row,z] at h
  by_cases e : i-1 < r.rows.length
  · apply List.mem_range'.mpr
    exact ⟨i-1,e,by omega⟩
  · simp [Rule.row,z,List.getElem?_eq_none (Nat.le_of_not_lt e)] at h

private theorem after_mem {i : Nat} {ns : List Nat} (h : after i ns ≠ 0) : i ∈ ns := by
  induction ns with
  | nil => simp [after] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [after] at h
    | cons y ys =>
      rw [after] at h
      split at h
      · simp_all
      · exact .tail _ (ih h)

theorem certified (s : F p.source = u) (t : F p.target = v) (q : Verified h p v F) :
    Glued h p u v F := by
  have useRow (i j) (pos : j ≠ 0) (m : j ∈ (p.rule.row i).ns) :=
    All.mem (All.mem q i (activeRow (by intro e; rw [e] at m; contradiction))).2.2 j
      (List.mem_filter.mpr ⟨m,bne_iff_ne.mpr pos⟩)
  refine ⟨s,t,?_,fun i j pos m => (useRow i j pos m).1,?_,?_⟩
  · intro i
    by_cases e : p.rule.row i = ⟨0,0,[]⟩
    · simp [e,Row.allows]
    exact (All.mem q i (activeRow e)).1
  · intro i j k jpos kpos e
    have m : j ∈ (p.rule.row i).ns := by
      change after j ((p.rule.row i).ns ++ (p.rule.row i).ns.take 1) = k at e
      rcases List.mem_append.mp (after_mem (i:=j) (ns := (p.rule.row i).ns ++ (p.rule.row i).ns.take 1)
        (by rw [e]; exact kpos)) with p|p
      · exact p
      · exact List.mem_of_mem_take p
    have a := (useRow i j jpos m).2
    change (if p.rule.spin false i j = 0 then True else
      Turn M (F i) (F j) (F (p.rule.spin false i j))) at a
    rwa [e,ite_eq_right kpos] at a
  · intro i hi
    unfold PC.Label at hi
    exact (All.mem q i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)).2.1

theorem one (h : M.Triangulated) (e : M.H u v) : h.graph.Ext u 2 v :=
  .step (.self 1) (.inl rfl) ((h.adjacency _ _).mpr e)

theorem two (h : M.Triangulated) (a : M.H u x) (b : M.H x v)
    {l k : Nat} (d : l ≤ h.graph.degree x ∧ (k = 0 ∨ h.graph.degree x ≤ k))
    (ok : 0 < k ∧ k ≤ 8) : h.graph.Ext u 2 v :=
  .step (.step (.self 0) (.inl rfl) ((h.adjacency _ _).mpr a))
    (.inr (by omega)) ((h.adjacency _ _).mpr b)

end DFlat.Rules.Propagation
