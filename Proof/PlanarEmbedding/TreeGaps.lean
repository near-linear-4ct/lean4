module

public import PortEuler
public import RamEmbedding
public import GraphMinor.LRPlanarity.ContourWord
public import GraphMinor.LRPlanarity.ContourTree

/-! Cut open the DFS tree at the parent edge of each vertex. The gap
before a child consists of the same point as its first contour gap,
including for subtrees with no ports. -/

@[expose] public section
namespace DFlat.Ram.PortEuler
open GraphMinor.LRPlanarity GraphMinor.LRPlanarity.ContourWord

variable {n : ℕ} {T : Forest n} {G : SimpleGraph (Fin n)} {order : ContourOrder n}
  {r v u : Fin n}

def width (T : Forest n) (order : ContourOrder n) (l : List (ContourEvent n)) :=
  (l.flatMap (expand (subtreeWord T order))).length

def before (T : Forest n) (order : ContourOrder n) (v : Fin n) (a : ContourEvent n) :=
  width T order ((order v).take ((order v).idxOf a))

def offsetAt (T : Forest n) (order : ContourOrder n) : ℕ → Fin n → ℕ
  | 0,_ => 0
  | k+1,w =>
    match T.parent w with
    | none => 0
    | some v => offsetAt T order k v + before T order v (.child w)

def start (T : Forest n) (order : ContourOrder n) (v : Fin n) :=
  offsetAt T order (T.depth v) v

def finish (T : Forest n) (order : ContourOrder n) (v : Fin n) :=
  start T order v + (subtreeWord T order v).length

theorem start_child (dfs : T.IsDFS G) (par : T.parent u = some v) :
    start T order u = start T order v + before T order v (.child u) := by
  rw [start,start,(dfs.2.1 _ _ par).2,offsetAt,par]

private theorem indexAt {α : Type} [DecidableEq α] {l r : List α} {a : α}
    (nd : (l ++ a::r).Nodup) : (l ++ a::r).idxOf a = l.length := by
  have miss : a ∉ l := fun h => (List.nodup_append.mp nd).2.2 a h a (.head _) rfl
  rw [List.idxOf_append_of_notMem miss,List.idxOf_cons_self,Nat.add_zero]

theorem before_eq (ok : ValidContourOrder T G order) {a : ContourEvent n} {l rs : List (ContourEvent n)}
    (eq : order v = l ++ a::rs) : before T order v a = width T order l := by
  have nd := (ok v).1
  rw [eq] at nd
  rw [before,eq,indexAt nd,List.take_left]

theorem root_open (dfs : T.IsDFS G) (roots : ContourWord.roots T = [r]) :
    start T order r = 0 ∧ finish T order r = (contourWord T order).length := by
  have rp : T.parent r = none := mem_roots.mp (by simp [roots])
  have z : start T order r = 0 := by rw [start,dfs.1 r rp,offsetAt]
  exact ⟨z,by simp [finish,z,contourWord_eq dfs,roots]⟩

theorem occurrence (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (one : roots T = [r]) (v : Fin n) :
    ∃ l rs, contourWord T order = l ++ subtreeWord T order v ++ rs ∧ l.length = start T order v := by
  suffices ∀ k, ∀ u : Fin n, T.depth u = k →
      ∃ l rs, contourWord T order = l ++ subtreeWord T order u ++ rs ∧ l.length = start T order u from
    this (T.depth v) v rfl
  intro k
  induction k with
  | zero =>
    intro u eq
    have par : T.parent u = none := by
      cases e : T.parent u with
      | none => rfl
      | some t => have := (dfs.2.1 _ _ e).2;omega
    have root := mem_roots.mpr par
    rw [one,List.mem_singleton] at root
    subst u
    exact ⟨[],[],by simp [contourWord_eq dfs,one],(root_open (order := order) dfs one).1.symm⟩
  | succ k ih =>
    intro u eq
    cases par : T.parent u with
    | none => have := dfs.1 u par;omega
    | some p =>
      have pd := (dfs.2.1 _ _ par).2
      obtain ⟨l,rs,rel,sz⟩ := ih p (by omega)
      obtain ⟨a,b,split⟩ := List.append_of_mem ((mem_order_child ok).mpr par)
      let E := expand (subtreeWord T order)
      refine ⟨l ++ a.flatMap E,b.flatMap E ++ rs,?_,?_⟩
      · rw [subtreeWord_eq dfs ok p,split,List.flatMap_append,List.flatMap_cons] at rel
        simpa only [E,expand,List.append_assoc] using rel
      · rw [List.length_append,sz,start_child dfs par,before_eq ok split]
        rfl

theorem port_at (dfs : T.IsDFS G) (ok : ValidContourOrder T G order)
    (one : roots T = [r]) {p : Port n} (m : .port p ∈ order v) :
    (contourWord T order).idxOf p = start T order v + before T order v (.port p) := by
  obtain ⟨l,rs,rel,sz⟩ := occurrence dfs ok one v
  obtain ⟨a,b,split⟩ := List.append_of_mem m
  let E := expand (subtreeWord T order)
  have eq : contourWord T order = (l ++ a.flatMap E) ++ p :: (b.flatMap E ++ rs) := by
    rw [subtreeWord_eq dfs ok v,split,List.flatMap_append,List.flatMap_cons] at rel
    simpa [E,expand] using rel
  have nd := nodup_contourWord dfs ok
  rw [eq] at nd
  rw [eq,indexAt nd,List.length_append,sz,before_eq ok split]
  rfl

end DFlat.Ram.PortEuler
