import PackedRows

namespace DFlat.Cartwheel.Cover.ReverseStar
open Rules Structure Trace Adj

def path {α : Type} : List α → List (α × α)
  | a::b::rest => (a,b)::path (b::rest)
  | _ => []

theorem path_append {α : Type} (xs : List α) (a : α) :
    path (xs++[a]) = path xs ++ xs.getLast?.toList.map (fun x => (x,a)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      change (b,c) :: path ((c::cs) ++ [a]) =
        (b,c) :: (path (c::cs) ++ (c::cs).getLast?.toList.map (fun x => (x,a)))
      exact congrArg (List.cons (b,c)) ih

theorem zip_path {α : Type} (xs : List α) (a : α) :
    xs.zip (xs.drop 1 ++ [a]) = path xs ++ xs.getLast?.toList.map (fun x => (x,a)) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => rfl
    | cons c cs =>
      change (b,c) :: (c::cs).zip (cs ++ [a]) =
        (b,c) :: (path (c::cs) ++ (c::cs).getLast?.toList.map (fun x => (x,a)))
      exact congrArg (List.cons (b,c)) ih

theorem reverse_path {α : Type} (xs : List α) :
    path xs.reverse = (path xs).reverse.map Prod.swap := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      rw [List.reverse_cons, path_append, ih, List.getLast?_reverse]
      simp only [List.head?_cons, Option.toList_some, path, List.map_cons, List.map_nil,
        List.reverse_cons, List.map_append, Prod.swap]

theorem cycle_path (xs : List Nat) :
    turns xs = path xs ++ (xs.getLast?.toList.flatMap fun a => xs.head?.toList.map (fun b => (a,b))) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h := zip_path (a::xs) a
    unfold turns
    cases e : (a::xs).getLast? <;> simpa [e] using h

theorem mem_reverse_turns (l : List Nat) (a b : Nat) :
    (a,b) ∈ turns l.reverse ↔ (b,a) ∈ turns l := by
  rw [cycle_path, cycle_path, reverse_path]
  simp only [List.getLast?_reverse, List.head?_reverse, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_flatMap, Option.mem_toList]
  constructor
  · rintro (⟨⟨x,y⟩,m,eq⟩|⟨x, hx, y, hy, e⟩)
    · cases eq; exact .inl m
    · cases e; exact .inr ⟨b,hy,a,hx,rfl⟩
  · rintro (m | ⟨x,hx,y,hy,e⟩)
    · exact .inl ⟨(b,a),m,rfl⟩
    · cases e; exact .inr ⟨a,hy,b,hx,rfl⟩

def reflected (rs : Star.Rows) := rs.map List.reverse

theorem row_reflected (g : Patch) (rs : Star.Rows) (i : Nat) :
    Star.row g (reflected rs) i = (Star.row g rs i).reverse := by
  simp only [Star.row, reflected, List.getElem?_map]
  cases rs[i-g.ring]? <;> rfl

theorem step_reflected (g : Patch) (rs : Star.Rows) (i j k : Nat) :
    Star.step g (reflected rs) i j k = Star.step g rs i k j := by
  apply Bool.eq_iff_iff.mpr
  simp only [Star.step, row_reflected, List.contains_iff_mem, mem_reverse_turns]

theorem link_reflected (g : Patch) (rs : Star.Rows) (k i j : Nat) :
    Star.link g (reflected rs) k i j = Star.link g rs k i j := by
  simp only [Star.link,step_reflected]
  ac_rfl

theorem reach_reflected (inside : Nat → List Nat) (g : Patch) (rs : Star.Rows) (k i j fuel : Nat) :
    reachWith inside g (reflected rs) k i j fuel = reachWith inside g rs k i j fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => simp only [reachWith,link_reflected,ih]

def ringCheck (r : Adj.Row) (rs : Star.Rows) :=
  (vertices r.patch).all fun i =>
    (Star.row r.patch rs i).all fun j =>
      r.patch.ring ≤ j || (nth r.adjacency.inside j).all
        (fun b => reachWith (nth r.adjacency.inside) r.patch rs j i b 3)

theorem ringCheck_reflected (r : Adj.Row) (rs : Star.Rows) :
    ringCheck r (reflected rs) = ringCheck r rs := by
  simp only [ringCheck,row_reflected,reach_reflected,List.all_reverse]

def interiorSlot (g : Patch) (rs : Star.Rows) (i j : Nat) :=
  (turns (Star.row g rs i)).any fun p => p.1 == j && (Star.row g rs j).contains p.2

theorem interiorSlot_eq (g : Patch) (rs : Star.Rows) (i j : Nat) :
    interiorSlot g rs i j =
      (Star.row g rs i).any (fun k => Star.step g rs i j k && (Star.row g rs j).contains k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [interiorSlot, Star.step, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a,b⟩,mem,e,inside⟩
    cases e
    have hm := (List.of_mem_zip mem).2
    have present := (List.mem_append.mp hm).elim List.mem_of_mem_drop List.mem_of_mem_take
    exact ⟨b,present,mem,inside⟩
  · rintro ⟨b,_,mem,inside⟩
    exact ⟨(j,b),mem,rfl,inside⟩

def restCheck (r : Adj.Row) (rs : Star.Rows) :=
  let g := r.patch
  ((vertices g).all fun i =>
    let row := Star.row g rs i
    (row.length == (nth r.adjacency.rows i).length) && (row.any fun j => g.ring ≤ j) &&
      row.all (fun j => j < g.ring+g.inner &&
        (j < g.ring || interiorSlot g rs i j))) &&
  (Star.orient g rs false r.spokes.1 (r.spokes.2++[r.spokes.1]) ||
   Star.orient g rs true r.spokes.1 (r.spokes.2++[r.spokes.1]))

theorem star_of_parts (r : Adj.Row) (rs : Star.Rows)
    (ring : ringCheck r rs = true) (rest : restCheck r rs = true) :
    starWith (nth r.adjacency.rows) (nth r.adjacency.inside) r.patch rs r.spokes.1 r.spokes.2 = true := by
  obtain ⟨rows,orient⟩ := Bool.and_eq_true_iff.mp rest
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,orient⟩
  intro i hi
  have row := List.all_eq_true.mp rows i hi
  obtain ⟨sz,more⟩ := Bool.and_eq_true_iff.mp row
  refine Bool.and_eq_true_iff.mpr ⟨sz,List.all_eq_true.mpr ?_⟩
  intro j hj
  have inner := List.all_eq_true.mp more j hj
  obtain ⟨bounded,smaller⟩ := Bool.and_eq_true_iff.mp inner
  refine Bool.and_eq_true_iff.mpr ⟨bounded,?_⟩
  have outer := List.all_eq_true.mp (List.all_eq_true.mp ring i hi) j hj
  unfold slotWith
  by_cases h : r.patch.ring ≤ j
  · have hn : ¬ j < r.patch.ring := by omega
    simpa [h,hn,interiorSlot_eq] using smaller
  · simpa [h] using outer

theorem reflected_ring (r : Adj.Row) (rs : Star.Rows) (ok : ringCheck r rs = true) :
    ringCheck r (reflected rs) = true := by rwa [ringCheck_reflected]

def checkBoth (r : Adj.Row) (rs : Star.Rows) :=
  ringCheck r rs && restCheck r rs

theorem checkBoth_sound (r : Adj.Row) (rs : Star.Rows) (ok : checkBoth r rs = true) :
    starWith (nth r.adjacency.rows) (nth r.adjacency.inside) r.patch rs r.spokes.1 r.spokes.2 = true := by
  obtain ⟨ring,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact star_of_parts r rs ring rest

end DFlat.Cartwheel.Cover.ReverseStar
