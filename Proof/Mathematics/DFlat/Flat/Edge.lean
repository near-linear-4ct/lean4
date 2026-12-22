import DFlat.Flat.Single

/-! Local coordinates at a directed edge in two overlapping wheels.
Look at the two endpoints and the two vertices of the incident faces.
For each of the four, walk exactly eight steps starting at a specified
neighbor. If a vertex has smaller degree the walk may wrap around. -/
namespace DFlat.Flat
open Plane Cartwheel Rules Rules.Wheel Rules.Rotation
namespace Edge

def spin (d : Nat) (w : List Nat) (i : Nat) : List Nat :=
  (0 :: Fan.front ((w[i-1]?).getD 9) ++ [7]).map (Fan.slot d i)

def pad (xs : List Nat) := (xs ++ xs).take 8

def first (w : List Nat) (i : Nat) :=
  let d := w.length
  pad ((rim d).drop (i-1) ++ (rim d).take (i-1))

def second (w : List Nat) (i : Nat) := pad (spin w.length w i)

def left (w : List Nat) (i : Nat) := second w (Fan.succ w.length i)

def right (w : List Nat) (i : Nat) :=
  let r := spin w.length w (Fan.prev w.length i)
  pad ([i] ++ r.dropLast)

def labels (w : List Nat) (i : Nat) (back : Bool) : List Nat :=
  if back then second w i ++ first w i ++ right w i ++ left w i
  else first w i ++ second w i ++ left w i ++ right w i

def path (w : List Nat) (v : Nat) (xs : List Nat) :=
  xs.length == 8 && (xs.zip xs.tail).all (fun p => (Fan.triangles w).contains (v,p.1,p.2))

def valid (w : List Nat) (i : Nat) :=
  (((first w i).take 2 == [i,Fan.succ w.length i]) &&
   ((second w i).take 2 == [0,Fan.prev w.length i]) &&
   ((left w i).take 1 == [0]) && ((right w i).take 1 == [i])) &&
  (path w 0 (first w i) && path w i (second w i) &&
   path w (Fan.succ w.length i) (left w i) && path w (Fan.prev w.length i) (right w i))

def soundWord (w : List Nat) :=
  let ns := rim w.length
  !ns.isEmpty && ns.all (fun i =>
    (ns.any fun j => (Fan.triangles w).contains (0,i,j)) &&
    (((w[i-1]?).getD 0 < 7) || valid w i))

variable {n e f : Nat} {G : Plane.Rotation n e f} {t : G.Triangulated}
  {x y : Fin (n+1)} {s r : State} {F H : Nat → Fin (n+1)} {i j : Nat}

private theorem turn_of_path (h : s.Realizes t x F) {a} {l : List Nat}
    (p : path s.word a l = true) :
    ∀ b ∈ l.zip l.tail, Turn G (F a) (F b.1) (F b.2) :=
  fun b m => h.spin _ (List.contains_iff_mem.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp p).2 b m))

private theorem same (h : s.Realizes t x F) (k : r.Realizes t y H)
    {a b} {l u : List Nat} (p : path s.word a l = true) (q : path r.word b u = true)
    (eq : F a = H b) (st : (l.take 1).map F = (u.take 1).map H) :
    l.map F = u.map H := by
  have size := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp p).1).trans
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1).symm
  have one := turn_of_path h p
  have two := turn_of_path k q
  clear p q
  induction l generalizing u with
  | nil => simpa using size.symm
  | cons m l ih =>
    cases u with
    | nil => simp at size
    | cons z u =>
      have e : F m = H z := by simpa using st
      rw [List.map_cons,List.map_cons,e]
      apply congrArg
      apply ih _ (by simpa using size)
      · intro d hd
        cases l with
        | nil => simp at hd
        | cons => exact one d (List.mem_cons_of_mem _ hd)
      · intro d hd
        cases u with
        | nil => simp at hd
        | cons => exact two d (List.mem_cons_of_mem _ hd)
      · cases l <;> cases u <;> try simp at size
        · rfl
        · rename_i c l d u
          have t1 : Turn G (F a) (F m) (F c) := one _ List.mem_cons_self
          have t2 : Turn G (H b) (H z) (H d) := two _ List.mem_cons_self
          rw [eq,e] at t1
          simp [Turn.next t t1 t2]


theorem ready (h : s.Realizes t x F) (q : soundWord s.word = true)
    (m : i ∈ rim s.word.length) (hi : 7 ≤ t.graph.degree (F i)) : valid s.word i = true := by
  have b := (Bool.or_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp q).2 _ m)).2)
  obtain ⟨u,hp,rfl⟩ := List.mem_range'.mp m
  have a := (h.bounds (1+1*u) (by omega)).2
  simp only [State.hi,Function.comp_apply,ite_eq_right (by omega : ¬1+1*u=0),
    ite_eq_left (by omega : 1+1*u ≤ s.word.length)] at a
  exact b.resolve_left fun p => Nat.not_lt_of_ge (Nat.le_trans hi a) (of_decide_eq_true p)

private theorem pair (h : s.Realizes t x F) {a b z : Nat} {l}
    (p : path s.word a l = true) (eq : l.take 2 = [b,z]) :
    Turn G (F a) (F b) (F z) ∧ (l.take 1).map F = [F b] := by
  obtain _|⟨u,_|⟨v,rest⟩⟩ := l <;> simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨turn_of_path h p _ List.mem_cons_self,rfl⟩

theorem aligned (h : s.Realizes t x F) (k : r.Realizes t y H)
    (a : valid s.word i = true) (b : valid r.word j = true)
    (fy : F i = y) (hx : H j = x) :
    (labels s.word i false).map F = (labels r.word j true).map H := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at a b
  obtain ⟨⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩,⟨⟨aX,aY⟩,aL⟩,aR⟩ := a
  obtain ⟨⟨⟨⟨b₁,b₂⟩,b₃⟩,b₄⟩,⟨⟨bX,bY⟩,bL⟩,bR⟩ := b
  have x0 := h.root.trans hx.symm
  have y0 := fy.trans k.root.symm
  obtain ⟨xf,xs⟩ := pair h aX a₁
  obtain ⟨yf,ys⟩ := pair h aY a₂
  obtain ⟨xg,xr⟩ := pair k bY b₂
  obtain ⟨yg,yr⟩ := pair k bX b₁
  rw [x0,y0] at xf yf
  have vx := same h k aX bY x0 (by rw [xs,xr,y0])
  have vy := same h k aY bX y0 (by rw [ys,yr,x0])
  have vl := same h k aL bR (Turn.next t xf xg) (by rw [a₃,b₄,List.map_cons,List.map_cons,x0]; rfl)
  have vr := same h k aR bL (Turn.next t yf yg) (by rw [a₄,b₃,List.map_cons,List.map_cons,y0]; rfl)
  simp only [labels,ite_true,Bool.false_eq_true,ite_false,List.map_append,vx,vy,vl,vr]

theorem rim_turn (h : s.Realizes t x F) (q : soundWord s.word = true)
    (m : i ∈ rim s.word.length) :
    ∃ j ∈ rim s.word.length, Turn G x (F i) (F j) := by
  obtain ⟨j,mj,tj⟩ := List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp q).2 _ m)).1
  have p : Turn G (F 0) (F i) (F j) := h.spin _ (List.contains_iff_mem.mp tj)
  rw [h.root] at p
  exact ⟨j,mj,p⟩

theorem hits (h : s.Realizes t x F) (q : soundWord s.word = true) (e : G.H x y) :
    ∃ i ∈ rim s.word.length, F i = y := by
  have pos := (Bool.and_eq_true_iff.mp q).1
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil (rim s.word.length) (by intro m; simp [m] at pos)
  obtain ⟨_,_,step⟩ := rim_turn h q mi
  obtain ⟨a,ax,ay⟩ := step.edge
  obtain ⟨b,bx,by'⟩ := e
  have path := G.rotation a b (ax.trans bx.symm)
  suffices G.head b ∈ (rim s.word.length).map F from List.mem_map.mp (by rw [← by']; exact this)
  clear bx by'
  induction path with
  | refl => exact List.mem_map.mpr ⟨_,mi,ay.symm⟩
  | @next d reach ih =>
    have tail : G.tail d = x := by
      clear ih
      induction reach with
      | refl => exact ax
      | next _ ih => simpa only [G.follows,rev_rev]
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp ih
    obtain ⟨k,mk,edge⟩ := rim_turn h q mj
    exact List.mem_map.mpr ⟨k,mk,Turn.next t edge ⟨d,tail,eq.symm,rfl⟩⟩

end Edge
end DFlat.Flat
