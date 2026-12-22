import DFlat.Generic.Bridge

/-! Small composition lemmas. They allow individual reductions to be checked in
separate declarations. Nothing about candidate integers is assumed. -/
namespace DFlat.Slice
open Probe

theorem run_piece {α : Type} {op : Nat → α → Nat} {xs : List α} {x y z : Nat}
    (k : Nat) (a : (xs.take k).foldl op x = y) (b : (xs.drop k).foldl op y = z) :
    xs.foldl op x = z := by
  conv => lhs; arg 3; rw [←List.take_append_drop k xs]
  rw [List.foldl_append,a,b]

theorem initial_piece {events cnv x y}
    (a : (Trit.compile Trit.empty events).foldl triangleStep 1 = x)
    (b : List.foldl exchange x cnv = y) :
    seed events cnv = y := by rw [seed,initial,a,b]

def oneGrade (m b lanes x : Nat) :=
  if m == 0 then x &&& low lanes else
    Feasible.walk b lanes (m/2-1) (m-1) [(m-1,m/2)] (x &&& low (b <<< (m-1)))

theorem grade_piece {m b w lanes x y tail out}
    (a : oneGrade m b lanes x = y)
    (rest : Feasible.grades tail (x >>> w) = out) :
    Feasible.grades ((m,b,w,lanes)::tail) x = y ||| (out <<< w) := by
  rw [Feasible.grades,rest,←a]
  rfl

theorem step_piece {gs net seed j x y f r}
    (hg : Good gs) (hn : disjoint net = true) (prev : Verified gs net seed j x)
    (a : Feasible.grades gs x = y)
    (b : net.foldl exchange y = f) (c : net.reverse.foldl exchange y = r)
    (d : clean gs (y ||| f ||| r)) :
    Verified gs net seed (j+1) (y ||| f ||| r) :=
  advance_verified hg hn prev (by simp only [Feasible.step,a,b,c]) d

end DFlat.Slice
