import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7017
namespace D7017
noncomputable def patch : Patch := ⟨17, 16, [(0, 1), (0, 16), (0, 30), (0, 32), (1, 2), (1, 32), (2, 3), (2, 22), (2, 27), (2, 32), (3, 4), (3, 20), (3, 22), (4, 5), (4, 20), (5, 6), (5, 20), (5, 23), (6, 7), (6, 23), (7, 8), (7, 19), (7, 23), (8, 9), (8, 19), (8, 24), (8, 25), (9, 10), (9, 25), (9, 26), (10, 11), (10, 26), (11, 12), (11, 18), (11, 26), (12, 13), (12, 18), (13, 14), (13, 17), (13, 18), (13, 28), (13, 31), (14, 15), (14, 31), (15, 16), (15, 29), (15, 31), (16, 29), (16, 30), (17, 18), (17, 19), (17, 21), (17, 24), (17, 27), (17, 28), (18, 24), (18, 25), (18, 26), (19, 20), (19, 21), (19, 23), (19, 24), (20, 21), (20, 22), (20, 23), (21, 22), (21, 27), (22, 27), (24, 25), (25, 26), (27, 28), (27, 29), (27, 30), (27, 32), (28, 29), (28, 31), (29, 30), (29, 31), (30, 32)]⟩
def events : List Event := [
  ⟨[], 0, [74, 75, 77], [[74, 75, 77]]⟩,
  ⟨[(0, 2)], 1, [70, 71], [[70, 71, 74]]⟩,
  ⟨[], 1, [72, 76], [[71, 72, 76]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 76]]⟩,
  ⟨[(0, 5)], 2, [44, 46], [[45, 46, 77], [44, 45, 47]]⟩,
  ⟨[(1, 5)], 1, [40, 41], [[40, 41, 75]]⟩,
  ⟨[(2, 6)], 2, [38, 53], [[38, 40, 54], [53, 54, 70]]⟩,
  ⟨[(0, 6)], 1, [2], [[1, 2, 48]]⟩,
  ⟨[(3, 5)], 2, [3, 73], [[72, 73, 78], [2, 3, 78]]⟩,
  ⟨[(5, 6)], 1, [0, 5], [[0, 3, 5]]⟩,
  ⟨[(5, 6)], 2, [4, 8], [[4, 5, 9], [8, 9, 73]]⟩,
  ⟨[(3, 7)], 1, [39, 49], [[38, 39, 49]]⟩,
  ⟨[], 1, [52, 55], [[49, 52, 55]]⟩,
  ⟨[(8, 9)], 1, [50, 61], [[50, 52, 61]]⟩,
  ⟨[(0, 10)], 2, [59, 66], [[50, 51, 59], [51, 53, 66]]⟩,
  ⟨[(3, 9)], 2, [7, 65], [[65, 66, 67], [7, 8, 67]]⟩,
  ⟨[(8, 10)], 1, [56, 68], [[55, 56, 68]]⟩,
  ⟨[(0, 10)], 2, [24, 26], [[25, 26, 68], [24, 25, 61]]⟩,
  ⟨[], 1, [23, 28], [[23, 26, 28]]⟩,
  ⟨[(0, 11)], 2, [29, 57], [[28, 29, 69], [56, 57, 69]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 57]]⟩,
  ⟨[(7, 13)], 2, [32, 35], [[32, 33, 36], [35, 36, 39]]⟩,
  ⟨[(1, 12), (2, 13)], 2, [37, 42], [[42, 43, 46], [37, 41, 43]]⟩,
  ⟨[(3, 12), (8, 13)], 2, [58, 63], [[58, 59, 62], [62, 63, 65]]⟩,
  ⟨[(10, 13)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(12, 13)], 2, [22, 64], [[58, 60, 64], [21, 22, 60]]⟩,
  ⟨[(7, 13), (11, 14)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(9, 13), (10, 14)], 2, [6, 11], [[11, 12, 63], [6, 7, 12]]⟩,
  ⟨[], 1, [10, 14], [[10, 11, 14]]⟩,
  ⟨[(11, 14)], 2, [13, 17], [[16, 17, 64], [13, 14, 16]]⟩,
  ⟨[(7, 14)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 5), (1, 6), (2, 13), (3, 11), (4, 7), (5, 14), (6, 15), (7, 12), (8, 14), (11, 15), (12, 13), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[314750313553, 9807635537, 2401361, 2129, 2252114563998801, 145, 140369, 34907217, 68461649, 546612305, 273, 1139384034385, 39759729960017, 4, 2238895662161, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [], [], [], [34], [], [], [], [32, 34], [], [], [6], [], [4], [], [3, 4], [], [], [0], [], [], [0, 1], [], [11], [], [], [], [21], [], [], [7], [], [], [7, 8], [], [16], [], [], [16, 17], [], [], [], [15], [], [], [14, 15], [42], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46], [16, 17, 31], [7, 8, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31], [], [7, 8, 16, 17, 18, 19, 20, 21, 22, 24, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [38], [7, 8, 18, 19, 20, 21, 22, 24], [7, 8, 18, 19, 20, 21], [7, 8, 18], [0, 1, 2, 3, 4, 9, 10], [7, 8, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31], [0, 1, 10], [11, 23], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31], [5, 6], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 29, 30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31], [26], [22], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 38, 39], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 38, 39, 40, 41, 45, 46], [32, 33, 34, 35, 36], [32, 33, 34], [14, 15, 40, 41, 46], [40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 44, 45, 46], [14, 15, 41], [36]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7017


open D7017
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x2 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))
theorem step2 : checkChunk gs net x2 2 init = true := by decide +kernel
theorem v2 : Verified gs net init 2 x2 :=
  chunk_verified (n:=2) good perm v0 step2
def x5 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x2)))))
theorem step5 : checkChunk gs net x5 3 x2 = true := by decide +kernel
theorem v5 : Verified gs net init 5 x5 :=
  chunk_verified (n:=3) good perm v2 step5
theorem step7 : checkChunk gs net (validMask gs) 2 x5 = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=2) good perm v5 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D7017
end
