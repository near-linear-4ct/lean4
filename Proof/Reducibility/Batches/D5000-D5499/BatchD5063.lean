import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5063
namespace D5063
noncomputable def patch : Patch := ⟨17, 16, [(0, 1), (0, 16), (0, 20), (0, 23), (0, 32), (1, 2), (1, 32), (2, 3), (2, 30), (2, 32), (3, 4), (3, 30), (4, 5), (4, 30), (4, 31), (5, 6), (5, 31), (6, 7), (6, 18), (6, 31), (7, 8), (7, 18), (8, 9), (8, 18), (8, 19), (9, 10), (9, 19), (10, 11), (10, 19), (10, 27), (11, 12), (11, 27), (12, 13), (12, 26), (12, 27), (12, 28), (13, 14), (13, 28), (13, 29), (14, 15), (14, 29), (15, 16), (15, 21), (15, 24), (15, 29), (16, 23), (16, 24), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 25), (17, 26), (18, 19), (18, 25), (18, 31), (19, 26), (19, 27), (20, 22), (20, 23), (20, 25), (20, 30), (20, 32), (21, 22), (21, 24), (21, 26), (21, 28), (21, 29), (22, 23), (22, 24), (23, 24), (25, 30), (25, 31), (26, 27), (26, 28), (28, 29), (30, 31), (30, 32)]⟩
def events : List Event := [
  ⟨[], 0, [66, 67, 75], [[66, 67, 75]]⟩,
  ⟨[], 1, [33, 35], [[33, 35, 75]]⟩,
  ⟨[(0, 3)], 1, [50, 53], [[50, 53, 66]]⟩,
  ⟨[(2, 4)], 1, [34, 74], [[33, 34, 74]]⟩,
  ⟨[(2, 4)], 2, [48, 58], [[57, 58, 74], [48, 53, 57]]⟩,
  ⟨[(1, 5)], 1, [68, 76], [[67, 68, 76]]⟩,
  ⟨[(0, 5)], 2, [32, 38], [[32, 35, 37], [37, 38, 76]]⟩,
  ⟨[(3, 6)], 1, [51, 64], [[50, 51, 64]]⟩,
  ⟨[], 1, [65, 70], [[64, 65, 70]]⟩,
  ⟨[], 1, [69, 71], [[69, 70, 71]]⟩,
  ⟨[(6, 9)], 2, [49, 60], [[49, 51, 59], [59, 60, 69]]⟩,
  ⟨[(0, 9)], 1, [42, 44], [[42, 44, 68]]⟩,
  ⟨[(3, 9)], 2, [36, 39], [[39, 40, 44], [36, 38, 40]]⟩,
  ⟨[(0, 10)], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[], 1, [45], [[1, 3, 45]]⟩,
  ⟨[(6, 10)], 2, [46], [[45, 46, 71]]⟩,
  ⟨[(3, 9), (7, 10)], 2, [43], [[42, 43, 65]]⟩,
  ⟨[(8, 9)], 1, [52, 61], [[49, 52, 61]]⟩,
  ⟨[], 1, [62, 72], [[61, 62, 72]]⟩,
  ⟨[], 1, [73, 77], [[72, 73, 77]]⟩,
  ⟨[(9, 12)], 2, [47, 56], [[55, 56, 73], [47, 52, 55]]⟩,
  ⟨[(6, 11), (10, 12)], 2, [4, 78], [[62, 63, 78], [2, 4, 63]]⟩,
  ⟨[(4, 11), (6, 12)], 2, [54], [[47, 48, 54]]⟩,
  ⟨[(7, 10), (8, 11)], 2, [41], [[41, 43, 46]]⟩,
  ⟨[(1, 10)], 1, [28, 29], [[28, 29, 58]]⟩,
  ⟨[(2, 10)], 2, [27, 30], [[27, 29, 31], [30, 31, 34]]⟩,
  ⟨[(4, 11)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(6, 11)], 2, [5, 8], [[5, 6, 9], [8, 9, 78]]⟩,
  ⟨[(9, 12)], 1, [13, 14], [[13, 14, 77]]⟩,
  ⟨[], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(7, 13)], 2, [15, 18], [[15, 16, 19], [18, 19, 56]]⟩,
  ⟨[(9, 13), (12, 14)], 2, [7, 10], [[10, 11, 13], [7, 8, 11]]⟩,
  ⟨[(8, 14)], 1, [23, 24], [[23, 24, 54]]⟩,
  ⟨[(12, 15)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(2, 14), (12, 15)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(0, 6), (1, 11), (2, 13), (3, 8), (4, 7), (5, 9), (6, 13), (7, 12), (8, 14), (9, 15), (11, 12), (12, 15), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[140737488655521, 300193, 17994913, 4, 5022063695009, 2392537302340769, 8, 9420110206113, 4644337116026017, 9836860577, 575837345, 35606664353, 280419800225, 289, 17569, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [], [], [], [], [13], [], [], [11, 13], [], [6], [], [5, 6], [], [], [9], [], [], [7, 9], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [14], [], [], [14, 15], [], [], [38], [], [], [31], [], [], [], [30, 31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [17], [], [2, 3, 4, 18], [5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 14, 15, 16, 18, 30, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46], [], [], [0, 1, 2, 3, 4, 14, 15, 16, 18, 41, 42, 43], [2, 3, 4], [22], [7, 8, 9], [0, 1, 14, 15, 16, 41, 43], [0, 1, 16], [5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 33], [29], [5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24], [11, 12, 13, 19, 20], [20], [0, 1, 2, 3, 4, 14, 15, 16, 18, 30, 31, 32, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [26], [30, 31, 32, 38, 39, 40, 45, 46], [30, 31, 32, 38, 39, 40], [30, 31, 32], [5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 29, 33, 34], [0, 1, 2, 3, 4, 14, 15, 16, 18, 26, 30, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46], [5, 6, 7, 8, 9, 10, 21, 22, 23], [7, 8, 9, 21, 22], [14, 15, 43], [45], [38, 39], [5, 6, 10], [11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5063


open D5063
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
theorem step6 : checkChunk gs net (validMask gs) 1 x5 = true := by decide +kernel
theorem v6 : Verified gs net init 6 (validMask gs) :=
  chunk_verified (n:=1) good perm v5 step6
theorem result : Certified patch 6 := DFlat.Cache.certify LocalDB.valid program_ok routing v6
#print axioms result
end Bench.D5063
end
