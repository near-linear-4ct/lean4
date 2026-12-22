import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5001
namespace D5001
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 27), (0, 28), (1, 2), (1, 20), (1, 23), (1, 27), (2, 3), (2, 23), (3, 4), (3, 18), (3, 23), (4, 5), (4, 18), (5, 6), (5, 18), (5, 19), (5, 26), (6, 7), (6, 26), (7, 8), (7, 25), (7, 26), (8, 9), (8, 24), (8, 25), (9, 10), (9, 24), (10, 11), (10, 22), (10, 24), (11, 12), (11, 17), (11, 22), (11, 29), (12, 13), (12, 29), (13, 14), (13, 29), (13, 30), (14, 15), (14, 30), (14, 31), (15, 16), (15, 31), (16, 28), (16, 31), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 29), (18, 19), (18, 20), (18, 23), (19, 22), (19, 24), (19, 25), (19, 26), (20, 21), (20, 23), (20, 27), (21, 27), (21, 28), (21, 29), (21, 30), (21, 31), (22, 24), (24, 25), (25, 26), (27, 28), (28, 31), (29, 30), (30, 31)]⟩
def events : List Event := [
  ⟨[], 0, [67, 68, 75], [[67, 68, 75]]⟩,
  ⟨[(1, 2)], 1, [65, 73], [[65, 68, 73]]⟩,
  ⟨[(1, 3)], 1, [42, 43], [[42, 43, 75]]⟩,
  ⟨[(1, 4)], 1, [46, 47], [[46, 47, 73]]⟩,
  ⟨[(1, 4)], 2, [41, 44], [[44, 45, 47], [41, 43, 45]]⟩,
  ⟨[(0, 5)], 1, [66, 74], [[66, 67, 74]]⟩,
  ⟨[(3, 5)], 2, [38, 39], [[39, 40, 74], [38, 40, 42]]⟩,
  ⟨[], 0, [57, 58, 69], [[57, 58, 69]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 69]]⟩,
  ⟨[(9, 10)], 1, [29, 34], [[29, 30, 34]]⟩,
  ⟨[(7, 10)], 2, [33, 49], [[33, 34, 52], [49, 52, 57]]⟩,
  ⟨[(3, 11)], 1, [51, 53], [[51, 53, 66]]⟩,
  ⟨[(11, 12)], 1, [50, 61], [[50, 51, 61]]⟩,
  ⟨[(2, 12)], 2, [63, 72], [[61, 63, 64], [64, 65, 72]]⟩,
  ⟨[(1, 13)], 1, [3], [[1, 3, 46]]⟩,
  ⟨[(1, 12)], 2, [2], [[2, 3, 72]]⟩,
  ⟨[(10, 12)], 2, [35], [[33, 35, 53]]⟩,
  ⟨[(1, 11)], 2, [0, 5], [[0, 2, 7], [5, 7, 63]]⟩,
  ⟨[(1, 10), (6, 11)], 2, [32, 36], [[32, 35, 37], [36, 37, 39]]⟩,
  ⟨[(2, 10), (3, 11)], 2, [54, 55], [[48, 50, 55], [48, 49, 54]]⟩,
  ⟨[(6, 10)], 2, [6, 56], [[5, 6, 62], [55, 56, 62]]⟩,
  ⟨[(8, 11)], 1, [59, 70], [[58, 59, 70]]⟩,
  ⟨[(11, 12)], 1, [60, 71], [[59, 60, 71]]⟩,
  ⟨[(6, 13)], 2, [16, 18], [[16, 17, 54], [17, 18, 60]]⟩,
  ⟨[], 1, [15, 20], [[15, 18, 20]]⟩,
  ⟨[(6, 13)], 2, [19, 22], [[19, 20, 23], [22, 23, 71]]⟩,
  ⟨[(8, 14)], 1, [11, 12], [[11, 12, 56]]⟩,
  ⟨[(10, 14)], 2, [4, 8], [[8, 9, 12], [4, 6, 9]]⟩,
  ⟨[(8, 14), (11, 15)], 2, [21, 25], [[25, 26, 70], [21, 22, 26]]⟩,
  ⟨[(10, 14), (12, 15)], 2, [10, 13], [[13, 14, 16], [10, 11, 14]]⟩,
  ⟨[(9, 14), (12, 15)], 2, [24, 27], [[27, 28, 31], [24, 25, 28]]⟩,
  ⟨[(0, 1), (1, 8), (2, 11), (3, 9), (4, 12), (5, 6), (6, 13), (7, 10), (8, 14), (9, 15), (12, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9280464145, 2321, 140561, 33, 2251809094149393, 1227400465, 65, 36218129, 4760849, 271633, 4, 8, 35050267921, 1173216601361, 9144675902737],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [], [22], [], [7], [], [], [6, 7], [], [3], [], [2, 3], [], [], [], [11], [], [], [9, 11], [], [], [5], [], [1], [], [], [0, 1], [], [], [33], [], [], [20], [], [20, 21], [], [], [37], [], [], [40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [39, 40], [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 19, 31, 32, 33, 34, 35], [0, 1, 4, 5, 9, 10, 11, 13, 14, 15, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 31, 32, 33, 34, 35], [], [31, 33], [24], [2, 3, 12], [6, 7, 8, 16, 17], [6, 7, 8], [0, 1, 4, 5, 9, 10, 11, 13, 14, 15, 34, 35], [4, 5, 9, 10, 11, 13, 14, 15], [9, 10, 11, 13, 14], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 29, 31, 32, 33, 34, 35], [16], [22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 27, 29, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 25, 27, 28, 29, 31, 32, 33, 34, 35], [24, 30], [20, 21, 24, 30, 36, 38], [20, 21, 24, 30, 36, 37, 38, 42, 44], [0, 1, 34], [4, 5], [9, 10, 11], [25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44], [20, 21, 36], [37, 42]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5001


open D5001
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
end Bench.D5001
end
