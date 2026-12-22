import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5000
namespace D5000
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 29), (0, 31), (1, 2), (1, 31), (2, 3), (2, 28), (2, 31), (3, 4), (3, 17), (3, 23), (3, 28), (4, 5), (4, 23), (4, 26), (5, 6), (5, 26), (6, 7), (6, 24), (6, 26), (7, 8), (7, 24), (7, 25), (8, 9), (8, 22), (8, 25), (9, 10), (9, 22), (10, 11), (10, 20), (10, 22), (10, 27), (11, 12), (11, 27), (12, 13), (12, 19), (12, 27), (13, 14), (13, 19), (14, 15), (14, 18), (14, 19), (14, 30), (15, 16), (15, 30), (16, 29), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 23), (17, 28), (18, 19), (18, 28), (18, 29), (18, 30), (18, 31), (19, 20), (19, 27), (20, 21), (20, 22), (20, 27), (21, 22), (21, 23), (21, 24), (21, 25), (21, 26), (22, 25), (23, 26), (24, 25), (24, 26), (28, 31), (29, 30), (29, 31)]⟩
def events : List Event := [
  ⟨[], 0, [61, 62, 64], [[61, 62, 64]]⟩,
  ⟨[(1, 2)], 1, [30, 31], [[30, 31, 62]]⟩,
  ⟨[(2, 3)], 1, [32, 63], [[30, 32, 63]]⟩,
  ⟨[(0, 4)], 1, [50, 51], [[50, 51, 61]]⟩,
  ⟨[(0, 5)], 2, [49, 60], [[59, 60, 63], [49, 50, 59]]⟩,
  ⟨[(2, 5)], 1, [27, 28], [[27, 28, 31]]⟩,
  ⟨[], 1, [24, 25], [[24, 25, 28]]⟩,
  ⟨[(1, 6)], 2, [26, 67], [[25, 26, 69], [64, 67, 69]]⟩,
  ⟨[(0, 7)], 1, [52, 65], [[51, 52, 65]]⟩,
  ⟨[(0, 8)], 1, [66, 71], [[66, 67, 71]]⟩,
  ⟨[(0, 9)], 2, [70, 72], [[65, 68, 70], [66, 68, 72]]⟩,
  ⟨[(7, 9)], 1, [10, 11], [[10, 11, 52]]⟩,
  ⟨[(9, 10)], 1, [12, 53], [[10, 12, 53]]⟩,
  ⟨[(4, 10)], 2, [54, 55], [[48, 53, 55], [48, 49, 54]]⟩,
  ⟨[(0, 10), (6, 11)], 2, [21, 22], [[21, 23, 26], [22, 23, 71]]⟩,
  ⟨[(7, 10)], 2, [18, 20], [[18, 19, 22], [19, 20, 72]]⟩,
  ⟨[(6, 11)], 1, [58, 73], [[55, 58, 73]]⟩,
  ⟨[(11, 12)], 1, [56, 75], [[56, 58, 75]]⟩,
  ⟨[(12, 13)], 1, [57, 74], [[56, 57, 74]]⟩,
  ⟨[(0, 14)], 2, [42, 43], [[41, 43, 57], [41, 42, 54]]⟩,
  ⟨[(4, 13), (11, 14)], 2, [6, 8], [[6, 7, 12], [7, 8, 73]]⟩,
  ⟨[(0, 14)], 1, [46, 47], [[46, 47, 74]]⟩,
  ⟨[(14, 15)], 1, [2], [[1, 2, 46]]⟩,
  ⟨[(12, 14)], 2, [3], [[2, 3, 75]]⟩,
  ⟨[(11, 13), (12, 14)], 2, [40, 44], [[44, 45, 47], [40, 43, 45]]⟩,
  ⟨[(0, 13), (12, 14)], 2, [0, 4], [[0, 3, 5], [4, 5, 8]]⟩,
  ⟨[(8, 13), (9, 14)], 2, [9, 15], [[9, 11, 14], [14, 15, 70]]⟩,
  ⟨[(6, 13)], 2, [13, 16], [[13, 15, 17], [16, 17, 20]]⟩,
  ⟨[(4, 14)], 1, [38, 39], [[38, 39, 42]]⟩,
  ⟨[(2, 14)], 2, [35, 37], [[35, 36, 39], [36, 37, 60]]⟩,
  ⟨[(3, 14)], 2, [29, 33], [[29, 32, 34], [33, 34, 37]]⟩,
  ⟨[(0, 8), (1, 9), (2, 11), (3, 6), (4, 13), (5, 13), (6, 10), (8, 9), (9, 13), (10, 14), (11, 15), (12, 14), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1105, 2517541134929, 77999710801, 1227170385, 2251799813686353, 35988049, 2129, 598609, 8725073, 33361, 4448395857, 145, 4, 9114610901585, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [9], [], [], [9, 10], [], [], [], [16], [], [7], [], [], [5], [], [], [5, 6], [], [23], [], [], [], [25], [], [37], [], [], [37, 38], [], [], [0], [], [], [0, 1], [], [2], [], [], [2, 4], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 3, 5, 6, 7, 8, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [5, 6, 7, 8, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 43, 44], [], [30], [16, 29], [2, 4, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 3, 39, 42], [0, 1, 3], [5, 6, 7, 8, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 43, 44], [37, 38, 43], [42], [5, 6, 7, 8, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36], [30, 34], [5, 6, 7, 8, 24, 30, 31, 32, 34], [5, 6, 7, 8, 23, 24, 26, 30, 31, 32, 33, 34], [7, 8, 30, 31, 34], [25, 35], [7, 8], [23, 26], [5, 6, 24], [9, 10, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5000


open D5000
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
end Bench.D5000
end
