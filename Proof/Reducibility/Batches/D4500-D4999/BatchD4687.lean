import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4687
namespace D4687
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 28), (1, 2), (1, 22), (1, 28), (2, 3), (2, 17), (2, 21), (2, 22), (2, 24), (3, 4), (3, 24), (4, 5), (4, 24), (4, 27), (5, 6), (5, 27), (6, 7), (6, 26), (6, 27), (7, 8), (7, 23), (7, 26), (8, 9), (8, 20), (8, 23), (9, 10), (9, 20), (10, 11), (10, 17), (10, 19), (10, 20), (11, 12), (11, 19), (12, 13), (12, 18), (12, 19), (12, 25), (13, 14), (13, 25), (14, 15), (14, 25), (14, 29), (15, 16), (15, 29), (16, 28), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (18, 22), (18, 25), (20, 21), (20, 23), (21, 23), (21, 24), (21, 26), (21, 27), (22, 25), (22, 28), (22, 29), (23, 26), (24, 27), (25, 29), (26, 27), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [36, 38, 55], [[36, 38, 55]]⟩,
  ⟨[], 1, [54, 62], [[54, 55, 62]]⟩,
  ⟨[(2, 3)], 1, [48, 52], [[48, 52, 54]]⟩,
  ⟨[(0, 4)], 2, [37, 49], [[48, 49, 53], [36, 37, 53]]⟩,
  ⟨[(0, 4)], 1, [7, 9], [[7, 9, 52]]⟩,
  ⟨[(0, 5)], 1, [30, 31], [[30, 31, 49]]⟩,
  ⟨[(5, 6)], 1, [32, 50], [[30, 32, 50]]⟩,
  ⟨[(4, 6)], 2, [8, 56], [[7, 8, 51], [50, 51, 56]]⟩,
  ⟨[(4, 7)], 1, [27, 28], [[27, 28, 32]]⟩,
  ⟨[(4, 8)], 1, [57, 58], [[56, 57, 58]]⟩,
  ⟨[(4, 9)], 2, [24, 26], [[25, 26, 57], [24, 25, 28]]⟩,
  ⟨[(2, 9)], 1, [64, 67], [[62, 64, 67]]⟩,
  ⟨[(9, 10)], 1, [63, 69], [[63, 64, 69]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 69]]⟩,
  ⟨[(11, 12)], 1, [2], [[1, 2, 46]]⟩,
  ⟨[(10, 11)], 2, [0, 4], [[4, 5, 63], [0, 2, 5]]⟩,
  ⟨[(0, 11)], 2, [3], [[3, 4, 9]]⟩,
  ⟨[(4, 11)], 1, [60, 65], [[58, 60, 65]]⟩,
  ⟨[(11, 12)], 1, [61, 68], [[60, 61, 68]]⟩,
  ⟨[(6, 13)], 2, [10, 66], [[8, 10, 59], [59, 61, 66]]⟩,
  ⟨[(6, 13)], 1, [19, 20], [[19, 20, 68]]⟩,
  ⟨[(11, 14)], 2, [18, 22], [[22, 23, 65], [18, 19, 23]]⟩,
  ⟨[(2, 13)], 2, [21], [[21, 22, 26]]⟩,
  ⟨[(1, 13)], 1, [35, 40], [[35, 38, 40]]⟩,
  ⟨[(9, 13)], 2, [39, 43], [[39, 40, 42], [42, 43, 67]]⟩,
  ⟨[(10, 13)], 2, [41, 44], [[44, 45, 47], [41, 43, 45]]⟩,
  ⟨[(3, 13), (5, 14)], 2, [29, 33], [[33, 34, 37], [29, 31, 34]]⟩,
  ⟨[(11, 14)], 1, [16, 17], [[16, 17, 20]]⟩,
  ⟨[(6, 14)], 2, [13, 14], [[13, 15, 17], [14, 15, 66]]⟩,
  ⟨[(12, 14)], 2, [6, 11], [[6, 10, 12], [11, 12, 14]]⟩,
  ⟨[(1, 4), (2, 14), (3, 15), (4, 12), (5, 6), (6, 14), (7, 12), (9, 12), (10, 13), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 77999712329, 2300913737, 35989577, 265, 17, 4532297, 1033, 284158142537, 600137, 34889, 4, 9389488810057],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [22], [], [], [], [20], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 4], [], [], [14], [], [], [12], [], [28], [], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31, 32, 33], [], [28, 30], [], [6], [], [], [5, 6], [], [], [11], [], [9, 11], [], [], [8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [7, 8], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 27, 29, 31, 32], [31], [20, 35], [5, 6, 37], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [40], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 27, 29], [12, 27], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19], [16], [0, 1, 2, 3, 4, 15, 16, 17, 18], [0, 1, 3, 16, 17], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [21, 22], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [13, 14], [0, 1, 3], [9, 10, 11], [2, 4, 15], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4687


open D4687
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
def x8 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x5)))))
theorem step8 : checkChunk gs net x8 3 x5 = true := by decide +kernel
theorem v8 : Verified gs net init 8 x8 :=
  chunk_verified (n:=3) good perm v5 step8
def x11 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x8)))))
theorem step11 : checkChunk gs net x11 3 x8 = true := by decide +kernel
theorem v11 : Verified gs net init 11 x11 :=
  chunk_verified (n:=3) good perm v8 step11
theorem step13 : checkChunk gs net (validMask gs) 2 x11 = true := by decide +kernel
theorem v13 : Verified gs net init 13 (validMask gs) :=
  chunk_verified (n:=2) good perm v11 step13
theorem result : Certified patch 13 := DFlat.Cache.certify LocalDB.valid program_ok routing v13
#print axioms result
end Bench.D4687
end
