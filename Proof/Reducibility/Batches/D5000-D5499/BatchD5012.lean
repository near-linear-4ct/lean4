import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5012
namespace D5012
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 28), (0, 30), (0, 31), (1, 2), (1, 31), (2, 3), (2, 29), (2, 31), (3, 4), (3, 20), (3, 29), (4, 5), (4, 20), (5, 6), (5, 19), (5, 20), (6, 7), (6, 19), (7, 8), (7, 19), (7, 26), (8, 9), (8, 26), (9, 10), (9, 24), (9, 25), (9, 26), (10, 11), (10, 25), (11, 12), (11, 18), (11, 25), (12, 13), (12, 18), (13, 14), (13, 18), (13, 21), (14, 15), (14, 21), (14, 27), (15, 16), (15, 27), (15, 30), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 21), (18, 24), (18, 25), (19, 20), (19, 24), (19, 26), (20, 23), (20, 29), (21, 22), (21, 27), (22, 23), (22, 27), (22, 28), (22, 30), (23, 28), (23, 29), (23, 31), (24, 25), (24, 26), (27, 30), (28, 30), (28, 31), (29, 31)]⟩
def events : List Event := [
  ⟨[], 0, [65, 66, 73], [[65, 66, 73]]⟩,
  ⟨[(0, 2)], 1, [63, 67], [[63, 65, 67]]⟩,
  ⟨[(1, 3)], 1, [64, 72], [[64, 66, 72]]⟩,
  ⟨[(3, 4)], 1, [61, 62], [[61, 62, 64]]⟩,
  ⟨[(2, 5)], 2, [49, 51], [[49, 50, 61], [50, 51, 63]]⟩,
  ⟨[(4, 5)], 1, [46, 53], [[46, 49, 53]]⟩,
  ⟨[(5, 6)], 1, [52, 54], [[46, 52, 54]]⟩,
  ⟨[], 1, [55, 70], [[54, 55, 70]]⟩,
  ⟨[(7, 8)], 1, [32, 33], [[32, 33, 55]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(7, 9)], 2, [25, 26], [[26, 27, 70], [25, 27, 30]]⟩,
  ⟨[(2, 10)], 1, [40, 41], [[40, 41, 62]]⟩,
  ⟨[(3, 10)], 2, [39, 44], [[39, 41, 43], [43, 44, 72]]⟩,
  ⟨[(4, 11)], 1, [48, 59], [[48, 51, 59]]⟩,
  ⟨[(1, 12)], 1, [69, 74], [[67, 69, 74]]⟩,
  ⟨[(1, 13)], 2, [60, 75], [[59, 60, 68], [68, 69, 75]]⟩,
  ⟨[(0, 12), (1, 13)], 2, [3, 4], [[2, 4, 74], [2, 3, 73]]⟩,
  ⟨[(6, 12), (11, 13)], 2, [56, 57], [[47, 48, 56], [47, 52, 57]]⟩,
  ⟨[(6, 13)], 1, [45], [[1, 3, 45]]⟩,
  ⟨[(4, 12)], 2, [42], [[42, 44, 45]]⟩,
  ⟨[(11, 12)], 1, [0, 6], [[0, 4, 6]]⟩,
  ⟨[(1, 12)], 2, [5, 8], [[5, 6, 9], [8, 9, 75]]⟩,
  ⟨[(2, 12), (6, 13)], 2, [28, 58], [[57, 58, 71], [26, 28, 71]]⟩,
  ⟨[(3, 12), (5, 13)], 2, [36, 37], [[36, 38, 40], [37, 38, 53]]⟩,
  ⟨[(0, 12), (6, 13)], 2, [7, 11], [[11, 12, 60], [7, 8, 12]]⟩,
  ⟨[(4, 13)], 1, [16, 17], [[16, 17, 56]]⟩,
  ⟨[(4, 13)], 2, [10, 13], [[10, 11, 14], [13, 14, 17]]⟩,
  ⟨[(6, 13), (8, 14)], 2, [31, 34], [[31, 32, 35], [34, 35, 37]]⟩,
  ⟨[(4, 14)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(5, 14)], 2, [18, 22], [[18, 19, 21], [21, 22, 58]]⟩,
  ⟨[(3, 14)], 2, [20, 23], [[23, 24, 28], [20, 22, 24]]⟩,
  ⟨[(0, 1), (1, 2), (2, 12), (3, 6), (4, 8), (7, 14), (8, 15), (10, 14), (11, 13), (12, 15), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70373619311777, 4875134113, 74913, 2209, 294785426593, 1196273526154401, 2322173432997025, 76850337, 143959201, 4498593, 2287650251937, 4, 289, 8, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [18], [], [], [16, 18], [], [], [11], [], [7], [], [], [7, 8], [], [4], [], [2, 4], [], [], [1], [], [], [], [0, 1], [], [33], [], [], [33, 34], [], [5], [], [5, 6], [], [], [12], [], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [0, 1, 2, 3, 4, 14, 15, 22, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 21, 22, 32, 33, 34, 35, 36, 37], [5, 6, 13, 38], [], [], [32, 33, 34, 35, 36, 37], [5, 6, 13], [32, 33, 34, 35, 36], [33, 34, 35], [7, 8, 9], [0, 1, 2, 3, 4, 14, 15], [2, 3, 4], [0, 1, 2, 3, 4, 7, 8, 9, 14, 15, 21, 22, 28, 32, 33, 34, 35, 36, 37], [10, 11], [5, 6, 13, 38, 39], [12, 31], [40], [5, 6, 12, 13, 31, 38, 39, 41], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 40, 43], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37, 40, 43, 44], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 21, 22, 25, 28, 32, 33, 34, 35, 36, 37], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 25, 26, 28, 32, 33, 34, 35, 36, 37], [32], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [24], [23], [16, 17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5012


open D5012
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
end Bench.D5012
end
