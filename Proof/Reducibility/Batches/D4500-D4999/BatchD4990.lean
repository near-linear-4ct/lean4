import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4990
namespace D4990
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 27), (0, 28), (1, 2), (1, 28), (1, 29), (2, 3), (2, 24), (2, 29), (3, 4), (3, 24), (4, 5), (4, 19), (4, 24), (5, 6), (5, 19), (5, 23), (6, 7), (6, 23), (7, 8), (7, 23), (7, 26), (8, 9), (8, 26), (9, 10), (9, 18), (9, 25), (9, 26), (10, 11), (10, 25), (11, 12), (11, 22), (11, 25), (12, 13), (12, 22), (13, 14), (13, 17), (13, 22), (14, 15), (14, 17), (14, 21), (15, 16), (15, 21), (16, 21), (16, 27), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 19), (18, 22), (18, 23), (18, 25), (18, 26), (19, 20), (19, 23), (19, 24), (20, 21), (20, 24), (20, 27), (20, 28), (20, 29), (21, 27), (22, 25), (23, 26), (24, 29), (27, 28), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [4, 6, 9], [[4, 6, 9]]⟩,
  ⟨[], 1, [8, 67], [[8, 9, 67]]⟩,
  ⟨[], 1, [60, 63], [[60, 63, 67]]⟩,
  ⟨[(1, 3)], 2, [5, 62], [[5, 6, 69], [62, 63, 69]]⟩,
  ⟨[], 1, [61, 68], [[61, 62, 68]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 68]]⟩,
  ⟨[(5, 6)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(4, 5)], 2, [44, 59], [[44, 45, 64], [59, 61, 64]]⟩,
  ⟨[], 1, [48, 49], [[48, 49, 59]]⟩,
  ⟨[(1, 7)], 2, [47, 58], [[47, 48, 56], [56, 58, 60]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [0], [[0, 3, 5]]⟩,
  ⟨[(1, 6)], 1, [40, 41], [[40, 41, 49]]⟩,
  ⟨[(6, 7)], 1, [36, 37], [[36, 37, 40]]⟩,
  ⟨[], 1, [38, 50], [[37, 38, 50]]⟩,
  ⟨[(3, 8)], 2, [51, 52], [[46, 47, 51], [46, 50, 52]]⟩,
  ⟨[], 1, [54, 65], [[52, 54, 65]]⟩,
  ⟨[(9, 10)], 1, [26, 27], [[26, 27, 54]]⟩,
  ⟨[(10, 11)], 1, [28, 55], [[26, 28, 55]]⟩,
  ⟨[(8, 11)], 2, [57, 66], [[51, 53, 57], [53, 55, 66]]⟩,
  ⟨[(11, 12)], 1, [16, 17], [[16, 17, 57]]⟩,
  ⟨[(4, 13)], 2, [12, 14], [[13, 14, 58], [12, 13, 16]]⟩,
  ⟨[(2, 12)], 2, [7, 10], [[10, 11, 14], [7, 8, 11]]⟩,
  ⟨[(5, 12), (6, 13)], 2, [39, 42], [[39, 41, 43], [42, 43, 44]]⟩,
  ⟨[(3, 13)], 1, [34, 35], [[34, 35, 38]]⟩,
  ⟨[(9, 13)], 2, [31, 33], [[32, 33, 65], [31, 32, 35]]⟩,
  ⟨[(10, 13)], 2, [25, 29], [[29, 30, 33], [25, 27, 30]]⟩,
  ⟨[(11, 14)], 1, [21, 22], [[21, 22, 66]]⟩,
  ⟨[(4, 15)], 2, [15, 18], [[18, 19, 21], [15, 17, 19]]⟩,
  ⟨[(4, 14), (8, 15)], 2, [20, 23], [[23, 24, 28], [20, 22, 24]]⟩,
  ⟨[(0, 1), (2, 5), (3, 6), (4, 5), (6, 8), (7, 14), (8, 15), (9, 13), (10, 11), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[157346469009, 76846225, 9361, 281632323179665, 2287650247825, 4875130001, 136337, 273, 143955089, 4494481, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [27], [], [], [], [40], [], [13], [], [], [12, 13], [], [15], [], [], [3], [], [2, 3], [], [], [1], [], [], [], [0, 1], [], [6], [], [], [5, 6], [], [8], [], [], [8, 9], [], [25], [], [], [10], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], [5, 6, 7, 8, 9, 20, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], [], [25, 26], [8, 9, 24], [0, 1, 2, 3, 4, 15, 16, 17, 18, 19], [5, 6, 7, 20, 21], [0, 1, 2, 3, 4, 18, 19], [20], [0, 1, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28], [15, 16], [12, 13, 14], [25, 26, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40], [5, 6, 7], [2, 3, 4], [39, 40], [34], [27, 36]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4990


open D4990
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
theorem step11 : checkChunk gs net (validMask gs) 3 x8 = true := by decide +kernel
theorem v11 : Verified gs net init 11 (validMask gs) :=
  chunk_verified (n:=3) good perm v8 step11
theorem result : Certified patch 11 := DFlat.Cache.certify LocalDB.valid program_ok routing v11
#print axioms result
end Bench.D4990
end
