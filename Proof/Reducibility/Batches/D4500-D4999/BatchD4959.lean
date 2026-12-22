import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4959
namespace D4959
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 28), (1, 2), (1, 22), (1, 23), (1, 28), (2, 3), (2, 22), (2, 25), (3, 4), (3, 25), (4, 5), (4, 25), (4, 27), (5, 6), (5, 27), (6, 7), (6, 21), (6, 27), (7, 8), (7, 20), (7, 21), (8, 9), (8, 20), (9, 10), (9, 20), (9, 24), (10, 11), (10, 24), (11, 12), (11, 19), (11, 24), (12, 13), (12, 17), (12, 18), (12, 19), (13, 14), (13, 18), (13, 26), (14, 15), (14, 26), (15, 16), (15, 26), (15, 29), (16, 28), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (18, 26), (19, 20), (19, 24), (20, 21), (20, 24), (21, 22), (21, 25), (21, 27), (22, 23), (22, 25), (23, 26), (23, 28), (23, 29), (25, 27), (26, 29), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [65, 66, 69], [[65, 66, 69]]⟩,
  ⟨[(1, 2)], 1, [64, 68], [[64, 66, 68]]⟩,
  ⟨[(2, 3)], 1, [53, 54], [[53, 54, 64]]⟩,
  ⟨[(0, 4)], 1, [5, 6], [[5, 6, 65]]⟩,
  ⟨[(4, 5)], 1, [4, 62], [[4, 5, 62]]⟩,
  ⟨[(3, 5)], 2, [47, 51], [[47, 52, 53], [51, 52, 62]]⟩,
  ⟨[(1, 6)], 1, [45, 46], [[45, 46, 69]]⟩,
  ⟨[(2, 6)], 2, [42, 43], [[42, 44, 46], [43, 44, 68]]⟩,
  ⟨[(5, 7)], 1, [34, 35], [[34, 35, 47]]⟩,
  ⟨[(7, 8)], 1, [36, 48], [[34, 36, 48]]⟩,
  ⟨[], 1, [49, 55], [[48, 49, 55]]⟩,
  ⟨[(1, 10)], 2, [57, 59], [[49, 50, 57], [50, 51, 59]]⟩,
  ⟨[(0, 10)], 1, [38, 39], [[38, 39, 54]]⟩,
  ⟨[(5, 10)], 2, [37, 40], [[37, 39, 41], [40, 41, 43]]⟩,
  ⟨[(1, 11)], 1, [56, 58], [[55, 56, 58]]⟩,
  ⟨[(8, 12)], 2, [30, 32], [[31, 32, 56], [30, 31, 36]]⟩,
  ⟨[(2, 12)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(4, 11)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(5, 10), (7, 11)], 2, [33], [[33, 35, 38]]⟩,
  ⟨[(9, 10)], 1, [21, 22], [[21, 22, 57]]⟩,
  ⟨[], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[], 1, [19, 61], [[18, 19, 61]]⟩,
  ⟨[(0, 12)], 2, [63, 67], [[60, 61, 67], [59, 60, 63]]⟩,
  ⟨[(3, 13)], 2, [3, 9], [[8, 9, 63], [3, 4, 8]]⟩,
  ⟨[(10, 13)], 1, [20, 24], [[20, 21, 24]]⟩,
  ⟨[(8, 13)], 2, [23, 27], [[26, 27, 58], [23, 24, 26]]⟩,
  ⟨[(2, 13)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(3, 14)], 1, [13, 14], [[13, 14, 67]]⟩,
  ⟨[(10, 15)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(0, 14), (10, 15)], 2, [12, 15], [[12, 14, 16], [15, 16, 19]]⟩,
  ⟨[(0, 7), (1, 12), (2, 7), (3, 10), (4, 14), (5, 15), (6, 11), (7, 8), (9, 13), (11, 14), (12, 13), (13, 15), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18565207177, 35745076361, 2459079817, 2266249, 300169, 17, 33, 143824009, 521, 559731086473, 17545, 4, 18839111898249],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [], [18], [], [11], [], [], [2], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [15], [], [9], [], [8, 9], [], [], [5], [], [], [5, 6], [], [], [], [21], [], [17], [], [], [23], [], [23, 24], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [31], [30], [21, 29], [5, 6, 7, 8, 9, 20, 21, 22, 28, 29], [5, 6, 7, 8, 9, 15, 16, 20, 21, 22, 26, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26, 27, 28, 29, 35, 36], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26, 27, 28, 29, 30, 34, 35, 36], [17, 25], [5, 6, 7, 8, 9, 20, 22], [5, 6, 20], [15, 16], [7, 8, 9], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 12, 14], [0, 1, 14], [36], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 25, 26, 27, 28, 29, 30, 34, 35, 36, 38], [18, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 38, 39], [2, 3, 4], [23, 24, 32], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4959


open D4959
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
end Bench.D4959
end
