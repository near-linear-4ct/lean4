import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4982
namespace D4982
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 18), (1, 19), (1, 26), (2, 3), (2, 19), (2, 24), (3, 4), (3, 24), (4, 5), (4, 24), (4, 27), (5, 6), (5, 27), (5, 28), (6, 7), (6, 28), (7, 8), (7, 20), (7, 28), (8, 9), (8, 17), (8, 20), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 29), (11, 12), (11, 29), (12, 13), (12, 25), (12, 29), (13, 14), (13, 22), (13, 23), (13, 25), (14, 15), (14, 23), (14, 30), (15, 16), (15, 30), (16, 26), (16, 30), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 19), (18, 23), (18, 26), (19, 20), (19, 24), (20, 24), (20, 27), (20, 28), (21, 22), (21, 25), (21, 29), (22, 23), (22, 25), (23, 26), (23, 30), (24, 27), (25, 29), (26, 30), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [2, 46], [[1, 2, 46]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 56], [[4, 6, 56]]⟩,
  ⟨[], 1, [55, 67], [[55, 56, 67]]⟩,
  ⟨[(0, 3)], 2, [47, 68], [[46, 47, 71], [67, 68, 71]]⟩,
  ⟨[(3, 4)], 1, [44, 45], [[44, 45, 47]]⟩,
  ⟨[(3, 4)], 2, [41, 42], [[42, 43, 68], [41, 43, 45]]⟩,
  ⟨[(2, 5)], 1, [5, 54], [[4, 5, 54]]⟩,
  ⟨[(0, 5)], 2, [49, 53], [[48, 49, 54], [48, 53, 55]]⟩,
  ⟨[(0, 6)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[], 1, [9, 58], [[8, 9, 58]]⟩,
  ⟨[(5, 7)], 2, [50, 59], [[57, 58, 59], [49, 50, 57]]⟩,
  ⟨[(0, 8)], 1, [52, 65], [[52, 53, 65]]⟩,
  ⟨[(8, 9)], 1, [51, 62], [[51, 52, 62]]⟩,
  ⟨[(8, 10)], 1, [38, 39], [[38, 39, 65]]⟩,
  ⟨[(8, 11)], 2, [40, 63], [[62, 63, 66], [38, 40, 66]]⟩,
  ⟨[], 1, [64, 70], [[63, 64, 70]]⟩,
  ⟨[(10, 11)], 2, [34, 36], [[35, 36, 70], [34, 35, 40]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [25, 26], [[24, 26, 51], [24, 25, 50]]⟩,
  ⟨[(0, 12)], 1, [60, 69], [[59, 60, 69]]⟩,
  ⟨[], 1, [13, 14], [[13, 14, 69]]⟩,
  ⟨[], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(12, 14)], 2, [17, 61], [[16, 17, 72], [60, 61, 72]]⟩,
  ⟨[(2, 14), (8, 15)], 2, [37], [[37, 39, 42]]⟩,
  ⟨[(5, 14)], 2, [7, 10], [[7, 9, 11], [10, 11, 13]]⟩,
  ⟨[(8, 13), (11, 14)], 2, [20, 22], [[20, 21, 25], [21, 22, 61]]⟩,
  ⟨[(2, 13)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(9, 14)], 1, [32, 33], [[32, 33, 36]]⟩,
  ⟨[(10, 14)], 2, [29, 30], [[30, 31, 64], [29, 31, 33]]⟩,
  ⟨[(0, 14)], 2, [23, 27], [[23, 26, 28], [27, 28, 30]]⟩,
  ⟨[(0, 1), (1, 6), (2, 8), (3, 11), (4, 12), (5, 13), (6, 9), (7, 8), (8, 14), (9, 15), (10, 15), (11, 15), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18125961, 17, 33, 2397321, 68457609, 297033569417, 571911476361, 521, 39335531657, 4, 17545, 136329, 2291438729, 8955687638153],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [], [41], [], [30], [], [], [9], [], [9, 10], [], [], [14], [], [], [5], [], [], [5, 6], [], [], [7], [], [], [0], [], [0, 1], [], [], [3], [], [], [3, 4], [], [], [], [20], [], [11], [], [], [35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [35, 36], [5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 27, 28, 29, 30, 31, 33], [5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 27, 28, 29, 30], [7, 18], [17], [0, 1, 2, 3, 4, 17, 19, 20, 21, 22, 23, 25], [0, 1, 2, 3, 4, 17, 19, 20, 21, 22, 23, 24, 25, 26], [33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [40, 41], [5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 27, 29, 30], [29, 30], [5, 6, 8, 9, 10, 12, 13, 14, 15, 16], [5, 6, 8, 12, 13, 14], [5, 6, 8], [0, 1, 2, 3, 4, 19, 20, 21, 22, 23], [0, 1, 2, 3, 4, 19, 21], [0, 1, 2], [24], [20, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41], [11, 34], [9, 10, 15], [3, 4, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 39, 40, 41], [12, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4982


open D4982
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
theorem step10 : checkChunk gs net (validMask gs) 2 x8 = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=2) good perm v8 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D4982
end
