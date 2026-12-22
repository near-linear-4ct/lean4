import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4732
namespace D4732
noncomputable def patch : Patch := ⟨17, 15, [(0, 1), (0, 16), (0, 19), (0, 28), (0, 31), (1, 2), (1, 31), (2, 3), (2, 30), (2, 31), (3, 4), (3, 29), (3, 30), (4, 5), (4, 29), (5, 6), (5, 17), (5, 21), (5, 29), (6, 7), (6, 21), (7, 8), (7, 21), (7, 25), (8, 9), (8, 24), (8, 25), (9, 10), (9, 22), (9, 24), (10, 11), (10, 22), (11, 12), (11, 22), (11, 23), (12, 13), (12, 20), (12, 23), (12, 26), (13, 14), (13, 26), (14, 15), (14, 26), (14, 27), (15, 16), (15, 27), (16, 19), (16, 27), (17, 18), (17, 19), (17, 20), (17, 21), (17, 28), (17, 29), (18, 20), (18, 21), (18, 22), (18, 23), (18, 24), (18, 25), (19, 20), (19, 26), (19, 27), (19, 28), (20, 23), (20, 26), (21, 25), (22, 23), (22, 24), (24, 25), (26, 27), (28, 29), (28, 30), (28, 31), (29, 30), (30, 31)]⟩
def events : List Event := [
  ⟨[], 0, [49, 52, 63], [[49, 52, 63]]⟩,
  ⟨[(1, 2)], 1, [53, 71], [[52, 53, 71]]⟩,
  ⟨[], 1, [72, 74], [[71, 72, 74]]⟩,
  ⟨[(1, 4)], 1, [2, 3], [[2, 3, 63]]⟩,
  ⟨[(3, 4)], 2, [4, 75], [[72, 73, 75], [3, 4, 73]]⟩,
  ⟨[(3, 5)], 1, [46], [[1, 2, 46]]⟩,
  ⟨[], 1, [47, 62], [[46, 47, 62]]⟩,
  ⟨[], 1, [61, 70], [[61, 62, 70]]⟩,
  ⟨[(0, 7)], 2, [50, 65], [[60, 61, 65], [49, 50, 60]]⟩,
  ⟨[(0, 7)], 1, [42, 43], [[42, 43, 70]]⟩,
  ⟨[(5, 7)], 2, [41, 44], [[41, 43, 45], [44, 45, 47]]⟩,
  ⟨[(6, 8)], 1, [48, 54], [[48, 50, 54]]⟩,
  ⟨[], 1, [57, 64], [[54, 57, 64]]⟩,
  ⟨[(0, 9)], 2, [37, 38], [[36, 38, 65], [36, 37, 64]]⟩,
  ⟨[(3, 10)], 1, [8, 9], [[8, 9, 75]]⟩,
  ⟨[(1, 11)], 2, [7, 11], [[7, 8, 12], [11, 12, 74]]⟩,
  ⟨[(1, 10), (4, 11)], 2, [0, 5], [[0, 4, 6], [5, 6, 9]]⟩,
  ⟨[(0, 11)], 1, [56, 67], [[56, 57, 67]]⟩,
  ⟨[(9, 11)], 2, [32, 33], [[33, 34, 67], [32, 34, 37]]⟩,
  ⟨[(9, 12)], 1, [58, 68], [[56, 58, 68]]⟩,
  ⟨[(9, 13)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(9, 13)], 2, [27, 29], [[28, 29, 68], [27, 28, 31]]⟩,
  ⟨[(2, 14)], 1, [16, 18], [[16, 18, 53]]⟩,
  ⟨[(8, 15)], 2, [17, 55], [[16, 17, 51], [48, 51, 55]]⟩,
  ⟨[(12, 14)], 2, [66, 69], [[58, 59, 69], [55, 59, 66]]⟩,
  ⟨[(2, 14)], 2, [24, 26], [[24, 25, 29], [25, 26, 69]]⟩,
  ⟨[(3, 14), (5, 15)], 2, [35, 39], [[35, 38, 40], [39, 40, 42]]⟩,
  ⟨[(4, 14), (8, 15)], 2, [10, 13], [[13, 14, 18], [10, 11, 14]]⟩,
  ⟨[(2, 14), (5, 15)], 2, [21, 22], [[21, 23, 26], [22, 23, 66]]⟩,
  ⟨[(12, 14)], 2, [15, 19], [[19, 20, 22], [15, 17, 20]]⟩,
  ⟨[(0, 10), (1, 10), (2, 10), (3, 10), (4, 5), (5, 14), (6, 15), (7, 12), (8, 10), (9, 13), (10, 13), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74913, 281474976785569, 4, 74241844385, 140449, 287876257, 18407269537, 36218017, 8955041, 280400274593, 9385730942113, 8, 2209, 289, 16],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [], [], [], [], [22], [], [], [22, 23], [], [], [24], [], [5], [], [], [], [4, 5], [], [1], [], [0, 1], [], [], [], [2], [], [], [8], [], [16], [], [16, 17], [], [], [], [20], [], [], [6], [], [6, 7], [], [], [31], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44], [31, 32], [], [4, 5, 14, 22, 23, 24, 25, 26, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30], [12], [4, 5, 14, 22, 23, 24, 25, 26, 39, 40, 42, 43], [4, 5, 14], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 28, 29], [12, 13], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 18], [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21], [0, 1, 2, 3, 9, 10, 11, 12, 13], [0, 1, 3, 11, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 35, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 39, 40, 41, 42, 43, 44], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44], [41], [20, 28], [27], [0, 1, 3], [16, 17, 19], [8, 15], [2, 9], [6, 7, 33], [22, 23, 24, 25, 26, 39, 40, 42], [22, 23, 26, 39, 40], [40], [24, 25], [22, 23, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4732


open D4732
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
end Bench.D4732
end
