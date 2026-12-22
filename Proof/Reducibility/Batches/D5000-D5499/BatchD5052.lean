import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5052
namespace D5052
noncomputable def patch : Patch := ⟨17, 14, [(0, 1), (0, 16), (0, 23), (0, 30), (1, 2), (1, 30), (2, 3), (2, 24), (2, 25), (2, 30), (3, 4), (3, 25), (4, 5), (4, 19), (4, 25), (5, 6), (5, 19), (6, 7), (6, 18), (6, 19), (7, 8), (7, 18), (8, 9), (8, 18), (8, 29), (9, 10), (9, 29), (10, 11), (10, 27), (10, 29), (11, 12), (11, 27), (12, 13), (12, 27), (12, 28), (13, 14), (13, 28), (14, 15), (14, 20), (14, 26), (14, 28), (15, 16), (15, 26), (16, 22), (16, 23), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 21), (18, 29), (19, 24), (19, 25), (20, 21), (20, 22), (20, 26), (20, 27), (20, 28), (21, 27), (21, 29), (22, 23), (22, 26), (23, 24), (23, 30), (24, 25), (24, 30), (27, 28), (27, 29)]⟩
def events : List Event := [
  ⟨[], 0, [2, 44], [[1, 2, 44]]⟩,
  ⟨[], 1, [43, 65], [[43, 44, 65]]⟩,
  ⟨[], 1, [50, 51], [[50, 51, 65]]⟩,
  ⟨[(0, 3)], 1, [3, 68], [[2, 3, 68]]⟩,
  ⟨[(0, 3)], 2, [52, 70], [[51, 52, 67], [67, 68, 70]]⟩,
  ⟨[(2, 4)], 1, [48, 59], [[48, 50, 59]]⟩,
  ⟨[], 1, [60, 66], [[59, 60, 66]]⟩,
  ⟨[(5, 6)], 1, [38, 39], [[38, 39, 60]]⟩,
  ⟨[(4, 7)], 1, [49, 58], [[48, 49, 58]]⟩,
  ⟨[], 1, [61, 63], [[58, 61, 63]]⟩,
  ⟨[(6, 9)], 2, [40, 71], [[61, 62, 71], [38, 40, 62]]⟩,
  ⟨[(1, 8), (5, 9)], 2, [45], [[43, 45, 66]]⟩,
  ⟨[(7, 8)], 1, [46, 54], [[46, 49, 54]]⟩,
  ⟨[(6, 8)], 2, [55, 72], [[54, 55, 64], [63, 64, 72]]⟩,
  ⟨[(3, 8), (6, 9)], 2, [53, 56], [[46, 47, 53], [47, 52, 56]]⟩,
  ⟨[(2, 9)], 1, [7, 9], [[7, 9, 70]]⟩,
  ⟨[(0, 9)], 2, [0, 4], [[0, 3, 5], [4, 5, 9]]⟩,
  ⟨[(0, 9), (2, 10)], 2, [8, 57], [[7, 8, 69], [56, 57, 69]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [37, 41], [[37, 39, 42], [41, 42, 45]]⟩,
  ⟨[(1, 10)], 1, [35, 36], [[35, 36, 40]]⟩,
  ⟨[(5, 10)], 2, [32, 33], [[33, 34, 71], [32, 34, 36]]⟩,
  ⟨[], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(6, 11)], 2, [27, 29], [[27, 28, 31], [28, 29, 72]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(3, 12)], 2, [22, 23], [[22, 24, 26], [23, 24, 55]]⟩,
  ⟨[(7, 13)], 1, [13, 14], [[13, 14, 57]]⟩,
  ⟨[(4, 13)], 2, [6, 10], [[6, 8, 11], [10, 11, 14]]⟩,
  ⟨[(8, 14)], 1, [18, 19], [[18, 19, 53]]⟩,
  ⟨[(4, 14)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(4, 14), (7, 15)], 2, [17, 20], [[20, 21, 23], [17, 18, 21]]⟩,
  ⟨[(1, 2), (2, 13), (3, 8), (5, 7), (6, 14), (7, 15), (8, 12), (9, 12), (10, 11), (11, 14), (12, 14), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[70368744477777, 300113, 9297, 314779538513, 633318697899089, 11172456862801, 4, 145, 273, 589657445457, 307401809, 18426795089, 17994833, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], [], [], [], [21], [], [], [], [21, 22], [], [5], [], [], [5, 6], [], [3], [], [], [2, 3], [], [1], [], [0, 1], [], [], [8], [], [], [8, 10], [], [11], [], [11, 13], [], [], [15], [], [], [], [15, 16], [], [17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [17, 18], [], [2, 3, 4, 24], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 30, 31, 32, 33], [], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], [2, 3, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 37, 38, 39], [2, 3, 4, 5, 6, 7, 19, 20, 24, 25], [2, 3, 4], [28], [0, 1, 9], [5, 6, 7, 19, 20], [5, 6, 7], [0, 1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 30, 31, 32], [17, 18, 29, 34, 35], [34], [11, 13, 14, 15, 16, 30, 31], [15, 16, 31], [0, 1, 8, 9, 10, 12, 26, 27, 28], [0, 1, 9, 26, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [17, 18, 29], [21, 22, 23, 38, 39], [39], [19], [21, 22, 23], [11, 13, 14], [8, 10, 12]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5052


open D5052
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
theorem step8 : checkChunk gs net (validMask gs) 3 x5 = true := by decide +kernel
theorem v8 : Verified gs net init 8 (validMask gs) :=
  chunk_verified (n:=3) good perm v5 step8
theorem result : Certified patch 8 := DFlat.Cache.certify LocalDB.valid program_ok routing v8
#print axioms result
end Bench.D5052
end
