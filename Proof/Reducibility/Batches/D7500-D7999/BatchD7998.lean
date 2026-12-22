import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D7998
namespace D7998
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 17), (0, 24), (1, 2), (1, 17), (1, 29), (2, 3), (2, 29), (3, 4), (3, 26), (3, 29), (4, 5), (4, 26), (4, 27), (5, 6), (5, 27), (6, 7), (6, 27), (6, 28), (7, 8), (7, 28), (8, 9), (8, 18), (8, 20), (8, 28), (9, 10), (9, 20), (9, 22), (10, 11), (10, 22), (11, 12), (11, 21), (11, 22), (12, 13), (12, 21), (12, 23), (13, 14), (13, 23), (14, 15), (14, 23), (14, 25), (15, 16), (15, 25), (16, 24), (16, 25), (17, 18), (17, 19), (17, 21), (17, 23), (17, 24), (17, 26), (17, 29), (18, 19), (18, 20), (18, 26), (18, 27), (18, 28), (19, 20), (19, 21), (19, 22), (20, 22), (21, 22), (21, 23), (23, 24), (23, 25), (24, 25), (26, 27), (26, 29), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [10, 11, 68], [[10, 11, 68]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 68]]⟩,
  ⟨[(1, 3)], 1, [7, 8], [[7, 8, 11]]⟩,
  ⟨[(1, 3)], 2, [4, 5], [[4, 6, 8], [5, 6, 52]]⟩,
  ⟨[(2, 4)], 1, [46, 55], [[46, 51, 55]]⟩,
  ⟨[], 1, [56, 67], [[55, 56, 67]]⟩,
  ⟨[(0, 5)], 2, [9, 14], [[9, 10, 13], [13, 14, 67]]⟩,
  ⟨[(4, 6)], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [54, 58], [[53, 54, 58]]⟩,
  ⟨[(7, 8)], 1, [23, 24], [[23, 24, 54]]⟩,
  ⟨[(0, 9)], 2, [25, 69], [[56, 57, 69], [23, 25, 57]]⟩,
  ⟨[(6, 9)], 1, [48, 59], [[47, 48, 59]]⟩,
  ⟨[(7, 9)], 2, [61, 62], [[59, 60, 62], [58, 60, 61]]⟩,
  ⟨[(7, 10)], 1, [49, 63], [[48, 49, 63]]⟩,
  ⟨[(2, 11)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[(10, 11)], 2, [3, 64], [[2, 3, 50], [49, 50, 64]]⟩,
  ⟨[(7, 12)], 1, [32, 33], [[32, 33, 62]]⟩,
  ⟨[(2, 13)], 2, [31, 36], [[31, 32, 35], [35, 36, 63]]⟩,
  ⟨[(0, 12), (9, 13)], 2, [22, 28], [[27, 28, 61], [22, 24, 27]]⟩,
  ⟨[(11, 13)], 1, [44], [[1, 3, 44]]⟩,
  ⟨[(7, 12)], 2, [45, 65], [[64, 65, 66], [44, 45, 66]]⟩,
  ⟨[(2, 12), (11, 13)], 2, [26, 29], [[26, 28, 30], [29, 30, 33]]⟩,
  ⟨[(4, 13)], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(6, 13)], 2, [15, 19], [[15, 16, 18], [18, 19, 69]]⟩,
  ⟨[(8, 13)], 2, [17, 20], [[17, 19, 21], [20, 21, 25]]⟩,
  ⟨[(9, 14)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(11, 14)], 2, [37, 41], [[37, 38, 40], [40, 41, 65]]⟩,
  ⟨[(2, 14)], 2, [39, 42], [[42, 43, 45], [39, 41, 43]]⟩,
  ⟨[(0, 10), (1, 3), (2, 3), (3, 5), (4, 6), (5, 8), (6, 13), (7, 9), (8, 9), (9, 12), (10, 13), (11, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 9605777, 140737488355332, 17994385, 4904358545, 273846929, 71476351633, 8, 2356398953105, 1169, 17041, 561809, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [22], [], [], [36], [], [], [36, 38], [], [32], [], [], [9], [], [7, 9], [], [], [5], [], [], [], [5, 6], [], [16], [], [], [10], [], [], [10, 11], [], [17], [], [], [4], [], [2, 4], [], [], [1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1], [5, 6, 7, 8, 9, 22, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [20], [22, 36, 37, 38, 39, 40], [22, 37], [5, 6, 7, 8, 9, 22, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [29], [5, 6, 7, 8, 9, 27, 28, 32, 33, 34], [5, 6, 7, 8, 9, 27, 28], [5, 6, 28], [5, 6, 7, 8, 9, 22, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [5, 6, 7, 8, 9, 10, 11, 15, 16, 19, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [5, 6, 7, 8, 9, 15, 16, 22, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [15, 16], [10, 11, 19], [17, 18], [5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [32, 33], [36, 38, 40], [7, 8, 9]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D7998


open D7998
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
end Bench.D7998
end
