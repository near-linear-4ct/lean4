import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D6322
namespace D6322
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 28), (0, 29), (1, 2), (1, 29), (2, 3), (2, 22), (2, 29), (3, 4), (3, 21), (3, 22), (4, 5), (4, 21), (5, 6), (5, 19), (5, 21), (6, 7), (6, 19), (6, 20), (7, 8), (7, 20), (8, 9), (8, 20), (8, 25), (9, 10), (9, 25), (9, 27), (10, 11), (10, 27), (11, 12), (11, 26), (11, 27), (12, 13), (12, 26), (13, 14), (13, 17), (13, 18), (13, 26), (14, 15), (14, 17), (14, 24), (15, 16), (15, 24), (15, 28), (16, 28), (17, 18), (17, 19), (17, 21), (17, 22), (17, 23), (17, 24), (18, 19), (18, 20), (18, 25), (18, 26), (18, 27), (19, 20), (19, 21), (20, 25), (21, 22), (22, 23), (22, 29), (23, 24), (23, 28), (23, 29), (24, 28), (25, 27), (26, 27), (28, 29)]⟩
def events : List Event := [
  ⟨[], 0, [49, 50, 61], [[49, 50, 61]]⟩,
  ⟨[], 1, [62, 65], [[61, 62, 65]]⟩,
  ⟨[], 1, [64, 69], [[64, 65, 69]]⟩,
  ⟨[(1, 4)], 2, [51, 66], [[63, 64, 66], [50, 51, 63]]⟩,
  ⟨[(1, 4)], 1, [2, 3], [[2, 3, 69]]⟩,
  ⟨[(4, 5)], 1, [45], [[1, 2, 45]]⟩,
  ⟨[(1, 4)], 2, [42, 43], [[43, 44, 66], [42, 44, 45]]⟩,
  ⟨[(0, 5)], 1, [48, 60], [[48, 49, 60]]⟩,
  ⟨[(5, 6)], 1, [47, 58], [[47, 48, 58]]⟩,
  ⟨[(6, 7)], 1, [46, 52], [[46, 47, 52]]⟩,
  ⟨[(7, 8)], 1, [36, 37], [[36, 37, 46]]⟩,
  ⟨[(3, 9)], 2, [35, 41], [[35, 36, 40], [40, 41, 51]]⟩,
  ⟨[(3, 9)], 1, [38, 55], [[37, 38, 55]]⟩,
  ⟨[], 1, [56, 68], [[55, 56, 68]]⟩,
  ⟨[(7, 11)], 1, [53, 57], [[52, 53, 57]]⟩,
  ⟨[(10, 12)], 2, [59, 67], [[53, 54, 59], [54, 56, 67]]⟩,
  ⟨[(2, 12)], 1, [7, 8], [[7, 8, 62]]⟩,
  ⟨[(1, 12)], 2, [0, 4], [[4, 5, 8], [0, 3, 5]]⟩,
  ⟨[(0, 12), (3, 13)], 2, [39], [[39, 41, 43]]⟩,
  ⟨[(1, 11), (5, 12)], 2, [6, 10], [[10, 11, 60], [6, 7, 11]]⟩,
  ⟨[(1, 12)], 1, [23, 24], [[23, 24, 59]]⟩,
  ⟨[(2, 12)], 2, [22, 27], [[22, 24, 26], [26, 27, 67]]⟩,
  ⟨[(6, 13)], 1, [15, 16], [[15, 16, 58]]⟩,
  ⟨[(1, 13)], 2, [9, 12], [[12, 13, 16], [9, 10, 13]]⟩,
  ⟨[(1, 13), (10, 14)], 2, [14, 19], [[18, 19, 57], [14, 15, 18]]⟩,
  ⟨[(2, 13)], 2, [17, 20], [[20, 21, 23], [17, 19, 21]]⟩,
  ⟨[(7, 14)], 1, [31, 32], [[31, 32, 68]]⟩,
  ⟨[(6, 14)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(6, 14), (9, 15)], 2, [30, 33], [[30, 31, 34], [33, 34, 38]]⟩,
  ⟨[(1, 3), (2, 11), (4, 10), (5, 11), (6, 13), (8, 12), (9, 13), (10, 13), (11, 14), (12, 15), (13, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[78690538065, 147410014801, 37457, 545361, 1105, 145, 1125978597380689, 2243354055249, 17977937, 2454868561, 139612753, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [19], [], [], [18, 19], [], [], [16], [], [10], [], [], [9, 10], [], [8], [], [], [6], [], [5, 6], [], [], [12], [], [], [2], [], [], [2, 3], [], [0], [], [], [], [0, 1], [], [26], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 21, 22, 23, 24, 25, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 28, 29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 28, 29, 30, 31], [], [26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 21, 22, 23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 21, 22, 24, 25], [0, 1, 2, 3, 4, 12, 13, 22, 24, 25], [0, 1, 25], [0, 1, 2, 3, 4, 24, 25], [7, 8], [9, 10, 11], [5, 6, 14], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23, 24, 25, 28, 29, 30, 31, 40], [18, 19, 20], [26, 27, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 35, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40], [12, 13], [2, 3, 4], [35]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6322


open D6322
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
end Bench.D6322
end
