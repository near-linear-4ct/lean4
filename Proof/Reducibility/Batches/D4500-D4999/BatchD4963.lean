import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4963
namespace D4963
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 25), (1, 2), (1, 21), (1, 25), (2, 3), (2, 20), (2, 21), (2, 28), (3, 4), (3, 28), (4, 5), (4, 27), (4, 28), (5, 6), (5, 27), (6, 7), (6, 24), (6, 27), (7, 8), (7, 19), (7, 24), (8, 9), (8, 17), (8, 18), (8, 19), (9, 10), (9, 18), (9, 26), (10, 11), (10, 26), (11, 12), (11, 23), (11, 26), (12, 13), (12, 23), (13, 14), (13, 22), (13, 23), (14, 15), (14, 22), (14, 29), (15, 16), (15, 29), (16, 25), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (18, 26), (19, 20), (19, 24), (20, 21), (20, 24), (20, 27), (20, 28), (21, 22), (21, 25), (22, 23), (22, 25), (22, 29), (23, 26), (24, 27), (25, 29), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [55, 56, 58], [[55, 56, 58]]⟩,
  ⟨[(1, 2)], 1, [21, 22], [[21, 22, 56]]⟩,
  ⟨[(2, 3)], 1, [20, 26], [[20, 21, 26]]⟩,
  ⟨[(0, 3)], 2, [24, 49], [[24, 26, 48], [48, 49, 55]]⟩,
  ⟨[(1, 4)], 1, [59, 67], [[58, 59, 67]]⟩,
  ⟨[(2, 4)], 2, [17, 19], [[18, 19, 67], [17, 18, 22]]⟩,
  ⟨[(2, 5)], 1, [60, 69], [[59, 60, 69]]⟩,
  ⟨[(1, 6)], 1, [50, 57], [[49, 50, 57]]⟩,
  ⟨[(5, 6)], 2, [8, 9], [[7, 8, 57], [7, 9, 60]]⟩,
  ⟨[(6, 7)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[], 1, [5, 62], [[4, 5, 62]]⟩,
  ⟨[(5, 8)], 2, [51, 64], [[61, 62, 64], [50, 51, 61]]⟩,
  ⟨[(1, 9)], 1, [13, 14], [[13, 14, 69]]⟩,
  ⟨[(6, 9)], 2, [6, 10], [[10, 11, 14], [6, 9, 11]]⟩,
  ⟨[(1, 10)], 1, [65, 68], [[64, 65, 68]]⟩,
  ⟨[], 1, [45, 46], [[45, 46, 68]]⟩,
  ⟨[(10, 12)], 1, [41, 42], [[41, 42, 65]]⟩,
  ⟨[(10, 12)], 2, [40, 43], [[40, 42, 44], [43, 44, 46]]⟩,
  ⟨[(3, 13)], 1, [25, 47], [[24, 25, 47]]⟩,
  ⟨[(8, 13)], 2, [53, 63], [[47, 52, 53], [51, 52, 63]]⟩,
  ⟨[(11, 14)], 1, [2], [[1, 2, 45]]⟩,
  ⟨[(5, 13)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(2, 12), (6, 13)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(5, 13)], 1, [54, 66], [[53, 54, 66]]⟩,
  ⟨[(8, 14)], 2, [23, 29], [[23, 25, 28], [28, 29, 54]]⟩,
  ⟨[(10, 13), (11, 14)], 2, [37, 39], [[37, 38, 41], [38, 39, 63]]⟩,
  ⟨[(11, 14)], 1, [27, 31], [[27, 29, 31]]⟩,
  ⟨[(8, 14)], 2, [30, 33], [[30, 31, 34], [33, 34, 66]]⟩,
  ⟨[(11, 14)], 2, [32, 35], [[35, 36, 39], [32, 33, 36]]⟩,
  ⟨[(0, 6), (1, 7), (2, 9), (3, 7), (4, 12), (6, 12), (7, 12), (8, 10), (9, 10), (10, 11), (11, 14), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17994825, 34772041, 2266185, 137, 17, 314750178377, 9807500361, 300105, 4, 546477129, 9289, 521, 4575357736009],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [12], [], [], [28], [], [], [23], [], [], [22, 23], [], [10], [], [], [10, 11], [], [], [34], [], [], [], [38], [], [7], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [5], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [17, 18], [16], [36, 38], [10, 11, 22, 23, 24, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], [10, 11, 22, 23, 24, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 15, 16], [2, 3, 4, 7, 8, 9, 14, 16], [2, 3, 4, 7, 8, 9], [7, 8], [10, 11, 22, 23, 24, 30, 32, 33, 34, 35, 39, 40], [34, 39], [28, 29], [10, 11, 22, 23, 24, 30, 32, 33, 35], [22, 23, 24, 30, 32], [30], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14, 15, 16, 22, 23, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [12, 27], [0, 1, 6], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [5, 19], [2, 3, 4], [10, 11, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [22, 23, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4963


open D4963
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
end Bench.D4963
end
