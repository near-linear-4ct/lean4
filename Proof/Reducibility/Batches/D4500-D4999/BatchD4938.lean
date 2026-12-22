import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4938
namespace D4938
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 27), (1, 2), (1, 22), (1, 23), (1, 27), (2, 3), (2, 22), (2, 25), (3, 4), (3, 25), (4, 5), (4, 21), (4, 25), (5, 6), (5, 21), (6, 7), (6, 20), (6, 21), (7, 8), (7, 20), (8, 9), (8, 20), (8, 24), (9, 10), (9, 24), (10, 11), (10, 19), (10, 24), (11, 12), (11, 17), (11, 18), (11, 19), (12, 13), (12, 18), (12, 26), (13, 14), (13, 26), (14, 15), (14, 26), (14, 28), (15, 16), (15, 28), (16, 27), (16, 28), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (18, 26), (19, 20), (19, 24), (20, 21), (20, 24), (21, 22), (21, 25), (22, 23), (22, 25), (23, 26), (23, 27), (23, 28), (26, 28), (27, 28)]⟩
def events : List Event := [
  ⟨[], 0, [30, 32, 35], [[30, 32, 35]]⟩,
  ⟨[(1, 2)], 1, [31, 46], [[31, 32, 46]]⟩,
  ⟨[], 1, [51, 52], [[46, 51, 52]]⟩,
  ⟨[(1, 3)], 2, [36, 62], [[35, 36, 53], [52, 53, 62]]⟩,
  ⟨[], 1, [64, 65], [[62, 64, 65]]⟩,
  ⟨[(4, 5)], 1, [63, 66], [[63, 64, 66]]⟩,
  ⟨[], 1, [44, 45], [[44, 45, 66]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 44]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[0, 2, 6], [5, 6, 63]]⟩,
  ⟨[(1, 6)], 2, [4, 50], [[50, 51, 60], [4, 5, 60]]⟩,
  ⟨[(3, 7)], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(4, 7)], 2, [37, 41], [[37, 38, 40], [40, 41, 65]]⟩,
  ⟨[(6, 8)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [9, 61], [[8, 9, 61]]⟩,
  ⟨[(3, 9)], 2, [49, 59], [[49, 50, 58], [58, 59, 61]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [39, 42], [[39, 41, 43], [42, 43, 45]]⟩,
  ⟨[(5, 10)], 1, [48, 56], [[48, 49, 56]]⟩,
  ⟨[(2, 11)], 2, [33, 54], [[47, 48, 54], [31, 33, 47]]⟩,
  ⟨[], 1, [55, 57], [[54, 55, 57]]⟩,
  ⟨[(11, 12)], 1, [28, 29], [[28, 29, 55]]⟩,
  ⟨[], 1, [25, 26], [[25, 26, 29]]⟩,
  ⟨[(11, 13)], 2, [22, 23], [[23, 24, 57], [22, 24, 26]]⟩,
  ⟨[(10, 13), (12, 14)], 2, [27], [[27, 28, 33]]⟩,
  ⟨[(12, 13)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(2, 13)], 2, [17, 19], [[18, 19, 56], [17, 18, 21]]⟩,
  ⟨[(6, 14)], 1, [13, 14], [[13, 14, 59]]⟩,
  ⟨[(3, 14)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(3, 14), (6, 15)], 2, [12, 15], [[12, 13, 16], [15, 16, 19]]⟩,
  ⟨[(0, 1), (1, 8), (2, 3), (3, 6), (4, 14), (5, 15), (6, 13), (7, 13), (8, 10), (9, 11), (10, 12), (11, 12), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2320667785, 4468151433, 307401865, 300169, 9353, 17, 33, 17994889, 521, 69966402697, 4, 2354889004169],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [], [28], [], [22], [], [], [3], [], [], [2, 3], [], [0], [], [], [0, 1], [], [6], [], [6, 7], [], [], [10], [], [], [10, 11], [], [], [], [8], [], [38], [], [], [25], [], [23, 25], [], [], [17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38], [17, 18], [37], [8, 15], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 27, 36, 37], [34, 38], [6, 7, 9, 10, 11, 12, 13], [10, 11, 12], [0, 1, 5], [6, 7, 9], [2, 3, 4, 20, 21, 22], [2, 3, 4], [27], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 26, 27, 34, 35, 36, 37, 38], [28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 34, 35, 36, 37, 38], [23, 24, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4938


open D4938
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
def x14 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x11)))))
theorem step14 : checkChunk gs net x14 3 x11 = true := by decide +kernel
theorem v14 : Verified gs net init 14 x14 :=
  chunk_verified (n:=3) good perm v11 step14
def x17 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x14)))))
theorem step17 : checkChunk gs net x17 3 x14 = true := by decide +kernel
theorem v17 : Verified gs net init 17 x17 :=
  chunk_verified (n:=3) good perm v14 step17
theorem step18 : checkChunk gs net (validMask gs) 1 x17 = true := by decide +kernel
theorem v18 : Verified gs net init 18 (validMask gs) :=
  chunk_verified (n:=1) good perm v17 step18
theorem result : Certified patch 18 := DFlat.Cache.certify LocalDB.valid program_ok routing v18
#print axioms result
end Bench.D4938
end
