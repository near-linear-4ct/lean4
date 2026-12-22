import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D5457
namespace D5457
noncomputable def patch : Patch := ⟨17, 12, [(0, 1), (0, 16), (0, 26), (0, 27), (1, 2), (1, 26), (2, 3), (2, 26), (2, 28), (3, 4), (3, 25), (3, 28), (4, 5), (4, 25), (5, 6), (5, 17), (5, 18), (5, 25), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 20), (12, 22), (13, 14), (13, 17), (13, 20), (13, 24), (14, 15), (14, 24), (15, 16), (15, 24), (15, 27), (16, 27), (17, 18), (17, 19), (17, 20), (17, 23), (17, 24), (17, 25), (18, 19), (19, 20), (19, 21), (20, 21), (20, 22), (21, 22), (23, 24), (23, 25), (23, 26), (23, 27), (23, 28), (24, 27), (25, 28), (26, 27), (26, 28)]⟩
def events : List Event := [
  ⟨[], 0, [60, 62, 66], [[60, 62, 66]]⟩,
  ⟨[(1, 2)], 1, [59, 64], [[59, 62, 64]]⟩,
  ⟨[(1, 3)], 1, [7, 8], [[7, 8, 66]]⟩,
  ⟨[(1, 3)], 2, [6, 10], [[10, 11, 64], [6, 8, 11]]⟩,
  ⟨[(0, 4)], 1, [61, 65], [[60, 61, 65]]⟩,
  ⟨[(4, 5)], 1, [58, 63], [[58, 61, 63]]⟩,
  ⟨[(2, 6)], 2, [50, 51], [[49, 51, 59], [49, 50, 58]]⟩,
  ⟨[(4, 6)], 1, [2, 3], [[2, 3, 65]]⟩,
  ⟨[], 1, [45], [[1, 3, 45]]⟩,
  ⟨[(2, 6)], 2, [42, 43], [[42, 44, 45], [43, 44, 63]]⟩,
  ⟨[(4, 7)], 1, [15, 17], [[15, 17, 51]]⟩,
  ⟨[(7, 8)], 1, [16, 46], [[15, 16, 46]]⟩,
  ⟨[], 1, [47, 52], [[46, 47, 52]]⟩,
  ⟨[], 1, [21, 22], [[21, 22, 52]]⟩,
  ⟨[(8, 11)], 2, [14, 18], [[14, 16, 19], [18, 19, 21]]⟩,
  ⟨[(1, 10), (2, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(0, 10), (7, 11)], 2, [9, 12], [[12, 13, 17], [9, 10, 13]]⟩,
  ⟨[(5, 11)], 1, [37, 39], [[37, 39, 50]]⟩,
  ⟨[(4, 11)], 2, [36, 40], [[36, 39, 41], [40, 41, 43]]⟩,
  ⟨[(4, 11), (9, 12)], 2, [38, 53], [[47, 48, 53], [37, 38, 48]]⟩,
  ⟨[(11, 12)], 1, [33, 34], [[33, 34, 38]]⟩,
  ⟨[], 1, [35, 56], [[34, 35, 56]]⟩,
  ⟨[(11, 13)], 2, [54, 57], [[55, 56, 57], [53, 54, 55]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 57]]⟩,
  ⟨[(11, 14)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(8, 14), (13, 15)], 2, [20, 25], [[24, 25, 54], [20, 22, 24]]⟩,
  ⟨[(11, 14)], 2, [23, 26], [[23, 25, 27], [26, 27, 29]]⟩,
  ⟨[(1, 7), (2, 3), (3, 10), (4, 5), (5, 7), (6, 10), (7, 11), (8, 14), (9, 15), (10, 14), (11, 13), (14, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[37457, 70225, 4477521, 19672617553, 34886225, 1150571089, 562949953458769, 560838496849, 1105, 4, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [], [], [], [18], [], [18, 19], [], [], [], [35], [], [17], [], [], [], [16, 17], [], [20], [], [20, 21], [], [], [3], [], [], [0], [], [0, 1], [], [], [4], [], [], [4, 5], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24], [10], [], [], [13], [], [13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [24], [20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 20, 21, 22, 23, 24], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 22, 23, 24], [16, 17, 25], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [2, 3], [0, 1, 4, 5, 6, 7, 9], [4, 5, 9], [0, 1, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 21, 22, 23, 24, 31], [16, 17, 25, 30], [16, 17, 18, 19, 25, 30, 34, 35, 36, 37, 38], [16, 17, 18, 19, 25, 29, 30, 33, 34, 35, 36, 37, 38], [16, 17, 25, 30, 34, 35, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38], [34, 35], [29], [18, 19, 36]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5457


open D5457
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
theorem step14 : checkChunk gs net (validMask gs) 3 x11 = true := by decide +kernel
theorem v14 : Verified gs net init 14 (validMask gs) :=
  chunk_verified (n:=3) good perm v11 step14
theorem result : Certified patch 14 := DFlat.Cache.certify LocalDB.valid program_ok routing v14
#print axioms result
end Bench.D5457
end
