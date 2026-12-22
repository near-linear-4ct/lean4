import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4962
namespace D4962
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 22), (1, 25), (1, 26), (2, 3), (2, 25), (3, 4), (3, 25), (3, 28), (4, 5), (4, 28), (5, 6), (5, 21), (5, 28), (6, 7), (6, 20), (6, 21), (7, 8), (7, 20), (7, 27), (8, 9), (8, 27), (9, 10), (9, 24), (9, 27), (10, 11), (10, 19), (10, 24), (11, 12), (11, 17), (11, 18), (11, 19), (12, 13), (12, 18), (13, 14), (13, 18), (13, 23), (14, 15), (14, 23), (14, 29), (15, 16), (15, 29), (16, 26), (16, 29), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (17, 23), (18, 23), (19, 20), (19, 24), (20, 21), (20, 24), (20, 27), (21, 22), (21, 25), (21, 28), (22, 23), (22, 25), (22, 26), (23, 26), (23, 29), (24, 27), (25, 28), (26, 29)]⟩
def events : List Event := [
  ⟨[], 0, [2, 45], [[1, 2, 45]]⟩,
  ⟨[], 1, [46, 69], [[45, 46, 69]]⟩,
  ⟨[], 1, [65, 66], [[65, 66, 69]]⟩,
  ⟨[(0, 3)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[(2, 3)], 2, [4, 62], [[4, 6, 64], [62, 64, 65]]⟩,
  ⟨[], 1, [51, 52], [[51, 52, 62]]⟩,
  ⟨[(3, 5)], 1, [5, 63], [[4, 5, 63]]⟩,
  ⟨[(4, 5)], 2, [50, 60], [[59, 60, 63], [50, 51, 59]]⟩,
  ⟨[(0, 6)], 1, [41, 42], [[41, 42, 66]]⟩,
  ⟨[(1, 6)], 2, [40, 43], [[43, 44, 46], [40, 42, 44]]⟩,
  ⟨[(5, 7)], 1, [49, 56], [[49, 50, 56]]⟩,
  ⟨[(7, 8)], 1, [48, 54], [[48, 49, 54]]⟩,
  ⟨[(8, 9)], 1, [32, 34], [[32, 34, 48]]⟩,
  ⟨[(8, 10)], 1, [55, 57], [[54, 55, 57]]⟩,
  ⟨[(8, 11)], 2, [28, 30], [[29, 30, 55], [28, 29, 34]]⟩,
  ⟨[(8, 11)], 1, [58, 67], [[57, 58, 67]]⟩,
  ⟨[(8, 11)], 2, [25, 27], [[26, 27, 67], [25, 26, 30]]⟩,
  ⟨[(8, 12)], 1, [21, 22], [[21, 22, 58]]⟩,
  ⟨[(7, 13)], 2, [17, 19], [[17, 18, 21], [18, 19, 56]]⟩,
  ⟨[(3, 12), (9, 13)], 2, [33, 53], [[47, 52, 53], [32, 33, 47]]⟩,
  ⟨[(1, 12)], 2, [37, 38], [[38, 39, 53], [37, 39, 41]]⟩,
  ⟨[(0, 13)], 1, [61, 68], [[60, 61, 68]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 68]]⟩,
  ⟨[(4, 15)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(0, 14), (1, 15)], 2, [31, 35], [[35, 36, 38], [31, 33, 36]]⟩,
  ⟨[(9, 14), (13, 15)], 2, [14, 16], [[14, 15, 19], [15, 16, 61]]⟩,
  ⟨[(7, 14), (8, 15)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(4, 14), (8, 15)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 2), (1, 2), (3, 14), (4, 15), (5, 7), (6, 14), (7, 15), (9, 11), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4606546569, 8901513865, 580014729, 283273, 37513, 17, 586574615177, 76698249, 33, 4, 4346505, 2185, 4572304265865],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [], [], [37], [], [9], [], [8, 9], [], [], [0], [], [], [0, 1], [], [], [4], [], [16], [], [], [3], [], [], [2, 3], [], [], [20], [], [], [], [23], [], [7], [], [6, 7], [], [], [13], [], [], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], [28, 29], [15], [23, 25], [2, 3, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26], [2, 3, 4, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33], [6, 7, 12, 14, 15], [6, 7, 12], [2, 3, 16, 18, 19, 20, 21, 22, 24], [20, 22], [4, 17], [2, 3, 16, 18, 19, 21], [16, 18], [0, 1, 5, 8, 9, 10, 11, 31, 33], [0, 1, 5, 8, 9, 10, 11], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34], [33], [35, 37], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33, 34, 35, 36, 37], [13, 30], [2, 3, 19], [8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4962


open D4962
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
theorem step12 : checkChunk gs net (validMask gs) 1 x11 = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=1) good perm v11 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D4962
end
