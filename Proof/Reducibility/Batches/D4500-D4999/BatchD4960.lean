import Routes17
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires17 Routes17
namespace Bench.D4960
namespace D4960
noncomputable def patch : Patch := ⟨17, 13, [(0, 1), (0, 16), (0, 26), (1, 2), (1, 26), (1, 27), (2, 3), (2, 27), (3, 4), (3, 23), (3, 27), (4, 5), (4, 23), (4, 24), (5, 6), (5, 24), (5, 28), (6, 7), (6, 28), (7, 8), (7, 21), (7, 28), (8, 9), (8, 21), (9, 10), (9, 17), (9, 21), (9, 22), (10, 11), (10, 22), (11, 12), (11, 22), (11, 29), (12, 13), (12, 29), (13, 14), (13, 25), (13, 29), (14, 15), (14, 18), (14, 25), (15, 16), (15, 17), (15, 18), (15, 19), (16, 19), (16, 26), (17, 18), (17, 19), (17, 20), (17, 21), (17, 22), (18, 22), (18, 25), (19, 20), (19, 23), (19, 26), (19, 27), (20, 21), (20, 23), (20, 24), (21, 24), (21, 28), (22, 25), (22, 29), (23, 24), (23, 27), (24, 28), (25, 29), (26, 27)]⟩
def events : List Event := [
  ⟨[], 0, [47, 51, 52], [[47, 51, 52]]⟩,
  ⟨[(0, 2)], 1, [42, 43], [[42, 43, 47]]⟩,
  ⟨[(0, 3)], 1, [53, 63], [[52, 53, 63]]⟩,
  ⟨[(0, 4)], 2, [38, 40], [[39, 40, 53], [38, 39, 43]]⟩,
  ⟨[], 0, [58, 60, 61], [[58, 60, 61]]⟩,
  ⟨[(5, 7)], 1, [49, 50], [[49, 50, 58]]⟩,
  ⟨[(7, 8)], 1, [48, 54], [[48, 49, 54]]⟩,
  ⟨[(6, 8)], 2, [55, 65], [[54, 55, 59], [59, 60, 65]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [44], [[42, 44, 48]]⟩,
  ⟨[(2, 8)], 1, [57, 66], [[55, 57, 66]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 66]]⟩,
  ⟨[(6, 10)], 2, [8, 13], [[8, 9, 12], [12, 13, 65]]⟩,
  ⟨[(8, 10)], 1, [56, 69], [[56, 57, 69]]⟩,
  ⟨[(2, 11)], 2, [41, 46], [[41, 44, 45], [45, 46, 56]]⟩,
  ⟨[(1, 10), (7, 11)], 2, [26, 27], [[25, 27, 51], [25, 26, 50]]⟩,
  ⟨[(7, 11)], 1, [2], [[1, 2, 46]]⟩,
  ⟨[(2, 10)], 2, [0, 5], [[0, 2, 4], [4, 5, 69]]⟩,
  ⟨[(5, 11)], 1, [62, 67], [[61, 62, 67]]⟩,
  ⟨[(8, 11)], 2, [11, 16], [[11, 13, 15], [15, 16, 67]]⟩,
  ⟨[], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(8, 12)], 2, [17, 20], [[20, 21, 62], [17, 18, 21]]⟩,
  ⟨[(2, 12)], 2, [19, 22], [[19, 20, 23], [22, 23, 26]]⟩,
  ⟨[(5, 12), (6, 13)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(0, 13)], 1, [64, 68], [[63, 64, 68]]⟩,
  ⟨[(4, 13)], 2, [35, 37], [[36, 37, 68], [35, 36, 40]]⟩,
  ⟨[(7, 14)], 1, [24, 29], [[24, 27, 29]]⟩,
  ⟨[(4, 14)], 2, [28, 32], [[28, 29, 31], [31, 32, 64]]⟩,
  ⟨[(7, 14)], 2, [30, 33], [[33, 34, 37], [30, 32, 34]]⟩,
  ⟨[(0, 10), (1, 12), (2, 10), (3, 9), (4, 11), (5, 8), (6, 10), (7, 8), (8, 10), (9, 11), (11, 14), (12, 15)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[38422857, 594069309769, 17911377447241, 562949991844169, 1198409, 139086153, 585, 8521, 78673234249, 4, 33, 67913, 4585048393],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [], [], [18], [], [], [8], [], [], [8, 9], [], [26], [], [], [15], [], [], [14], [], [], [13, 14], [], [10], [], [], [10, 11], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 21, 36, 37, 38, 39, 40], [37], [], [23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 21, 36, 38, 40], [0, 1, 2, 3, 4, 5, 6, 7, 21, 30, 36, 37, 38, 39, 40], [], [10, 11, 22], [21], [0, 1, 2, 3, 4, 5, 6, 7, 36, 38], [6, 36], [0, 1, 2, 3, 4, 5, 6, 7, 21, 30, 33, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [10, 11, 22, 34], [10, 11, 12, 13, 14, 15, 16, 17, 22, 26, 27, 32, 34, 35], [10, 11, 12, 13, 14, 15, 16, 17, 22, 34, 35], [12, 13, 14, 15, 16, 17], [12, 13, 14], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [26, 27], [8, 9, 28], [15, 16], [0, 1, 5], [18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4960


open D4960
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
end Bench.D4960
end
