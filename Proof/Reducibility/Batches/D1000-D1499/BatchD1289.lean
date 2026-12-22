import Routes16
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D1289
namespace D1289
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (1, 2), (1, 24), (1, 25), (2, 3), (2, 25), (3, 4), (3, 17), (3, 25), (4, 5), (4, 17), (5, 6), (5, 17), (5, 18), (5, 22), (6, 7), (6, 18), (7, 8), (7, 18), (7, 19), (8, 9), (8, 19), (9, 10), (9, 19), (9, 20), (10, 11), (10, 20), (10, 23), (11, 12), (11, 21), (11, 22), (11, 23), (12, 13), (12, 21), (13, 14), (13, 21), (13, 26), (14, 15), (14, 26), (15, 16), (15, 24), (15, 26), (16, 17), (16, 21), (16, 22), (16, 24), (16, 25), (16, 26), (17, 22), (17, 25), (18, 19), (18, 20), (18, 22), (18, 23), (19, 20), (20, 23), (21, 22), (21, 26), (22, 23), (24, 25)]⟩
def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[], 1, [41, 47], [[41, 42, 47]]⟩,
  ⟨[], 1, [48, 61], [[47, 48, 61]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[0, 2, 4], [4, 5, 61]]⟩,
  ⟨[(0, 3)], 1, [44, 51], [[44, 48, 51]]⟩,
  ⟨[(3, 4)], 1, [46, 50], [[44, 46, 50]]⟩,
  ⟨[(4, 5)], 1, [45, 58], [[45, 46, 58]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 58]]⟩,
  ⟨[], 1, [33, 60], [[32, 33, 60]]⟩,
  ⟨[(7, 8)], 1, [27, 29], [[27, 29, 33]]⟩,
  ⟨[(7, 9)], 1, [54, 55], [[54, 55, 60]]⟩,
  ⟨[(7, 9)], 2, [28, 53], [[28, 29, 57], [53, 55, 57]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [14, 15], [[14, 16, 50], [15, 16, 54]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [43, 59], [[45, 49, 59], [41, 43, 49]]⟩,
  ⟨[(7, 10)], 1, [52, 56], [[52, 53, 56]]⟩,
  ⟨[(4, 10)], 2, [24, 25], [[25, 26, 56], [24, 26, 28]]⟩,
  ⟨[(1, 11)], 1, [11, 12], [[11, 12, 14]]⟩,
  ⟨[(3, 11)], 2, [8, 10], [[8, 9, 12], [9, 10, 51]]⟩,
  ⟨[(0, 11)], 2, [3, 6], [[3, 5, 7], [6, 7, 10]]⟩,
  ⟨[(7, 12)], 1, [37, 38], [[37, 38, 59]]⟩,
  ⟨[(9, 12)], 2, [36, 39], [[36, 38, 40], [39, 40, 43]]⟩,
  ⟨[(1, 13)], 1, [22, 23], [[22, 23, 25]]⟩,
  ⟨[(4, 13)], 2, [19, 20], [[20, 21, 52], [19, 21, 23]]⟩,
  ⟨[(6, 13), (9, 14)], 2, [30, 34], [[30, 31, 35], [34, 35, 37]]⟩,
  ⟨[(5, 13), (9, 14)], 2, [13, 17], [[13, 15, 18], [17, 18, 20]]⟩,
  ⟨[(0, 2), (1, 11), (2, 7), (3, 7), (4, 7), (5, 13), (6, 14), (7, 14), (8, 14), (9, 10), (10, 14), (11, 13), (12, 14), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2835908012361, 585, 35145, 2238793, 71969097, 2303338825, 67913, 558508361, 4, 33, 293287373129],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [31], [], [], [10], [], [], [10, 11], [], [12], [], [12, 14], [], [], [], [0], [], [0, 1], [], [], [5], [], [5, 6], [], [], [16], [], [], [], [0, 1, 4, 5, 6, 15, 16, 17, 21, 22, 23, 24, 25, 26], [25], [], [2], [], [2, 3], [], [], [7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 7, 8, 9, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [7, 8, 19], [12, 14, 20], [10, 11, 13], [0, 1, 4], [0, 1, 4, 5, 6, 15, 17], [21], [0, 1, 4, 5, 6, 15, 16, 17, 22, 23], [5, 6, 15], [16, 22], [0, 1, 4, 5, 6, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27], [2, 3, 9], [0, 1, 4, 5, 6, 15, 16, 17, 21, 22, 23, 24], [31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1289


open D1289
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
def x13 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x6)))))))))
theorem step13 : checkChunk gs net x13 7 x6 = true := by decide +kernel
theorem v13 : Verified gs net init 13 x13 :=
  chunk_verified (n:=7) good perm v6 step13
def x20 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x13)))))))))
theorem step20 : checkChunk gs net x20 7 x13 = true := by decide +kernel
theorem v20 : Verified gs net init 20 x20 :=
  chunk_verified (n:=7) good perm v13 step20
theorem step22 : checkChunk gs net (validMask gs) 2 x20 = true := by decide +kernel
theorem v22 : Verified gs net init 22 (validMask gs) :=
  chunk_verified (n:=2) good perm v20 step22
theorem result : Certified patch 22 := DFlat.Cache.certify LocalDB.valid program_ok routing v22
#print axioms result
end Bench.D1289
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D3848
namespace D3848
noncomputable def patch : Patch := ⟨16, 10, [(0, 1), (0, 15), (0, 18), (0, 23), (1, 2), (1, 18), (2, 3), (2, 16), (2, 18), (2, 19), (3, 4), (3, 19), (4, 5), (4, 19), (4, 20), (5, 6), (5, 20), (6, 7), (6, 20), (6, 21), (7, 8), (7, 21), (8, 9), (8, 21), (8, 22), (9, 10), (9, 22), (10, 11), (10, 17), (10, 22), (10, 25), (11, 12), (11, 25), (12, 13), (12, 24), (12, 25), (13, 14), (13, 24), (14, 15), (14, 23), (14, 24), (15, 23), (16, 17), (16, 18), (16, 19), (16, 23), (16, 24), (16, 25), (17, 19), (17, 20), (17, 21), (17, 22), (17, 25), (18, 23), (19, 20), (20, 21), (21, 22), (23, 24), (24, 25)]⟩
def events : List Event := [
  ⟨[], 0, [46, 47, 58], [[46, 47, 58]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 58]]⟩,
  ⟨[(0, 3)], 1, [45, 57], [[45, 46, 57]]⟩,
  ⟨[(2, 4)], 1, [33, 37], [[33, 34, 37]]⟩,
  ⟨[(2, 4)], 2, [36, 39], [[39, 40, 57], [36, 37, 40]]⟩,
  ⟨[(3, 5)], 1, [43, 53], [[43, 45, 53]]⟩,
  ⟨[(1, 6)], 1, [42, 52], [[42, 47, 52]]⟩,
  ⟨[(6, 7)], 1, [44, 48], [[42, 44, 48]]⟩,
  ⟨[(5, 8)], 2, [8, 9], [[7, 8, 43], [7, 9, 44]]⟩,
  ⟨[(6, 8)], 1, [28, 30], [[28, 30, 52]]⟩,
  ⟨[(0, 8)], 2, [27, 31], [[27, 30, 32], [31, 32, 35]]⟩,
  ⟨[(1, 9)], 1, [2, 3], [[2, 3, 53]]⟩,
  ⟨[], 1, [41], [[1, 3, 41]]⟩,
  ⟨[(3, 9)], 2, [38], [[38, 39, 41]]⟩,
  ⟨[(5, 9)], 1, [49, 54], [[48, 49, 54]]⟩,
  ⟨[(0, 10)], 1, [29, 51], [[28, 29, 51]]⟩,
  ⟨[(9, 10)], 2, [55, 56], [[50, 51, 56], [49, 50, 55]]⟩,
  ⟨[(3, 10), (7, 11)], 2, [0, 4], [[4, 5, 8], [0, 2, 5]]⟩,
  ⟨[(0, 11)], 1, [13, 14], [[13, 14, 54]]⟩,
  ⟨[], 1, [12, 16], [[12, 14, 16]]⟩,
  ⟨[(3, 12)], 2, [15, 19], [[18, 19, 55], [15, 16, 18]]⟩,
  ⟨[(6, 12), (11, 13)], 2, [6, 10], [[6, 9, 11], [10, 11, 13]]⟩,
  ⟨[(7, 13)], 1, [23, 24], [[23, 24, 56]]⟩,
  ⟨[(11, 14)], 2, [17, 20], [[17, 19, 21], [20, 21, 23]]⟩,
  ⟨[(9, 13), (11, 14)], 2, [22, 25], [[25, 26, 29], [22, 24, 26]]⟩,
  ⟨[(0, 10), (1, 10), (2, 12), (3, 7), (4, 7), (5, 6), (6, 9), (7, 11), (8, 13), (9, 14), (10, 13), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[145, 307401809, 4, 529, 17489, 562257, 17994833, 8, 19500536913, 1112708177],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [], [], [], [12], [], [], [11, 12], [], [], [5], [], [5, 6], [], [], [9], [], [8, 9], [], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [], [], [20], [], [], [20, 21], [], [30], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [29, 30], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 24, 25], [11, 12, 23], [24], [11, 12, 19, 23, 27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 20, 21, 22, 24, 25, 26, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 22, 24, 25, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 13, 14, 15], [0, 1, 2, 3, 4, 13, 15], [0, 1, 15], [22], [19], [5, 6, 10], [7, 8, 9], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 32, 33], [20, 21, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D3848


open D3848
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
def x6 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net init))))))))
theorem step6 : checkChunk gs net x6 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 x6 :=
  chunk_verified (n:=6) good perm v0 step6
def x13 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x6)))))))))
theorem step13 : checkChunk gs net x13 7 x6 = true := by decide +kernel
theorem v13 : Verified gs net init 13 x13 :=
  chunk_verified (n:=7) good perm v6 step13
def x20 : Nat := expandRows gs (snapshot% (compressRows gs (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net (Probe.Feasible.step gs net x13)))))))))
theorem step20 : checkChunk gs net x20 7 x13 = true := by decide +kernel
theorem v20 : Verified gs net init 20 x20 :=
  chunk_verified (n:=7) good perm v13 step20
theorem step24 : checkChunk gs net (validMask gs) 4 x20 = true := by decide +kernel
theorem v24 : Verified gs net init 24 (validMask gs) :=
  chunk_verified (n:=4) good perm v20 step24
theorem result : Certified patch 24 := DFlat.Cache.certify LocalDB.valid program_ok routing v24
#print axioms result
end Bench.D3848
end
