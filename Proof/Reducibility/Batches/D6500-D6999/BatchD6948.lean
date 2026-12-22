import Routes16
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6948
namespace D6948
noncomputable def patch : Patch := ⟨16, 12, [(0, 1), (0, 15), (0, 18), (1, 2), (1, 18), (1, 23), (2, 3), (2, 23), (3, 4), (3, 19), (3, 23), (4, 5), (4, 16), (4, 19), (4, 20), (5, 6), (5, 20), (5, 24), (6, 7), (6, 24), (6, 26), (7, 8), (7, 26), (8, 9), (8, 21), (8, 26), (9, 10), (9, 21), (10, 11), (10, 16), (10, 21), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 27), (13, 14), (13, 27), (14, 15), (14, 25), (14, 27), (15, 17), (15, 18), (15, 25), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (16, 22), (17, 18), (17, 22), (17, 25), (18, 19), (18, 23), (19, 23), (20, 21), (20, 24), (21, 24), (21, 26), (22, 25), (22, 27), (24, 26), (25, 27)]⟩
def events : List Event := [
  ⟨[], 0, [9, 10, 56], [[9, 10, 56]]⟩,
  ⟨[(0, 2)], 1, [8, 13], [[8, 9, 13]]⟩,
  ⟨[], 1, [12, 47], [[12, 13, 47]]⟩,
  ⟨[(0, 3)], 2, [46, 55], [[46, 47, 54], [54, 55, 56]]⟩,
  ⟨[(3, 4)], 1, [45, 51], [[45, 46, 51]]⟩,
  ⟨[], 1, [42, 43], [[42, 43, 51]]⟩,
  ⟨[], 1, [2], [[1, 2, 43]]⟩,
  ⟨[(3, 5)], 2, [0, 5], [[0, 2, 4], [4, 5, 55]]⟩,
  ⟨[(1, 5)], 2, [3, 6], [[6, 7, 10], [3, 5, 7]]⟩,
  ⟨[(3, 6)], 1, [44, 53], [[42, 44, 53]]⟩,
  ⟨[], 1, [52, 61], [[52, 53, 61]]⟩,
  ⟨[], 1, [62, 64], [[61, 62, 64]]⟩,
  ⟨[(8, 9)], 1, [35, 36], [[35, 36, 62]]⟩,
  ⟨[], 1, [34, 38], [[34, 36, 38]]⟩,
  ⟨[(8, 10)], 2, [37, 40], [[37, 38, 41], [40, 41, 64]]⟩,
  ⟨[(6, 10)], 2, [39], [[39, 40, 44]]⟩,
  ⟨[(4, 9), (7, 10)], 2, [50], [[45, 50, 52]]⟩,
  ⟨[], 1, [29, 31], [[29, 31, 50]]⟩,
  ⟨[(9, 10)], 1, [30, 49], [[29, 30, 49]]⟩,
  ⟨[(0, 10)], 2, [14, 57], [[48, 49, 57], [12, 14, 48]]⟩,
  ⟨[(4, 10), (9, 11)], 2, [28, 32], [[28, 31, 33], [32, 33, 35]]⟩,
  ⟨[(9, 11)], 1, [58, 59], [[57, 58, 59]]⟩,
  ⟨[], 1, [60, 63], [[59, 60, 63]]⟩,
  ⟨[(11, 13)], 1, [16, 17], [[16, 17, 58]]⟩,
  ⟨[(11, 13)], 2, [15, 20], [[15, 17, 19], [19, 20, 63]]⟩,
  ⟨[(4, 13), (11, 14)], 2, [11], [[11, 14, 16]]⟩,
  ⟨[(11, 13)], 1, [18, 22], [[18, 20, 22]]⟩,
  ⟨[(12, 13)], 2, [21, 24], [[24, 25, 60], [21, 22, 25]]⟩,
  ⟨[(0, 13)], 2, [23, 26], [[26, 27, 30], [23, 24, 27]]⟩,
  ⟨[(0, 1), (1, 5), (2, 3), (4, 11), (5, 11), (6, 12), (7, 11), (8, 13), (9, 14), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 5107062442313, 4, 585, 16713, 19171657, 2225375561, 33, 133449, 1258771745097, 1083721, 73360771401],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [], [], [28], [], [], [27], [], [], [26, 27], [], [], [36], [], [], [5], [], [], [6], [], [], [4], [], [], [3, 4], [], [1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15], [0, 1], [], [], [11], [], [11, 12], [], [], [21], [], [], [19, 21], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [26, 27, 28, 29, 33, 34, 35, 36, 37], [35, 36], [14], [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37], [11, 12, 18, 19, 20, 21, 22, 23, 24, 25], [18, 25], [26, 27, 28, 29, 34, 37], [28, 29], [26, 27, 37], [2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 8], [2, 3, 4, 6, 7, 9], [2, 3, 4], [11, 12, 19, 20, 21, 22, 23], [11, 12, 22], [6, 7], [19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6948


open D6948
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
theorem step14 : checkChunk gs net (validMask gs) 1 x13 = true := by decide +kernel
theorem v14 : Verified gs net init 14 (validMask gs) :=
  chunk_verified (n:=1) good perm v13 step14
theorem result : Certified patch 14 := DFlat.Cache.certify LocalDB.valid program_ok routing v14
#print axioms result
end Bench.D6948
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6953
namespace D6953
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 25), (1, 2), (1, 20), (1, 22), (1, 25), (2, 3), (2, 22), (2, 24), (3, 4), (3, 24), (4, 5), (4, 19), (4, 24), (5, 6), (5, 18), (5, 19), (6, 7), (6, 17), (6, 18), (7, 8), (7, 17), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 11), (10, 16), (10, 21), (11, 12), (11, 21), (12, 13), (12, 21), (12, 26), (13, 14), (13, 26), (14, 15), (14, 23), (14, 26), (15, 23), (15, 25), (16, 17), (16, 18), (16, 19), (16, 20), (16, 21), (17, 18), (18, 19), (19, 20), (19, 22), (19, 24), (20, 21), (20, 22), (20, 23), (20, 25), (21, 23), (21, 26), (22, 24), (23, 25), (23, 26)]⟩
def events : List Event := [
  ⟨[], 0, [2, 42], [[1, 2, 42]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 56], [[4, 6, 56]]⟩,
  ⟨[(0, 2)], 2, [41, 55], [[55, 56, 60], [41, 42, 60]]⟩,
  ⟨[], 1, [53, 57], [[53, 55, 57]]⟩,
  ⟨[], 1, [58, 61], [[57, 58, 61]]⟩,
  ⟨[(2, 4)], 2, [38, 40], [[39, 40, 61], [38, 39, 41]]⟩,
  ⟨[(3, 5)], 1, [46, 47], [[46, 47, 53]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 47]]⟩,
  ⟨[(2, 7)], 1, [34, 35], [[34, 35, 58]]⟩,
  ⟨[(2, 8)], 2, [28, 31], [[28, 30, 32], [31, 32, 34]]⟩,
  ⟨[(0, 8)], 1, [5, 54], [[4, 5, 54]]⟩,
  ⟨[(5, 8)], 2, [45, 51], [[50, 51, 54], [45, 46, 50]]⟩,
  ⟨[(5, 9)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(5, 9)], 2, [9, 52], [[51, 52, 59], [8, 9, 59]]⟩,
  ⟨[(2, 9), (3, 10)], 2, [33, 36], [[36, 37, 40], [33, 35, 37]]⟩,
  ⟨[(3, 10)], 1, [13, 14], [[13, 14, 52]]⟩,
  ⟨[(2, 10)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(8, 11)], 1, [44, 49], [[44, 45, 49]]⟩,
  ⟨[(2, 11)], 2, [12, 16], [[16, 17, 49], [12, 13, 17]]⟩,
  ⟨[], 1, [15, 20], [[15, 16, 20]]⟩,
  ⟨[(2, 12)], 2, [19, 43], [[19, 20, 48], [43, 44, 48]]⟩,
  ⟨[(6, 13)], 1, [26, 27], [[26, 27, 29]]⟩,
  ⟨[(6, 13)], 2, [23, 25], [[24, 25, 43], [23, 24, 27]]⟩,
  ⟨[(12, 13)], 2, [18, 21], [[21, 22, 25], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 5), (2, 10), (3, 8), (4, 11), (5, 10), (6, 13), (7, 14), (8, 12), (9, 13), (10, 14), (11, 14), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[19174537, 562313, 70793, 9353, 17, 1151636617, 33, 629559039113, 521, 4, 36853552265],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [34], [], [18], [], [], [12], [], [], [11, 12], [], [], [9], [], [], [7], [], [1], [], [], [0, 1], [], [3], [], [3, 4], [], [], [22], [], [22, 23], [], [], [15], [], [], [14, 15], [28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2], [0, 1, 2, 5, 6, 7], [0, 1, 2, 5, 6, 7, 8, 9, 10], [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21], [3, 4, 25], [5, 7], [8, 9], [11, 12, 13, 16, 17, 18, 19, 21], [11, 12, 13, 16, 17, 18], [11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 25, 26], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30], [33, 34], [14, 15, 22, 23, 24, 27, 29], [22, 23, 24], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 33, 34], [14, 15, 27]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6953


open D6953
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
theorem step19 : checkChunk gs net (validMask gs) 6 x13 = true := by decide +kernel
theorem v19 : Verified gs net init 19 (validMask gs) :=
  chunk_verified (n:=6) good perm v13 step19
theorem result : Certified patch 19 := DFlat.Cache.certify LocalDB.valid program_ok routing v19
#print axioms result
end Bench.D6953
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D4562
namespace D4562
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 23), (1, 2), (1, 16), (1, 20), (1, 23), (2, 3), (2, 16), (3, 4), (3, 16), (3, 17), (4, 5), (4, 17), (4, 21), (5, 6), (5, 21), (6, 7), (6, 21), (6, 24), (7, 8), (7, 24), (8, 9), (8, 24), (8, 25), (9, 10), (9, 25), (10, 11), (10, 18), (10, 19), (10, 25), (11, 12), (11, 19), (12, 13), (12, 19), (12, 22), (13, 14), (13, 22), (13, 26), (14, 15), (14, 26), (15, 23), (15, 26), (16, 17), (16, 18), (16, 19), (16, 20), (17, 18), (17, 21), (18, 19), (18, 21), (18, 24), (18, 25), (19, 20), (19, 22), (20, 22), (20, 23), (20, 26), (21, 24), (22, 26), (23, 26), (24, 25)]⟩
def events : List Event := [
  ⟨[], 0, [56, 57, 60], [[56, 57, 60]]⟩,
  ⟨[(1, 2)], 1, [55, 59], [[55, 57, 59]]⟩,
  ⟨[(0, 3)], 1, [5, 6], [[5, 6, 56]]⟩,
  ⟨[(3, 4)], 1, [4, 46], [[4, 5, 46]]⟩,
  ⟨[(2, 4)], 2, [45, 54], [[53, 54, 55], [45, 46, 53]]⟩,
  ⟨[], 1, [34, 35], [[34, 35, 54]]⟩,
  ⟨[(0, 5)], 2, [33, 38], [[33, 35, 37], [37, 38, 59]]⟩,
  ⟨[], 1, [36, 40], [[36, 38, 40]]⟩,
  ⟨[(1, 6)], 2, [39, 41], [[39, 40, 42], [41, 42, 60]]⟩,
  ⟨[(2, 7)], 1, [3, 8], [[3, 4, 8]]⟩,
  ⟨[], 1, [7, 10], [[7, 8, 10]]⟩,
  ⟨[], 1, [11, 43], [[10, 11, 43]]⟩,
  ⟨[(4, 9)], 2, [47, 49], [[43, 44, 47], [44, 45, 49]]⟩,
  ⟨[(9, 10)], 1, [48, 50], [[47, 48, 50]]⟩,
  ⟨[], 1, [51, 58], [[50, 51, 58]]⟩,
  ⟨[(11, 12)], 1, [52, 61], [[51, 52, 61]]⟩,
  ⟨[(9, 13)], 2, [29, 30], [[28, 30, 52], [28, 29, 49]]⟩,
  ⟨[(2, 13)], 1, [2], [[1, 2, 41]]⟩,
  ⟨[(3, 12)], 2, [0], [[0, 2, 6]]⟩,
  ⟨[(4, 11), (10, 12)], 2, [9, 14], [[9, 11, 13], [13, 14, 48]]⟩,
  ⟨[(0, 11), (3, 12)], 2, [27, 31], [[31, 32, 34], [27, 29, 32]]⟩,
  ⟨[(9, 12)], 1, [23, 24], [[23, 24, 61]]⟩,
  ⟨[(12, 13)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(4, 13)], 2, [17, 18], [[17, 19, 21], [18, 19, 58]]⟩,
  ⟨[(2, 13), (12, 14)], 2, [22, 25], [[25, 26, 30], [22, 24, 26]]⟩,
  ⟨[(3, 13), (12, 14)], 2, [12, 15], [[15, 16, 18], [12, 14, 16]]⟩,
  ⟨[(0, 10), (1, 7), (2, 8), (3, 10), (4, 13), (5, 14), (6, 8), (7, 13), (8, 10), (9, 12), (10, 11), (11, 12), (12, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 2185, 307401353, 575836809, 33, 17033, 36680405641, 4, 561801, 17994377, 285788508809],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [], [12], [], [23], [], [22, 23], [], [], [10], [], [], [1], [], [0, 1], [], [], [4], [], [4, 6], [], [], [3], [], [], [], [2, 3], [], [9], [], [8, 9], [], [], [27], [], [], [26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [24, 26], [21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 16, 17, 18, 19, 21, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [32], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 16, 17, 18], [10, 11], [15], [0, 1, 2, 3, 4, 5, 6, 7, 14, 16, 17], [2, 3, 4, 6, 7, 14, 16], [2, 3, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 32], [8, 9, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 31, 32], [12, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 34], [0, 1, 5], [27, 28], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35], [4, 6, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D4562


open D4562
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
theorem step20 : checkChunk gs net (validMask gs) 7 x13 = true := by decide +kernel
theorem v20 : Verified gs net init 20 (validMask gs) :=
  chunk_verified (n:=7) good perm v13 step20
theorem result : Certified patch 20 := DFlat.Cache.certify LocalDB.valid program_ok routing v20
#print axioms result
end Bench.D4562
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires16 Routes16
namespace Bench.D6134
namespace D6134
noncomputable def patch : Patch := ⟨16, 11, [(0, 1), (0, 15), (0, 24), (0, 25), (1, 2), (1, 25), (2, 3), (2, 25), (2, 26), (3, 4), (3, 26), (4, 5), (4, 20), (4, 21), (4, 26), (5, 6), (5, 21), (5, 22), (6, 7), (6, 22), (7, 8), (7, 16), (7, 19), (7, 22), (8, 9), (8, 19), (9, 10), (9, 18), (9, 19), (10, 11), (10, 18), (11, 12), (11, 17), (11, 18), (12, 13), (12, 16), (12, 17), (12, 23), (13, 14), (13, 23), (14, 15), (14, 23), (14, 24), (15, 24), (16, 17), (16, 19), (16, 20), (16, 21), (16, 22), (16, 23), (17, 18), (17, 19), (18, 19), (20, 21), (20, 23), (20, 24), (20, 25), (20, 26), (21, 22), (23, 24), (24, 25), (25, 26)]⟩
def events : List Event := [
  ⟨[], 0, [55, 56, 60], [[55, 56, 60]]⟩,
  ⟨[], 1, [2, 3], [[2, 3, 60]]⟩,
  ⟨[(1, 3)], 1, [57, 61], [[56, 57, 61]]⟩,
  ⟨[], 1, [7, 8], [[7, 8, 61]]⟩,
  ⟨[(1, 5)], 2, [0, 4], [[0, 3, 5], [4, 5, 7]]⟩,
  ⟨[(3, 5)], 1, [12, 14], [[12, 14, 57]]⟩,
  ⟨[(5, 6)], 1, [13, 53], [[12, 13, 53]]⟩,
  ⟨[], 1, [46, 47], [[46, 47, 53]]⟩,
  ⟨[(0, 8)], 2, [49, 59], [[46, 49, 54], [54, 55, 59]]⟩,
  ⟨[(0, 8)], 1, [48, 58], [[47, 48, 58]]⟩,
  ⟨[], 1, [16, 17], [[16, 17, 58]]⟩,
  ⟨[], 1, [15, 19], [[15, 17, 19]]⟩,
  ⟨[(8, 10)], 2, [18, 21], [[21, 23, 48], [18, 19, 23]]⟩,
  ⟨[(2, 11)], 1, [43], [[1, 2, 43]]⟩,
  ⟨[(0, 10)], 2, [40, 41], [[41, 42, 59], [40, 42, 43]]⟩,
  ⟨[(2, 11)], 1, [22, 45], [[21, 22, 45]]⟩,
  ⟨[], 1, [44, 51], [[44, 45, 51]]⟩,
  ⟨[(7, 13)], 2, [36, 37], [[35, 37, 49], [35, 36, 44]]⟩,
  ⟨[(6, 12), (9, 13)], 2, [11], [[11, 13, 16]]⟩,
  ⟨[(2, 11), (9, 12)], 2, [34, 38], [[34, 37, 39], [38, 39, 41]]⟩,
  ⟨[(1, 11), (5, 12)], 2, [6, 9], [[9, 10, 14], [6, 8, 10]]⟩,
  ⟨[(6, 12)], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(7, 12)], 2, [33, 52], [[32, 33, 50], [50, 51, 52]]⟩,
  ⟨[(12, 13)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(12, 13)], 2, [26, 28], [[27, 28, 52], [26, 27, 30]]⟩,
  ⟨[(2, 13)], 2, [20, 24], [[24, 25, 28], [20, 22, 25]]⟩,
  ⟨[(0, 4), (1, 3), (2, 11), (3, 6), (4, 9), (5, 8), (6, 9), (7, 13), (8, 14), (9, 11), (10, 12), (11, 13), (12, 13), (13, 14)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2394705, 4917070417, 152341073, 4491857, 4689, 8785, 133713, 140208540241, 4, 8, 273],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [], [], [], [30], [], [30, 31], [], [], [9], [], [], [], [8, 9], [], [12], [], [], [22], [], [], [], [21, 22], [], [1], [], [], [0, 1], [], [3], [], [], [3, 4], [], [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16], [7], [], [], [10], [], [10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [0, 1, 2, 3, 4, 5, 6, 15, 16], [16], [12, 20, 21, 22, 23, 24, 27, 28], [12, 20, 21, 22, 23, 24], [20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16], [3, 4, 5], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2], [28], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 27, 28], [8, 9, 29, 30, 31, 32, 33, 34, 35], [8, 9, 29, 30, 31, 32, 33], [8, 9, 29], [12, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [34], [30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6134


open D6134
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
theorem step21 : checkChunk gs net (validMask gs) 1 x20 = true := by decide +kernel
theorem v21 : Verified gs net init 21 (validMask gs) :=
  chunk_verified (n:=1) good perm v20 step21
theorem result : Certified patch 21 := DFlat.Cache.certify LocalDB.valid program_ok routing v21
#print axioms result
end Bench.D6134
end
