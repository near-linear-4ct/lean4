import Routes13
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8107
namespace D8107
noncomputable def patch : Patch := ⟨13, 12, [(0, 1), (0, 12), (0, 23), (0, 24), (1, 2), (1, 16), (1, 24), (2, 3), (2, 15), (2, 16), (3, 4), (3, 14), (3, 15), (4, 5), (4, 14), (5, 6), (5, 13), (5, 14), (6, 7), (6, 13), (7, 8), (7, 13), (7, 20), (8, 9), (8, 20), (9, 10), (9, 20), (9, 21), (10, 11), (10, 21), (11, 12), (11, 21), (11, 22), (12, 18), (12, 22), (12, 23), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (16, 24), (17, 18), (17, 23), (17, 24), (18, 19), (18, 22), (18, 23), (19, 20), (19, 21), (19, 22), (20, 21), (21, 22), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 35], [[1, 2, 35]]⟩,
  ⟨[(0, 1)], 1, [3, 58], [[2, 3, 58]]⟩,
  ⟨[(0, 2)], 1, [33, 52], [[33, 35, 52]]⟩,
  ⟨[(0, 2)], 2, [47, 49], [[47, 48, 52], [48, 49, 58]]⟩,
  ⟨[(2, 3)], 1, [39, 40], [[39, 40, 47]]⟩,
  ⟨[(2, 4)], 2, [38, 46], [[45, 46, 49], [38, 39, 45]]⟩,
  ⟨[], 1, [5, 6], [[5, 6, 46]]⟩,
  ⟨[(4, 5)], 1, [4, 9], [[4, 5, 9]]⟩,
  ⟨[(3, 5)], 2, [8, 37], [[8, 9, 44], [37, 38, 44]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [0], [[0, 3, 6]]⟩,
  ⟨[(2, 5)], 1, [41, 50], [[40, 41, 50]]⟩,
  ⟨[(0, 5)], 2, [34, 55], [[50, 51, 55], [33, 34, 51]]⟩,
  ⟨[(0, 6)], 1, [42, 53], [[41, 42, 53]]⟩,
  ⟨[(0, 6)], 2, [56, 57], [[53, 54, 56], [54, 55, 57]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 57]]⟩,
  ⟨[(7, 8)], 1, [28, 29], [[28, 29, 31]]⟩,
  ⟨[(6, 8)], 2, [25, 26], [[25, 27, 29], [26, 27, 56]]⟩,
  ⟨[(5, 8), (7, 9)], 2, [30], [[30, 32, 34]]⟩,
  ⟨[(7, 8)], 1, [23, 24], [[23, 24, 26]]⟩,
  ⟨[(0, 8)], 2, [20, 21], [[20, 22, 24], [21, 22, 42]]⟩,
  ⟨[(4, 9)], 1, [36, 43], [[36, 37, 43]]⟩,
  ⟨[(1, 9)], 2, [7, 11], [[7, 8, 12], [11, 12, 43]]⟩,
  ⟨[(4, 10)], 1, [18, 19], [[18, 19, 21]]⟩,
  ⟨[(1, 10)], 2, [15, 17], [[15, 16, 19], [16, 17, 36]]⟩,
  ⟨[(4, 10)], 2, [10, 13], [[13, 14, 17], [10, 11, 14]]⟩,
  ⟨[(0, 2), (1, 3), (2, 9), (3, 10), (4, 11), (5, 11), (6, 10), (7, 8), (8, 9), (9, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[74897, 2193, 273, 33, 549755888785, 9975407761, 2199023330449, 4498577, 143959185, 4606698641, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [], [], [], [], [22], [], [], [25], [], [], [5], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [], [8], [], [8, 10], [], [], [12], [], [12, 14], [], [], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 3], [0, 1, 3, 5, 6, 7], [0, 1, 3, 5, 6, 7, 23, 24, 25], [], [2, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [2, 4, 9], [5, 6], [23, 25], [0, 1, 3, 5, 6, 7, 23, 24, 25, 28], [22, 26], [2, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 29], [0, 1, 3, 5, 6, 7, 22, 23, 24, 25, 26, 27, 28, 31, 33], [0, 1, 3, 5, 6, 7, 22, 23, 24, 25, 26, 27, 28], [2, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33], [2, 4, 9, 18], [2, 4, 8, 9, 10, 13, 16, 18], [2, 4, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18], [8, 10, 13], [12, 14, 15], [33]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8107


open D8107
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step5 : checkChunk gs net (validMask gs) 5 init = true := by decide +kernel
theorem v5 : Verified gs net init 5 (validMask gs) :=
  chunk_verified (n:=5) good perm v0 step5
theorem result : Certified patch 5 := DFlat.Cache.certify LocalDB.valid program_ok routing v5
#print axioms result
end Bench.D8107
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8152
namespace D8152
noncomputable def patch : Patch := ⟨13, 12, [(0, 1), (0, 12), (0, 23), (0, 24), (1, 2), (1, 16), (1, 24), (2, 3), (2, 16), (2, 17), (3, 4), (3, 17), (4, 5), (4, 13), (4, 17), (5, 6), (5, 13), (6, 7), (6, 13), (6, 20), (7, 8), (7, 20), (8, 9), (8, 19), (8, 20), (9, 10), (9, 19), (9, 21), (10, 11), (10, 21), (10, 22), (11, 12), (11, 14), (11, 22), (12, 14), (12, 23), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (14, 18), (14, 22), (14, 23), (15, 16), (15, 23), (15, 24), (16, 17), (16, 24), (18, 19), (18, 21), (18, 22), (19, 20), (19, 21), (21, 22), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 35], [[1, 2, 35]]⟩,
  ⟨[], 1, [34, 46], [[34, 35, 46]]⟩,
  ⟨[], 1, [43, 48], [[43, 46, 48]]⟩,
  ⟨[(0, 2)], 2, [3, 49], [[2, 3, 58], [48, 49, 58]]⟩,
  ⟨[(1, 3)], 1, [31, 32], [[31, 32, 34]]⟩,
  ⟨[(0, 4)], 1, [36, 37], [[36, 37, 43]]⟩,
  ⟨[(4, 5)], 1, [40, 44], [[36, 40, 44]]⟩,
  ⟨[(0, 5)], 2, [33, 54], [[32, 33, 45], [44, 45, 54]]⟩,
  ⟨[(2, 6)], 1, [0, 6], [[0, 3, 6]]⟩,
  ⟨[(1, 6)], 2, [5, 47], [[47, 49, 51], [5, 6, 51]]⟩,
  ⟨[(2, 7)], 1, [53, 57], [[53, 54, 57]]⟩,
  ⟨[(0, 8)], 2, [41, 56], [[40, 41, 52], [52, 53, 56]]⟩,
  ⟨[(2, 7), (4, 8)], 2, [38], [[37, 38, 47]]⟩,
  ⟨[], 1, [39, 50], [[38, 39, 50]]⟩,
  ⟨[(6, 7)], 2, [4, 9], [[8, 9, 50], [4, 5, 8]]⟩,
  ⟨[(0, 8)], 1, [29, 30], [[29, 30, 57]]⟩,
  ⟨[(4, 9)], 2, [25, 26], [[25, 27, 29], [26, 27, 56]]⟩,
  ⟨[(4, 8), (5, 9)], 2, [28], [[28, 30, 33]]⟩,
  ⟨[(5, 8)], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(2, 8)], 2, [24, 42], [[23, 24, 55], [41, 42, 55]]⟩,
  ⟨[(8, 9)], 1, [20, 21], [[20, 21, 24]]⟩,
  ⟨[(8, 9)], 2, [17, 18], [[17, 19, 21], [18, 19, 42]]⟩,
  ⟨[(6, 10)], 1, [13, 14], [[13, 14, 39]]⟩,
  ⟨[(0, 10)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(0, 10), (6, 11)], 2, [12, 15], [[15, 16, 18], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 7), (2, 7), (3, 6), (4, 10), (5, 11), (6, 9), (7, 8), (9, 10), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9361, 4602369169, 137438962833, 33, 529, 1099511637137, 9606289, 562321, 139629713, 1112708241, 4, 8],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [], [], [], [], [24], [], [16], [], [], [2], [], [], [2, 3], [], [1], [], [0, 1], [], [], [5], [], [], [5, 7], [], [10], [], [], [12], [], [], [], [11], [29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 25, 26, 27], [], [2, 3, 4, 15, 16, 17], [2, 3, 4], [], [0, 1, 5, 6, 7, 8, 9], [0, 1, 6], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 25, 26, 27, 28], [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 25, 26], [11, 25], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32], [2, 3, 4, 15, 16, 17, 18], [2, 3, 4, 15, 16, 17, 18, 22, 23, 24, 30, 31], [2, 3, 4, 15, 16, 17, 18, 22, 23, 24], [15, 16], [23, 24], [0, 1, 5, 6, 7, 8, 9, 19], [0, 1, 5, 6, 7, 8, 9, 10, 13, 19, 20], [0, 1, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 20, 21], [5, 7, 8], [10, 13], [12, 14], [30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8152


open D8152
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step6 : checkChunk gs net (validMask gs) 6 init = true := by decide +kernel
theorem v6 : Verified gs net init 6 (validMask gs) :=
  chunk_verified (n:=6) good perm v0 step6
theorem result : Certified patch 6 := DFlat.Cache.certify LocalDB.valid program_ok routing v6
#print axioms result
end Bench.D8152
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8136
namespace D8136
noncomputable def patch : Patch := ⟨13, 10, [(0, 1), (0, 12), (0, 20), (0, 21), (1, 2), (1, 21), (1, 22), (2, 3), (2, 22), (3, 4), (3, 13), (3, 22), (4, 5), (4, 13), (5, 6), (5, 13), (5, 16), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 14), (8, 15), (9, 10), (9, 14), (10, 11), (10, 14), (10, 18), (11, 12), (11, 18), (11, 19), (12, 19), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 20), (13, 21), (13, 22), (14, 15), (14, 17), (14, 18), (15, 16), (17, 18), (17, 19), (17, 20), (18, 19), (19, 20), (20, 21), (21, 22)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 34], [[1, 2, 34]]⟩,
  ⟨[], 1, [33, 50], [[33, 34, 50]]⟩,
  ⟨[], 1, [47, 48], [[47, 48, 50]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 48]]⟩,
  ⟨[(0, 3)], 2, [3, 40], [[39, 40, 51], [2, 3, 51]]⟩,
  ⟨[(2, 4)], 1, [46, 49], [[46, 47, 49]]⟩,
  ⟨[(0, 5)], 2, [35, 44], [[35, 38, 43], [43, 44, 46]]⟩,
  ⟨[(0, 5)], 1, [31, 32], [[31, 32, 49]]⟩,
  ⟨[(0, 6)], 2, [27, 28], [[28, 29, 44], [27, 29, 31]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [30], [[30, 32, 33]]⟩,
  ⟨[(2, 5)], 1, [41, 52], [[40, 41, 52]]⟩,
  ⟨[(3, 5)], 2, [0, 6], [[5, 6, 52], [0, 3, 5]]⟩,
  ⟨[], 1, [4, 8], [[4, 6, 8]]⟩,
  ⟨[(3, 6)], 2, [7, 10], [[10, 11, 41], [7, 8, 11]]⟩,
  ⟨[(1, 7)], 1, [25, 26], [[25, 26, 28]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 26]]⟩,
  ⟨[(4, 8)], 2, [24, 36], [[23, 24, 42], [35, 36, 42]]⟩,
  ⟨[(8, 9)], 1, [19, 20], [[19, 20, 24]]⟩,
  ⟨[(8, 9)], 2, [21, 37], [[20, 21, 45], [36, 37, 45]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 37]]⟩,
  ⟨[(1, 11)], 2, [9, 12], [[12, 13, 15], [9, 10, 13]]⟩,
  ⟨[(1, 10), (9, 11)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 5), (1, 3), (2, 6), (4, 9), (5, 10), (6, 11), (7, 8), (8, 9)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1169, 9065105, 1200785, 70289, 274877908113, 575296145, 4467610257, 4, 8, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [], [], [], [16], [], [], [14], [], [], [13, 14], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [7], [], [10], [], [10, 11], [], [], [20], [], [18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [], [12, 13, 14, 15, 16, 17, 25, 26], [12, 13, 14, 15, 16, 17], [12, 13, 14], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 22], [10, 11, 19], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 22, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24], [12, 13, 14, 15, 16, 17, 25, 26, 27], [20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [26], [15, 16]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8136


open D8136
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step10 : checkChunk gs net (validMask gs) 10 init = true := by decide +kernel
theorem v10 : Verified gs net init 10 (validMask gs) :=
  chunk_verified (n:=10) good perm v0 step10
theorem result : Certified patch 10 := DFlat.Cache.certify LocalDB.valid program_ok routing v10
#print axioms result
end Bench.D8136
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8193
namespace D8193
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 13), (0, 18), (1, 2), (1, 13), (2, 3), (2, 13), (2, 15), (3, 4), (3, 15), (3, 16), (4, 5), (4, 16), (5, 6), (5, 14), (5, 16), (6, 7), (6, 14), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (9, 10), (9, 17), (9, 21), (10, 11), (10, 20), (10, 21), (11, 12), (11, 19), (11, 20), (12, 18), (12, 19), (13, 14), (13, 15), (13, 18), (14, 15), (14, 16), (14, 17), (14, 18), (14, 19), (14, 20), (14, 21), (15, 16), (17, 21), (18, 19), (19, 20), (20, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [28, 29, 49], [[28, 29, 49]]⟩,
  ⟨[(1, 2)], 1, [24, 26], [[24, 26, 29]]⟩,
  ⟨[], 1, [25, 46], [[25, 26, 46]]⟩,
  ⟨[(1, 3)], 2, [40, 43], [[43, 44, 49], [40, 44, 46]]⟩,
  ⟨[(3, 4)], 1, [20, 21], [[20, 21, 40]]⟩,
  ⟨[(1, 4)], 2, [19, 22], [[22, 23, 25], [19, 21, 23]]⟩,
  ⟨[(3, 5)], 1, [42, 48], [[42, 43, 48]]⟩,
  ⟨[], 1, [31, 32], [[31, 32, 48]]⟩,
  ⟨[(6, 7)], 1, [30, 34], [[30, 31, 34]]⟩,
  ⟨[(5, 7)], 2, [33, 41], [[33, 34, 47], [41, 42, 47]]⟩,
  ⟨[(7, 8)], 1, [3], [[1, 3, 33]]⟩,
  ⟨[], 2, [2, 35], [[2, 3, 37], [35, 37, 41]]⟩,
  ⟨[(0, 7), (6, 8)], 2, [27], [[27, 28, 32]]⟩,
  ⟨[(0, 7)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 7], [[4, 5, 7]]⟩,
  ⟨[(6, 8)], 2, [8, 38], [[7, 8, 36], [35, 36, 38]]⟩,
  ⟨[], 1, [39, 45], [[38, 39, 45]]⟩,
  ⟨[(8, 9)], 2, [6, 11], [[6, 8, 10], [10, 11, 45]]⟩,
  ⟨[], 1, [9, 13], [[9, 11, 13]]⟩,
  ⟨[(8, 10)], 2, [12, 15], [[15, 16, 39], [12, 13, 16]]⟩,
  ⟨[(1, 10)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 7), (1, 6), (2, 9), (3, 8), (4, 6), (5, 10), (6, 11), (7, 11), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 37457, 273, 2129, 2249297, 8, 2303349329, 290083409, 71979601],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [11], [], [10, 11], [], [], [5], [], [], [4], [], [], [3, 4], [], [1], [], [0, 1], [], [], [22], [], [21, 22], [], [], [], [27], [], [], [12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [18], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [8, 10, 11], [13], [2, 3, 4, 5, 6, 7], [2, 3, 4], [0, 1, 23], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [0, 1, 12, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 21, 22, 23, 24, 25, 26, 27, 28], [0, 1, 21, 22, 23, 25, 26], [5, 6], [21, 22, 26], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [12, 19], [27, 28]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8193


open D8193
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step12 : checkChunk gs net (validMask gs) 12 init = true := by decide +kernel
theorem v12 : Verified gs net init 12 (validMask gs) :=
  chunk_verified (n:=12) good perm v0 step12
theorem result : Certified patch 12 := DFlat.Cache.certify LocalDB.valid program_ok routing v12
#print axioms result
end Bench.D8193
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D8132
namespace D8132
noncomputable def patch : Patch := ⟨13, 9, [(0, 1), (0, 12), (0, 13), (0, 20), (1, 2), (1, 13), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 14), (4, 15), (5, 6), (5, 15), (5, 16), (6, 7), (6, 16), (6, 17), (7, 8), (7, 17), (7, 18), (8, 9), (8, 18), (9, 10), (9, 18), (9, 21), (10, 11), (10, 21), (11, 12), (11, 19), (11, 20), (11, 21), (12, 20), (13, 14), (13, 15), (13, 16), (13, 17), (13, 18), (13, 19), (13, 20), (14, 15), (15, 16), (16, 17), (17, 18), (18, 19), (18, 21), (19, 20), (19, 21)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [46, 47, 49], [[46, 47, 49]]⟩,
  ⟨[(0, 2)], 1, [39, 40], [[39, 40, 46]]⟩,
  ⟨[], 1, [41, 48], [[40, 41, 48]]⟩,
  ⟨[(0, 3)], 2, [32, 33], [[31, 33, 49], [31, 32, 48]]⟩,
  ⟨[(1, 4)], 1, [26, 27], [[26, 27, 47]]⟩,
  ⟨[(1, 4)], 2, [25, 28], [[25, 27, 29], [28, 29, 33]]⟩,
  ⟨[(3, 5)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[], 1, [3], [[1, 3, 34]]⟩,
  ⟨[(0, 5)], 2, [2], [[2, 3, 41]]⟩,
  ⟨[(2, 5)], 1, [38, 45], [[38, 39, 45]]⟩,
  ⟨[(5, 6)], 1, [37, 44], [[37, 38, 44]]⟩,
  ⟨[], 1, [18, 19], [[18, 19, 44]]⟩,
  ⟨[(5, 7)], 2, [17, 22], [[17, 19, 21], [21, 22, 45]]⟩,
  ⟨[(5, 8)], 1, [14, 16], [[14, 16, 18]]⟩,
  ⟨[(6, 8)], 2, [15, 36], [[36, 37, 43], [15, 16, 43]]⟩,
  ⟨[], 1, [35, 42], [[35, 36, 42]]⟩,
  ⟨[(8, 9)], 2, [11, 12], [[12, 13, 42], [11, 13, 15]]⟩,
  ⟨[(1, 9), (5, 10)], 2, [20, 23], [[23, 24, 26], [20, 22, 24]]⟩,
  ⟨[(8, 10)], 1, [7, 8], [[7, 8, 35]]⟩,
  ⟨[(2, 11)], 2, [0, 4], [[0, 2, 5], [4, 5, 7]]⟩,
  ⟨[(2, 10), (5, 11)], 2, [6, 9], [[9, 10, 12], [6, 8, 10]]⟩,
  ⟨[(0, 2), (1, 5), (2, 10), (3, 11), (4, 5), (5, 6), (6, 7), (7, 9), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 273, 8785, 68177, 543313, 4344401, 2459060817, 8, 143805009],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], [], [], [], [2], [], [2, 3], [], [], [1], [], [0, 1], [], [], [8], [], [], [12], [], [], [13], [], [], [6], [], [5, 6], [], [], [21], [], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28], [21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28], [2, 3, 4], [0, 1, 2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 27, 28], [18], [0, 1, 7], [8, 11], [12, 15], [13, 14], [5, 6, 21, 22, 23, 24, 28], [5, 6, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28], [21, 22, 24]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D8132


open D8132
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step14 : checkChunk gs net (validMask gs) 14 init = true := by decide +kernel
theorem v14 : Verified gs net init 14 (validMask gs) :=
  chunk_verified (n:=14) good perm v0 step14
theorem result : Certified patch 14 := DFlat.Cache.certify LocalDB.valid program_ok routing v14
#print axioms result
end Bench.D8132
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D1690
namespace D1690
noncomputable def patch : Patch := ⟨13, 8, [(0, 1), (0, 12), (0, 14), (1, 2), (1, 14), (1, 18), (1, 20), (2, 3), (2, 20), (3, 4), (3, 15), (3, 20), (4, 5), (4, 15), (5, 6), (5, 15), (5, 19), (6, 7), (6, 19), (7, 8), (7, 13), (7, 19), (8, 9), (8, 13), (8, 16), (9, 10), (9, 16), (10, 11), (10, 16), (10, 17), (11, 12), (11, 17), (12, 14), (12, 17), (13, 16), (13, 18), (13, 19), (14, 17), (14, 18), (15, 18), (15, 19), (15, 20), (16, 17), (16, 18), (17, 18), (18, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 32], [[1, 2, 32]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 1, [33, 37], [[32, 33, 37]]⟩,
  ⟨[(0, 2)], 2, [5, 44], [[4, 5, 38], [37, 38, 44]]⟩,
  ⟨[(2, 3)], 1, [6, 46], [[5, 6, 46]]⟩,
  ⟨[], 1, [39, 41], [[39, 41, 46]]⟩,
  ⟨[(4, 5)], 1, [40, 45], [[39, 40, 45]]⟩,
  ⟨[], 1, [35, 36], [[35, 36, 45]]⟩,
  ⟨[(2, 7)], 2, [34, 42], [[34, 35, 43], [42, 43, 44]]⟩,
  ⟨[(0, 7)], 1, [30, 31], [[30, 31, 33]]⟩,
  ⟨[(0, 7)], 2, [27, 28], [[27, 29, 31], [28, 29, 42]]⟩,
  ⟨[(6, 8)], 1, [23, 24], [[23, 24, 34]]⟩,
  ⟨[(2, 9)], 2, [19, 21], [[19, 20, 23], [20, 21, 36]]⟩,
  ⟨[(2, 8), (6, 9)], 2, [22, 25], [[22, 24, 26], [25, 26, 28]]⟩,
  ⟨[(3, 9)], 1, [3, 8], [[3, 6, 8]]⟩,
  ⟨[(4, 9)], 2, [7, 10], [[10, 11, 41], [7, 8, 11]]⟩,
  ⟨[], 1, [9, 13], [[9, 10, 13]]⟩,
  ⟨[(5, 10)], 2, [12, 16], [[12, 13, 15], [15, 16, 40]]⟩,
  ⟨[(6, 10)], 2, [14, 17], [[14, 16, 18], [17, 18, 21]]⟩,
  ⟨[(0, 1), (1, 4), (2, 9), (3, 5), (4, 6), (5, 10), (6, 11), (7, 9), (9, 10)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[1200777, 4, 1161, 17453705, 575296137, 33, 70281, 65],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [25], [], [], [], [7], [], [], [6, 7], [], [4], [], [2, 4], [], [], [0], [], [], [0, 1], [], [10], [], [], [8], [], [8, 9], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], [13, 15], [10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 11, 18, 19, 20, 21], [0, 1, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 25], [22, 25], [5, 6, 7, 20, 21], [2, 3, 4], [5, 6, 7], [8, 9, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 16, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21], [2, 3, 4, 5, 6, 7, 19, 20, 21], [21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1690


open D1690
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step18 : checkChunk gs net (validMask gs) 18 init = true := by decide +kernel
theorem v18 : Verified gs net init 18 (validMask gs) :=
  chunk_verified (n:=18) good perm v0 step18
theorem result : Certified patch 18 := DFlat.Cache.certify LocalDB.valid program_ok routing v18
#print axioms result
end Bench.D1690
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires13 Routes13
namespace Bench.D1858
namespace D1858
noncomputable def patch : Patch := ⟨13, 8, [(0, 1), (0, 12), (0, 20), (1, 2), (1, 18), (1, 20), (2, 3), (2, 15), (2, 18), (3, 4), (3, 15), (4, 5), (4, 15), (4, 17), (5, 6), (5, 14), (5, 17), (6, 7), (6, 14), (7, 8), (7, 14), (7, 19), (8, 9), (8, 13), (8, 19), (9, 10), (9, 13), (10, 11), (10, 13), (10, 16), (11, 12), (11, 16), (12, 16), (12, 20), (13, 16), (13, 19), (14, 17), (14, 19), (15, 17), (15, 18), (16, 17), (16, 18), (16, 19), (16, 20), (17, 18), (17, 19), (18, 20)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [15, 16, 36], [[15, 16, 36]]⟩,
  ⟨[(0, 2)], 1, [14, 18], [[14, 15, 18]]⟩,
  ⟨[(0, 3)], 1, [37, 45], [[36, 37, 45]]⟩,
  ⟨[(0, 4)], 2, [17, 21], [[17, 18, 20], [20, 21, 37]]⟩,
  ⟨[(0, 4)], 1, [40, 42], [[40, 42, 45]]⟩,
  ⟨[(4, 5)], 1, [41, 44], [[40, 41, 44]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 44]]⟩,
  ⟨[(6, 7)], 1, [12, 13], [[12, 13, 38]]⟩,
  ⟨[(7, 8)], 1, [9, 10], [[9, 10, 12]]⟩,
  ⟨[(6, 8)], 2, [6, 8], [[6, 7, 10], [7, 8, 39]]⟩,
  ⟨[(1, 8), (7, 9)], 2, [11], [[11, 13, 16]]⟩,
  ⟨[(7, 8)], 1, [3, 4], [[3, 4, 8]]⟩,
  ⟨[(5, 8)], 2, [5, 43], [[4, 5, 46], [41, 43, 46]]⟩,
  ⟨[], 1, [32, 33], [[32, 33, 43]]⟩,
  ⟨[], 1, [2], [[1, 2, 33]]⟩,
  ⟨[(8, 9)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 9)], 1, [34, 35], [[34, 35, 42]]⟩,
  ⟨[(0, 9)], 2, [19, 23], [[19, 21, 24], [23, 24, 35]]⟩,
  ⟨[(0, 10)], 1, [28, 29], [[28, 29, 34]]⟩,
  ⟨[(8, 10)], 2, [27, 30], [[27, 29, 31], [30, 31, 32]]⟩,
  ⟨[(0, 10), (8, 11)], 2, [22, 25], [[22, 23, 26], [25, 26, 28]]⟩,
  ⟨[(0, 4), (1, 5), (2, 5), (3, 6), (4, 7), (7, 9), (8, 10), (9, 11), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[9062985, 35401, 137, 575294025, 8777, 17, 2247241, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [], [], [], [8], [], [], [13], [], [15], [], [15, 17], [], [], [], [14], [], [25], [], [22, 25], [], [], [], [5], [], [0], [], [0, 1], [], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4], [5, 6], [14, 26], [22, 23, 25], [15, 17, 18], [13, 16], [0, 1, 4, 5, 6, 7, 14, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [13, 15, 16, 17, 18, 19], [14, 22, 23, 24, 25, 26], [8, 11]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1858


open D1858
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step20 : checkChunk gs net (validMask gs) 20 init = true := by decide +kernel
theorem v20 : Verified gs net init 20 (validMask gs) :=
  chunk_verified (n:=20) good perm v0 step20
theorem result : Certified patch 20 := DFlat.Cache.certify LocalDB.valid program_ok routing v20
#print axioms result
end Bench.D1858
end
