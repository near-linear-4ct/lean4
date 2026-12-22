import Routes15
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D6514
namespace D6514
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 23), (1, 2), (1, 21), (1, 23), (2, 3), (2, 21), (3, 4), (3, 16), (3, 21), (4, 5), (4, 16), (4, 17), (5, 6), (5, 17), (5, 18), (6, 7), (6, 18), (7, 8), (7, 18), (7, 22), (8, 9), (8, 22), (9, 10), (9, 19), (9, 22), (10, 11), (10, 15), (10, 19), (11, 12), (11, 15), (11, 20), (12, 13), (12, 20), (12, 24), (13, 14), (13, 24), (14, 23), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (16, 17), (16, 21), (17, 18), (18, 19), (18, 22), (19, 22), (20, 21), (20, 23), (20, 24), (21, 23), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [41, 42, 48], [[41, 42, 48]]⟩,
  ⟨[(1, 2)], 1, [43, 49], [[42, 43, 49]]⟩,
  ⟨[(0, 3)], 1, [40, 46], [[40, 41, 46]]⟩,
  ⟨[(2, 4)], 1, [28, 29], [[28, 29, 43]]⟩,
  ⟨[(3, 5)], 1, [45, 47], [[40, 45, 47]]⟩,
  ⟨[(4, 6)], 1, [27, 31], [[27, 28, 31]]⟩,
  ⟨[(5, 6)], 2, [32, 52], [[31, 32, 44], [44, 45, 52]]⟩,
  ⟨[], 1, [53, 55], [[52, 53, 55]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 55]]⟩,
  ⟨[(4, 9)], 1, [9, 10], [[9, 10, 47]]⟩,
  ⟨[(8, 9)], 2, [3, 6], [[3, 4, 7], [6, 7, 10]]⟩,
  ⟨[(3, 10)], 1, [24, 25], [[24, 25, 29]]⟩,
  ⟨[(0, 10)], 2, [26, 50], [[25, 26, 51], [49, 50, 51]]⟩,
  ⟨[(2, 10), (8, 11)], 2, [8, 13], [[8, 9, 12], [12, 13, 46]]⟩,
  ⟨[(1, 10)], 2, [11, 16], [[15, 16, 48], [11, 13, 15]]⟩,
  ⟨[(4, 11)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [38], [[1, 2, 38]]⟩,
  ⟨[(7, 11)], 2, [39, 54], [[38, 39, 56], [53, 54, 56]]⟩,
  ⟨[(6, 11)], 2, [30, 35], [[34, 35, 54], [30, 32, 34]]⟩,
  ⟨[(6, 11)], 2, [33, 36], [[36, 37, 39], [33, 35, 37]]⟩,
  ⟨[(4, 12)], 1, [14, 18], [[14, 16, 18]]⟩,
  ⟨[(8, 12)], 2, [17, 21], [[17, 18, 20], [20, 21, 50]]⟩,
  ⟨[(2, 12)], 2, [19, 22], [[22, 23, 26], [19, 21, 23]]⟩,
  ⟨[(0, 7), (1, 9), (2, 3), (3, 9), (4, 10), (5, 8), (6, 9), (7, 12), (8, 13), (9, 12), (10, 13), (11, 12)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[290081097, 585, 8521, 67913, 38422857, 4450830665, 17, 2246985, 4, 35589343561],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [12], [], [20], [], [], [20, 21], [], [15], [], [], [14], [], [], [4], [], [2, 4], [], [], [1], [], [], [0, 1], [], [], [19], [], [27], [], [], [8], [], [], [6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [5, 6], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 29, 30, 31, 32], [0, 1, 2, 3, 4, 13, 14, 17, 18, 19, 29, 31, 32], [0, 1, 2, 3, 4, 17, 18, 19, 29, 31], [19, 29], [25, 27], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 29, 30, 31, 32], [15, 16], [20, 21, 22], [13, 14], [0, 1, 2, 3, 4, 17, 18], [2, 3, 4], [0, 1, 17], [0, 1, 2, 3, 4, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1, 2, 3, 4, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [7, 8], [12, 23], [0, 1, 2, 3, 4, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6514


open D6514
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
end Bench.D6514
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D6515
namespace D6515
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 23), (1, 2), (1, 18), (1, 19), (1, 23), (2, 3), (2, 18), (3, 4), (3, 18), (3, 21), (4, 5), (4, 21), (5, 6), (5, 16), (5, 17), (5, 21), (6, 7), (6, 16), (7, 8), (7, 15), (7, 16), (8, 9), (8, 15), (9, 10), (9, 15), (9, 20), (10, 11), (10, 20), (10, 22), (11, 12), (11, 22), (12, 13), (12, 22), (12, 24), (13, 14), (13, 24), (14, 23), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (17, 18), (17, 21), (18, 19), (18, 21), (19, 20), (19, 22), (19, 23), (19, 24), (20, 22), (22, 24), (23, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 27, 44], [[26, 27, 44]]⟩,
  ⟨[(1, 2)], 1, [25, 29], [[25, 27, 29]]⟩,
  ⟨[], 1, [30, 54], [[29, 30, 54]]⟩,
  ⟨[(1, 3)], 2, [43, 51], [[50, 51, 54], [43, 44, 50]]⟩,
  ⟨[], 1, [53, 55], [[51, 53, 55]]⟩,
  ⟨[(4, 5)], 1, [52, 56], [[52, 53, 56]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 56]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 38]]⟩,
  ⟨[(5, 6)], 2, [0, 5], [[5, 6, 52], [0, 2, 6]]⟩,
  ⟨[(3, 6)], 2, [4, 42], [[42, 43, 48], [4, 5, 48]]⟩,
  ⟨[], 1, [41, 46], [[41, 42, 46]]⟩,
  ⟨[], 1, [47, 49], [[46, 47, 49]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 49]]⟩,
  ⟨[(6, 10)], 2, [3, 7], [[7, 8, 10], [3, 4, 8]]⟩,
  ⟨[(7, 10)], 1, [40, 45], [[40, 41, 45]]⟩,
  ⟨[(8, 10)], 2, [15, 17], [[15, 16, 45], [16, 17, 47]]⟩,
  ⟨[(6, 10)], 2, [9, 12], [[9, 11, 13], [12, 13, 17]]⟩,
  ⟨[(6, 11)], 1, [14, 19], [[14, 15, 19]]⟩,
  ⟨[(8, 11)], 2, [18, 21], [[18, 19, 22], [21, 22, 40]]⟩,
  ⟨[(0, 11)], 2, [20, 23], [[23, 24, 26], [20, 21, 24]]⟩,
  ⟨[(4, 12)], 1, [34, 35], [[34, 35, 55]]⟩,
  ⟨[(1, 13)], 2, [28, 31], [[31, 32, 34], [28, 30, 32]]⟩,
  ⟨[(1, 12), (5, 13)], 2, [33, 36], [[33, 35, 37], [36, 37, 39]]⟩,
  ⟨[(0, 3), (1, 9), (2, 7), (3, 10), (4, 6), (5, 8), (6, 10), (7, 11), (8, 10), (9, 11), (10, 11)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2380425, 37513, 70281, 17, 33, 143938185, 2185, 1117016713, 4, 36818932361],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [], [23], [], [16], [], [15, 16], [], [], [10], [], [], [], [10, 11], [], [9], [], [], [7, 9], [], [6], [], [5, 6], [], [], [31], [], [], [3], [], [2, 3], [], [], [0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32], [0, 1], [7, 8, 9], [7, 8, 9, 12, 14], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [5, 6, 32], [12], [10, 11, 13, 15, 16, 17, 18], [10, 11, 13], [21], [15, 16, 17], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 29, 32], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30, 31, 32], [22, 23], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 27, 28, 29, 30, 31, 32], [30, 31], [2, 3, 4], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6515


open D6515
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step21 : checkChunk gs net (validMask gs) 21 init = true := by decide +kernel
theorem v21 : Verified gs net init 21 (validMask gs) :=
  chunk_verified (n:=21) good perm v0 step21
theorem result : Certified patch 21 := DFlat.Cache.certify LocalDB.valid program_ok routing v21
#print axioms result
end Bench.D6515
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D5859
namespace D5859
noncomputable def patch : Patch := ⟨15, 10, [(0, 1), (0, 14), (0, 22), (1, 2), (1, 19), (1, 22), (2, 3), (2, 19), (3, 4), (3, 15), (3, 18), (3, 19), (4, 5), (4, 18), (5, 6), (5, 17), (5, 18), (6, 7), (6, 16), (6, 17), (7, 8), (7, 16), (8, 9), (8, 15), (8, 16), (8, 21), (9, 10), (9, 21), (10, 11), (10, 21), (10, 23), (11, 12), (11, 23), (12, 13), (12, 20), (12, 23), (12, 24), (13, 14), (13, 24), (14, 22), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (16, 17), (17, 18), (19, 20), (19, 22), (20, 21), (20, 22), (20, 23), (20, 24), (21, 23), (22, 24)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 39], [[1, 2, 39]]⟩,
  ⟨[], 1, [40, 56], [[39, 40, 56]]⟩,
  ⟨[], 1, [52, 54], [[52, 54, 56]]⟩,
  ⟨[(2, 3)], 1, [49, 50], [[49, 50, 52]]⟩,
  ⟨[(0, 3)], 2, [0, 4], [[4, 5, 50], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [44, 45], [[44, 45, 49]]⟩,
  ⟨[], 1, [46, 51], [[45, 46, 51]]⟩,
  ⟨[(5, 6)], 1, [23, 25], [[23, 25, 46]]⟩,
  ⟨[(4, 7)], 1, [9, 11], [[9, 11, 44]]⟩,
  ⟨[(7, 8)], 1, [10, 43], [[9, 10, 43]]⟩,
  ⟨[(6, 9)], 1, [24, 41], [[23, 24, 41]]⟩,
  ⟨[(6, 9)], 2, [47, 48], [[41, 42, 47], [42, 43, 48]]⟩,
  ⟨[], 1, [15, 16], [[15, 16, 48]]⟩,
  ⟨[(9, 11)], 2, [14, 18], [[18, 19, 47], [14, 15, 19]]⟩,
  ⟨[(1, 11)], 1, [37, 38], [[37, 38, 40]]⟩,
  ⟨[(2, 11)], 2, [33, 34], [[33, 36, 38], [34, 36, 54]]⟩,
  ⟨[(0, 11), (7, 12)], 2, [3, 6], [[3, 4, 7], [6, 7, 11]]⟩,
  ⟨[(1, 11), (6, 12)], 2, [17, 20], [[17, 18, 21], [20, 21, 24]]⟩,
  ⟨[(8, 11), (9, 12)], 2, [8, 12], [[12, 13, 16], [8, 10, 13]]⟩,
  ⟨[(5, 11), (7, 12)], 2, [35, 55], [[34, 35, 53], [51, 53, 55]]⟩,
  ⟨[], 1, [29, 30], [[29, 30, 55]]⟩,
  ⟨[(11, 12)], 2, [28, 31], [[28, 30, 32], [31, 32, 35]]⟩,
  ⟨[(4, 12), (11, 13)], 2, [22, 26], [[22, 25, 27], [26, 27, 29]]⟩,
  ⟨[(0, 3), (2, 6), (3, 5), (4, 7), (5, 10), (6, 8), (7, 9), (8, 12), (9, 13), (10, 13), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 282953, 37193, 1097, 17, 19668291913, 34754889, 4, 1146245449, 71207899465],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32], [], [], [], [28], [], [11], [], [], [], [11, 12], [], [8], [], [], [7, 8], [], [], [17], [], [9], [], [7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22], [9, 10], [], [], [0], [], [0, 1], [], [], [2], [], [], [2, 3], [], [], [13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [13, 15], [7, 8, 16, 17, 18, 19, 20, 22], [7, 8, 18, 20, 22], [22], [11, 12, 23], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 24, 25], [7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 24], [16, 17], [7, 8, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [27, 28], [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [2, 3, 5], [14], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D5859


open D5859
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step22 : checkChunk gs net (validMask gs) 22 init = true := by decide +kernel
theorem v22 : Verified gs net init 22 (validMask gs) :=
  chunk_verified (n:=22) good perm v0 step22
theorem result : Certified patch 22 := DFlat.Cache.certify LocalDB.valid program_ok routing v22
#print axioms result
end Bench.D5859
end
