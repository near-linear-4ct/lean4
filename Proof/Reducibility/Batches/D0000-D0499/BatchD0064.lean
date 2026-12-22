import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0064
namespace D0064
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 11), (1, 16), (2, 3), (2, 11), (3, 4), (3, 11), (3, 15), (4, 5), (4, 15), (5, 6), (5, 14), (5, 15), (6, 7), (6, 12), (6, 14), (7, 8), (7, 12), (7, 13), (8, 9), (8, 13), (9, 13), (9, 16), (10, 11), (10, 12), (10, 13), (10, 16), (11, 12), (11, 14), (11, 15), (12, 13), (12, 14), (13, 16), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [4, 30], [[4, 6, 30]]⟩,
  ⟨[(0, 2)], 2, [25, 29], [[29, 30, 36], [25, 26, 36]]⟩,
  ⟨[(2, 3)], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[], 1, [20, 22], [[20, 22, 24]]⟩,
  ⟨[(2, 4)], 2, [21, 28], [[21, 22, 34], [28, 29, 34]]⟩,
  ⟨[(0, 4)], 2, [5, 31], [[4, 5, 27], [27, 28, 31]]⟩,
  ⟨[(0, 5)], 1, [17, 18], [[17, 18, 21]]⟩,
  ⟨[(0, 5)], 2, [19, 32], [[18, 19, 35], [31, 32, 35]]⟩,
  ⟨[(5, 6)], 1, [14, 15], [[14, 15, 19]]⟩,
  ⟨[(5, 6)], 2, [16, 33], [[15, 16, 37], [32, 33, 37]]⟩,
  ⟨[], 1, [10, 11], [[10, 11, 33]]⟩,
  ⟨[(4, 8)], 2, [3, 7], [[7, 8, 10], [3, 5, 8]]⟩,
  ⟨[(4, 7), (6, 8)], 2, [9, 12], [[9, 11, 13], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 4), (2, 6), (3, 7), (4, 8), (6, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 33, 283273, 4346505, 37513, 2185, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [20], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [], [7], [], [10], [], [], [15], [15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6], [2, 3, 4], [10, 13], [7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20], [0, 1, 5]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0064


open D0064
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0064
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0065
namespace D0065
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 16), (2, 3), (2, 10), (2, 13), (3, 4), (3, 13), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 12), (6, 7), (6, 11), (6, 12), (7, 8), (7, 11), (8, 9), (8, 11), (8, 15), (9, 15), (9, 16), (10, 13), (10, 15), (10, 16), (11, 12), (11, 13), (11, 14), (11, 15), (12, 14), (13, 14), (13, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [22, 24, 25], [[22, 24, 25]]⟩,
  ⟨[], 1, [26, 37], [[25, 26, 37]]⟩,
  ⟨[(1, 3)], 1, [23, 33], [[23, 24, 33]]⟩,
  ⟨[(1, 4)], 1, [28, 29], [[28, 29, 37]]⟩,
  ⟨[(1, 5)], 2, [27, 31], [[31, 33, 36], [27, 28, 36]]⟩,
  ⟨[(2, 5)], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(1, 4)], 2, [0, 4], [[4, 5, 29], [0, 2, 5]]⟩,
  ⟨[(1, 4)], 2, [3, 8], [[3, 4, 7], [7, 8, 27]]⟩,
  ⟨[(2, 5)], 1, [32, 35], [[31, 32, 35]]⟩,
  ⟨[(2, 5)], 2, [6, 11], [[6, 8, 10], [10, 11, 35]]⟩,
  ⟨[(2, 6)], 1, [30, 34], [[30, 32, 34]]⟩,
  ⟨[(2, 6)], 2, [9, 13], [[9, 11, 14], [13, 14, 34]]⟩,
  ⟨[(3, 7)], 1, [20, 21], [[20, 21, 23]]⟩,
  ⟨[(2, 7)], 2, [17, 19], [[17, 18, 21], [18, 19, 30]]⟩,
  ⟨[(3, 7)], 2, [12, 15], [[15, 16, 19], [12, 13, 16]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 299593, 8777, 265, 2121, 17994313, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [14], [], [11], [], [], [8], [], [], [], [5], [], [1], [], [], [0, 1], [], [2], [], [2, 4], [], [21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19], [13, 14], [0, 1, 3], [0, 1, 3, 5, 6, 7, 8, 9, 10], [0, 1, 3, 5, 6, 7], [2, 4, 19], [5, 6], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0065


open D0065
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0065
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0066
namespace D0066
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 15), (1, 2), (1, 15), (1, 16), (2, 3), (2, 14), (2, 16), (3, 4), (3, 14), (4, 5), (4, 10), (4, 14), (5, 6), (5, 10), (6, 7), (6, 10), (6, 12), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 11), (9, 13), (9, 15), (10, 11), (10, 12), (10, 13), (10, 14), (11, 12), (11, 13), (13, 14), (13, 15), (13, 16), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [25, 34], [[25, 26, 34]]⟩,
  ⟨[], 1, [35, 37], [[34, 35, 37]]⟩,
  ⟨[(0, 2)], 2, [0, 5], [[4, 5, 37], [0, 2, 4]]⟩,
  ⟨[(0, 3)], 1, [33, 36], [[33, 35, 36]]⟩,
  ⟨[(1, 4)], 1, [24, 32], [[24, 25, 32]]⟩,
  ⟨[(3, 4)], 2, [27, 30], [[29, 30, 33], [27, 29, 32]]⟩,
  ⟨[(3, 5)], 1, [21, 22], [[21, 22, 24]]⟩,
  ⟨[(4, 5)], 2, [23, 28], [[27, 28, 31], [22, 23, 31]]⟩,
  ⟨[(0, 5), (1, 6)], 2, [3, 7], [[3, 5, 8], [7, 8, 36]]⟩,
  ⟨[(3, 6)], 1, [12, 13], [[12, 13, 30]]⟩,
  ⟨[(3, 6)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(1, 7)], 1, [17, 18], [[17, 18, 28]]⟩,
  ⟨[(3, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 2), (1, 5), (2, 6), (3, 5), (4, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4681, 4803145, 281161, 36260425, 137, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [18], [], [], [], [8], [], [5], [], [], [5, 6], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [12], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 10, 11], [2, 3, 4], [0, 1, 2, 3, 4, 10, 11, 12, 14, 15], [5, 6, 7], [0, 1, 11], [12, 15], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [8, 9], [17, 18]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0066


open D0066
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0066
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0069
namespace D0069
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 13), (3, 15), (4, 5), (4, 10), (4, 13), (5, 6), (5, 10), (6, 7), (6, 10), (6, 12), (7, 8), (7, 12), (8, 9), (8, 11), (8, 12), (9, 11), (9, 14), (9, 16), (10, 11), (10, 12), (10, 13), (10, 14), (11, 12), (11, 14), (13, 14), (13, 15), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [25, 36], [[25, 26, 36]]⟩,
  ⟨[(0, 2)], 2, [4, 35], [[4, 5, 37], [35, 36, 37]]⟩,
  ⟨[], 1, [33, 34], [[33, 34, 35]]⟩,
  ⟨[(3, 4)], 1, [29, 30], [[29, 30, 33]]⟩,
  ⟨[(0, 4)], 2, [24, 27], [[27, 30, 32], [24, 25, 32]]⟩,
  ⟨[(3, 5)], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(2, 5)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(0, 5), (2, 6)], 2, [8, 12], [[12, 13, 29], [8, 9, 13]]⟩,
  ⟨[(3, 6)], 1, [28, 31], [[27, 28, 31]]⟩,
  ⟨[(4, 6)], 2, [21, 23], [[22, 23, 31], [21, 22, 24]]⟩,
  ⟨[(4, 7)], 1, [17, 18], [[17, 18, 28]]⟩,
  ⟨[(3, 8)], 2, [11, 14], [[11, 12, 15], [14, 15, 17]]⟩,
  ⟨[(3, 7), (4, 8)], 2, [16, 19], [[19, 20, 23], [16, 18, 20]]⟩,
  ⟨[(0, 1), (3, 5), (4, 5), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4425, 4802889, 280905, 585, 36260169, 17, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [20], [], [11], [], [], [10, 11], [], [], [9], [], [2], [], [2, 3], [], [], [1], [], [], [0, 1], [6], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 7], [2, 3, 4], [8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 13, 14], [0, 1, 5], [6, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [17, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0069


open D0069
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0069
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0070
namespace D0070
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 13), (1, 16), (2, 3), (2, 13), (2, 14), (3, 4), (3, 14), (4, 5), (4, 12), (4, 14), (5, 6), (5, 10), (5, 12), (6, 7), (6, 10), (7, 8), (7, 10), (7, 11), (8, 9), (8, 11), (9, 11), (9, 15), (9, 16), (10, 11), (10, 12), (10, 15), (11, 15), (12, 14), (12, 15), (13, 14), (13, 15), (13, 16), (14, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [7, 8, 33], [[7, 8, 33]]⟩,
  ⟨[], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(0, 3)], 1, [3, 4], [[3, 4, 7]]⟩,
  ⟨[(2, 3)], 2, [5, 37], [[34, 35, 37], [4, 5, 35]]⟩,
  ⟨[(3, 4)], 1, [0, 2], [[0, 2, 5]]⟩,
  ⟨[], 1, [26], [[1, 2, 26]]⟩,
  ⟨[(3, 4)], 2, [25], [[25, 26, 37]]⟩,
  ⟨[(0, 4)], 1, [31, 32], [[31, 32, 36]]⟩,
  ⟨[(1, 5)], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 5)], 2, [9, 12], [[12, 13, 31], [9, 10, 13]]⟩,
  ⟨[(1, 6)], 1, [28, 29], [[28, 29, 32]]⟩,
  ⟨[(0, 6)], 2, [24, 27], [[27, 29, 30], [24, 25, 30]]⟩,
  ⟨[(0, 6), (1, 7)], 2, [11, 15], [[15, 16, 28], [11, 12, 16]]⟩,
  ⟨[(1, 7)], 1, [20, 21], [[20, 21, 27]]⟩,
  ⟨[(1, 8)], 2, [14, 17], [[17, 18, 20], [14, 15, 18]]⟩,
  ⟨[(0, 7), (1, 8)], 2, [19, 22], [[22, 23, 24], [19, 21, 23]]⟩,
  ⟨[(0, 3), (1, 2), (2, 4), (3, 5), (4, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[35401, 2247241, 4681, 17, 265, 38423113, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [16], [], [19], [], [], [12], [], [], [11, 12], [], [], [6], [], [3], [], [2, 3], [], [], [1], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [2, 3, 4], [5, 6], [0, 1, 2, 3, 4, 7, 8], [0, 1, 8], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [19, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0070


open D0070
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0070
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0072
namespace D0072
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 13), (1, 2), (1, 10), (1, 13), (2, 3), (2, 10), (2, 12), (3, 4), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (5, 15), (6, 7), (6, 14), (6, 15), (7, 8), (7, 14), (7, 17), (8, 9), (8, 17), (9, 13), (9, 16), (9, 17), (10, 11), (10, 12), (10, 13), (11, 12), (11, 13), (11, 15), (13, 15), (13, 16), (14, 15), (14, 16), (14, 17), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [17, 18, 21], [[17, 18, 21]]⟩,
  ⟨[], 1, [22, 38], [[21, 22, 38]]⟩,
  ⟨[(1, 3)], 1, [19, 36], [[18, 19, 36]]⟩,
  ⟨[(1, 3)], 2, [39, 40], [[36, 37, 39], [37, 38, 40]]⟩,
  ⟨[(3, 4)], 1, [34, 35], [[34, 35, 39]]⟩,
  ⟨[(3, 4)], 2, [25, 27], [[25, 26, 35], [26, 27, 40]]⟩,
  ⟨[(1, 5)], 1, [14, 16], [[14, 16, 19]]⟩,
  ⟨[(3, 5)], 2, [15, 32], [[32, 33, 34], [15, 16, 33]]⟩,
  ⟨[(4, 6)], 1, [2], [[1, 2, 25]]⟩,
  ⟨[(4, 6)], 1, [28, 30], [[28, 30, 32]]⟩,
  ⟨[(4, 6)], 2, [0, 4], [[4, 5, 30], [0, 2, 5]]⟩,
  ⟨[], 1, [3, 7], [[3, 4, 7]]⟩,
  ⟨[(4, 7)], 2, [8, 31], [[7, 8, 29], [28, 29, 31]]⟩,
  ⟨[(5, 7)], 2, [11, 13], [[12, 13, 31], [11, 12, 15]]⟩,
  ⟨[(1, 7), (2, 8)], 2, [20, 23], [[23, 24, 27], [20, 22, 24]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [6, 9], [[9, 10, 13], [6, 8, 10]]⟩,
  ⟨[(0, 6), (1, 4), (2, 7), (3, 8), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4681, 265, 4, 281161, 68169, 76696137, 4344393],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [10], [], [8], [], [], [1], [], [], [0, 1], [], [5], [], [], [], [15], [], [23], [], [], [3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [2, 3], [0, 1, 4, 6, 7, 8], [6, 8], [9, 10], [0, 1, 4], [0, 1, 4, 6, 7, 8, 9, 10, 11], [5, 14], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [15, 21], [2, 3, 17, 20, 22, 23], [22, 23], [2, 3, 15, 17, 19, 20, 21, 22, 23], [2, 3, 17]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0072


open D0072
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0072
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0271
namespace D0271
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 14), (1, 15), (2, 3), (2, 11), (2, 15), (3, 4), (3, 11), (4, 5), (4, 11), (4, 12), (5, 6), (5, 12), (6, 7), (6, 10), (6, 12), (7, 8), (7, 10), (8, 9), (8, 10), (8, 13), (8, 16), (9, 13), (9, 14), (10, 12), (10, 16), (11, 12), (11, 15), (12, 15), (12, 16), (13, 14), (13, 15), (13, 16), (14, 15), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[(0, 2)], 1, [25, 33], [[25, 26, 33]]⟩,
  ⟨[(0, 2)], 2, [5, 34], [[33, 34, 36], [4, 5, 36]]⟩,
  ⟨[(0, 3)], 1, [21, 23], [[21, 23, 25]]⟩,
  ⟨[(0, 3)], 2, [24, 37], [[23, 24, 35], [34, 35, 37]]⟩,
  ⟨[(3, 4)], 1, [22, 28], [[22, 24, 28]]⟩,
  ⟨[(3, 4)], 2, [27, 31], [[27, 28, 32], [31, 32, 37]]⟩,
  ⟨[(2, 5)], 1, [3, 8], [[3, 5, 8]]⟩,
  ⟨[(2, 5)], 2, [7, 29], [[29, 30, 31], [7, 8, 30]]⟩,
  ⟨[], 1, [12, 13], [[12, 13, 29]]⟩,
  ⟨[(5, 7)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(5, 7)], 1, [11, 15], [[11, 13, 15]]⟩,
  ⟨[(4, 7)], 2, [14, 17], [[14, 15, 18], [17, 18, 27]]⟩,
  ⟨[(3, 7)], 2, [16, 19], [[19, 20, 22], [16, 17, 20]]⟩,
  ⟨[(0, 1), (1, 2), (2, 6), (3, 5), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[150089, 137, 8777, 8997449, 4, 33, 17386057],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [20], [], [], [], [10], [], [6], [], [5, 6], [], [], [4], [], [], [2, 4], [], [1], [], [0, 1], [], [], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4], [0, 1, 13], [5, 6, 7], [9, 10], [5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [14], [18, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0271


open D0271
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D0271
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1568
namespace D1568
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 14), (1, 2), (1, 12), (1, 14), (2, 3), (2, 12), (3, 4), (3, 12), (3, 15), (4, 5), (4, 15), (5, 6), (5, 10), (5, 11), (5, 15), (6, 7), (6, 11), (7, 8), (7, 11), (7, 13), (8, 9), (8, 13), (8, 16), (9, 14), (9, 16), (10, 11), (10, 12), (10, 13), (10, 15), (11, 13), (12, 13), (12, 14), (12, 15), (12, 16), (13, 16), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [27, 29, 31], [[27, 29, 31]]⟩,
  ⟨[(1, 2)], 1, [28, 32], [[28, 29, 32]]⟩,
  ⟨[], 1, [35, 36], [[32, 35, 36]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 36]]⟩,
  ⟨[(1, 5)], 2, [19, 20], [[20, 21, 31], [19, 21, 23]]⟩,
  ⟨[(0, 5)], 1, [14, 15], [[14, 15, 27]]⟩,
  ⟨[(0, 5)], 2, [13, 17], [[13, 15, 18], [17, 18, 20]]⟩,
  ⟨[(1, 6)], 1, [22, 26], [[22, 24, 26]]⟩,
  ⟨[(3, 6)], 2, [25, 33], [[25, 26, 37], [33, 35, 37]]⟩,
  ⟨[(6, 7)], 1, [2], [[1, 2, 25]]⟩,
  ⟨[], 2, [0, 4], [[0, 2, 5], [4, 5, 33]]⟩,
  ⟨[(0, 6), (2, 7)], 2, [16, 34], [[28, 30, 34], [14, 16, 30]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 34]]⟩,
  ⟨[(6, 7)], 2, [8, 11], [[11, 12, 16], [8, 10, 12]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(1, 7), (2, 8), (3, 8), (4, 6), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[18761, 35145, 17, 2238793, 4, 1097, 17443145],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [7], [], [1], [], [0, 1], [], [], [3], [], [], [], [2, 3], [], [13], [], [13, 14], [], [], [17], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [12], [15], [0, 1, 2, 3, 4, 5, 6], [13, 14, 15, 16, 21], [2, 3, 6], [13, 14, 16], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16, 20, 21], [7, 8], [0, 1, 4], [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16, 17, 18, 19, 20, 21], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1568


open D1568
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
theorem good : Good gs := routing.layout
theorem perm : disjoint net = true := routing.switches
theorem v0 : Verified gs net init 0 init := start gs net init
theorem step7 : checkChunk gs net (validMask gs) 7 init = true := by decide +kernel
theorem v7 : Verified gs net init 7 (validMask gs) :=
  chunk_verified (n:=7) good perm v0 step7
theorem result : Certified patch 7 := DFlat.Cache.certify LocalDB.valid program_ok routing v7
#print axioms result
end Bench.D1568
end
