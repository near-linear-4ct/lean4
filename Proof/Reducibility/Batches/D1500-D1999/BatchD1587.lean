import Routes10
import Snapshot
import LocalDB

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D1587
namespace D1587
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 17), (1, 2), (1, 15), (1, 17), (2, 3), (2, 11), (2, 15), (3, 4), (3, 11), (3, 13), (4, 5), (4, 13), (4, 16), (5, 6), (5, 12), (5, 16), (6, 7), (6, 12), (7, 8), (7, 10), (7, 12), (8, 9), (8, 10), (9, 10), (9, 17), (10, 12), (10, 14), (10, 15), (10, 16), (10, 17), (11, 13), (11, 14), (11, 15), (12, 16), (13, 14), (13, 16), (14, 15), (14, 16), (15, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [32, 33, 36], [[32, 33, 36]]⟩,
  ⟨[], 1, [37, 39], [[36, 37, 39]]⟩,
  ⟨[(2, 3)], 1, [13, 14], [[13, 14, 37]]⟩,
  ⟨[(0, 4)], 2, [9, 10], [[10, 11, 32], [9, 11, 13]]⟩,
  ⟨[(1, 4)], 1, [34, 38], [[33, 34, 38]]⟩,
  ⟨[(2, 4)], 2, [29, 30], [[28, 30, 39], [28, 29, 38]]⟩,
  ⟨[(4, 5)], 1, [31, 40], [[29, 31, 40]]⟩,
  ⟨[], 1, [4, 5], [[4, 5, 40]]⟩,
  ⟨[(2, 7)], 2, [3, 7], [[3, 4, 8], [7, 8, 34]]⟩,
  ⟨[(1, 6)], 2, [6], [[6, 7, 10]]⟩,
  ⟨[(5, 6)], 1, [25, 26], [[25, 26, 31]]⟩,
  ⟨[], 1, [2], [[1, 2, 26]]⟩,
  ⟨[(2, 6)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(4, 6)], 1, [27, 35], [[27, 30, 35]]⟩,
  ⟨[(0, 6)], 2, [12, 16], [[16, 17, 35], [12, 14, 17]]⟩,
  ⟨[], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(0, 7)], 2, [18, 21], [[18, 19, 22], [21, 22, 27]]⟩,
  ⟨[(2, 7)], 2, [20, 23], [[20, 21, 24], [23, 24, 25]]⟩,
  ⟨[(0, 4), (2, 5), (4, 6), (5, 6)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2396745, 137, 70217, 2121, 270832201, 17, 16969, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [8], [], [], [12], [], [11], [], [], [20], [], [], [], [6], [], [4], [], [], [2, 4], [], [0], [0, 1], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4], [], [2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [11, 19], [2, 3, 4, 5, 6, 7, 11, 16, 19, 20, 21, 22, 23], [12, 13], [5, 6], [2, 3, 4, 5, 6, 7, 16, 20, 21, 22], [20, 21], [2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 18, 19, 20, 21, 22, 23], [2, 3, 4, 5, 6, 7, 16], [8, 14]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D1587


open D1587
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
end Bench.D1587
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D2839
namespace D2839
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 10), (0, 11), (1, 2), (1, 10), (2, 3), (2, 10), (2, 14), (3, 4), (3, 14), (4, 5), (4, 13), (4, 14), (5, 6), (5, 13), (6, 7), (6, 12), (6, 13), (6, 16), (7, 8), (7, 16), (8, 9), (8, 11), (8, 16), (9, 11), (10, 11), (10, 14), (10, 15), (11, 12), (11, 15), (11, 16), (12, 13), (12, 15), (12, 16), (13, 14), (13, 15), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [26, 28, 30], [[26, 28, 30]]⟩,
  ⟨[], 1, [29, 33], [[29, 30, 33]]⟩,
  ⟨[(1, 3)], 1, [27, 37], [[27, 28, 37]]⟩,
  ⟨[(1, 3)], 2, [32, 35], [[35, 36, 37], [32, 33, 36]]⟩,
  ⟨[(2, 4)], 1, [31, 34], [[29, 31, 34]]⟩,
  ⟨[(3, 4)], 2, [18, 19], [[17, 19, 34], [17, 18, 32]]⟩,
  ⟨[], 1, [16, 21], [[16, 19, 21]]⟩,
  ⟨[(3, 5)], 2, [20, 23], [[20, 21, 24], [23, 24, 31]]⟩,
  ⟨[], 1, [22, 25], [[22, 23, 25]]⟩,
  ⟨[], 1, [3], [[1, 3, 25]]⟩,
  ⟨[(0, 6)], 2, [2], [[2, 3, 26]]⟩,
  ⟨[], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(1, 6)], 2, [4, 8], [[7, 8, 27], [4, 5, 7]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(2, 7)], 2, [9, 12], [[9, 10, 13], [12, 13, 35]]⟩,
  ⟨[(4, 7)], 2, [11, 14], [[14, 15, 18], [11, 12, 15]]⟩,
  ⟨[(0, 1), (1, 6), (3, 4), (4, 7), (5, 8), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[4, 8, 150097, 4689, 273, 268435460, 543313],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [7], [], [6, 7], [], [], [4], [], [], [2, 4], [], [1], [], [], [0, 1], [], [], [13], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [8], [5, 6, 7], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 17, 18, 19, 20, 21], [8, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21], [0, 1, 15], [0, 1, 2, 3, 4, 5, 6, 7, 15, 17, 18, 19], [14], [2, 3, 4], [2, 3, 4, 5, 6, 7, 17, 19], [5, 6, 7, 19]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D2839


open D2839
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
end Bench.D2839
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0013
namespace D0013
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 11), (1, 2), (1, 10), (1, 11), (1, 13), (2, 3), (2, 10), (2, 17), (3, 4), (3, 17), (4, 5), (4, 12), (4, 17), (5, 6), (5, 12), (5, 13), (5, 14), (6, 7), (6, 14), (6, 15), (7, 8), (7, 15), (8, 9), (8, 15), (8, 16), (9, 11), (9, 16), (10, 12), (10, 13), (10, 17), (11, 13), (11, 14), (11, 16), (12, 13), (12, 17), (13, 14), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 27], [[1, 2, 27]]⟩,
  ⟨[], 1, [28, 34], [[27, 28, 34]]⟩,
  ⟨[], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(2, 3)], 1, [32, 37], [[32, 33, 37]]⟩,
  ⟨[(0, 4)], 2, [0, 6], [[5, 6, 32], [0, 2, 5]]⟩,
  ⟨[(0, 4)], 1, [17, 18], [[17, 18, 37]]⟩,
  ⟨[(4, 5)], 1, [16, 35], [[16, 17, 35]]⟩,
  ⟨[(0, 5)], 2, [4, 29], [[29, 30, 35], [4, 6, 30]]⟩,
  ⟨[], 1, [31, 36], [[29, 31, 36]]⟩,
  ⟨[(0, 6)], 2, [12, 14], [[13, 14, 36], [12, 13, 16]]⟩,
  ⟨[(0, 6), (5, 7)], 2, [3, 9], [[3, 4, 8], [8, 9, 31]]⟩,
  ⟨[(2, 7)], 1, [38, 40], [[38, 39, 40]]⟩,
  ⟨[(1, 7)], 2, [24, 25], [[24, 26, 28], [25, 26, 40]]⟩,
  ⟨[(2, 7), (5, 8)], 2, [7, 10], [[7, 9, 11], [10, 11, 14]]⟩,
  ⟨[(1, 7), (4, 8)], 2, [15, 21], [[15, 18, 20], [20, 21, 38]]⟩,
  ⟨[(5, 7)], 2, [19, 22], [[19, 21, 23], [22, 23, 25]]⟩,
  ⟨[(0, 3), (1, 6), (2, 6), (3, 4), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 4, 9353, 65, 267401, 2135177, 71865481, 521],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [19], [], [], [9], [], [], [4], [], [], [4, 5], [], [12], [4, 5, 9, 10, 11, 12, 13, 14, 15, 16], [], [], [2], [], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [6], [4, 5, 9, 10, 11, 13], [15], [9, 10], [18, 19], [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [4, 5, 9, 10, 11, 13, 14, 15], [4, 5, 11], [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17], [2, 3], [0, 1, 2, 3, 7, 8], [0, 1, 7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0013


open D0013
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
end Bench.D0013
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0050
namespace D0050
noncomputable def patch : Patch := ⟨10, 8, [(0, 1), (0, 9), (0, 12), (1, 2), (1, 11), (1, 12), (2, 3), (2, 11), (2, 13), (3, 4), (3, 13), (4, 5), (4, 13), (4, 15), (5, 6), (5, 14), (5, 15), (5, 16), (6, 7), (6, 10), (6, 14), (7, 8), (7, 10), (8, 9), (8, 10), (8, 17), (9, 12), (9, 16), (9, 17), (10, 14), (10, 17), (11, 12), (11, 13), (11, 15), (11, 16), (12, 16), (13, 15), (14, 16), (14, 17), (15, 16), (16, 17)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[], 1, [27, 35], [[26, 27, 35]]⟩,
  ⟨[(0, 2)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 2, [4, 34], [[4, 5, 31], [31, 34, 35]]⟩,
  ⟨[], 1, [33, 39], [[33, 34, 39]]⟩,
  ⟨[(3, 4)], 1, [32, 36], [[32, 33, 36]]⟩,
  ⟨[(4, 5)], 1, [7, 8], [[7, 8, 32]]⟩,
  ⟨[], 1, [6, 10], [[6, 8, 10]]⟩,
  ⟨[(4, 6)], 2, [9, 13], [[9, 10, 12], [12, 13, 36]]⟩,
  ⟨[(3, 6)], 2, [11, 17], [[16, 17, 39], [11, 13, 16]]⟩,
  ⟨[(2, 6), (5, 7)], 2, [3], [[3, 4, 7]]⟩,
  ⟨[(1, 6)], 1, [28, 40], [[27, 28, 40]]⟩,
  ⟨[(5, 6)], 2, [15, 38], [[37, 38, 40], [15, 17, 37]]⟩,
  ⟨[(5, 7)], 1, [23, 25], [[23, 25, 28]]⟩,
  ⟨[(5, 7)], 2, [24, 29], [[29, 30, 38], [24, 25, 30]]⟩,
  ⟨[(6, 7)], 2, [14, 19], [[19, 20, 29], [14, 15, 20]]⟩,
  ⟨[(6, 7)], 2, [18, 21], [[18, 19, 22], [21, 22, 24]]⟩,
  ⟨[(2, 4), (5, 6), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[543305, 17, 4, 265, 35401, 8777, 133705, 35932745],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [], [], [], [21], [], [10], [], [], [15], [], [13, 15], [], [], [], [12], [], [], [], [3], [], [0], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [6], [2, 3], [0, 1, 5], [19, 21], [10, 16], [10, 13, 14, 15, 16, 17], [10, 11, 12, 13, 14, 15, 16, 17, 18], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [13, 14, 15], [8], [0, 1, 2, 3, 4, 5], [11, 12], [0, 1, 2, 3, 4, 5, 7, 8]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0050


open D0050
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
end Bench.D0050
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0056
namespace D0056
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 16), (2, 3), (2, 10), (3, 4), (3, 10), (3, 13), (4, 5), (4, 13), (5, 6), (5, 13), (5, 14), (5, 15), (6, 7), (6, 15), (7, 8), (7, 11), (7, 12), (7, 15), (8, 9), (8, 12), (9, 12), (9, 16), (10, 11), (10, 13), (10, 14), (10, 16), (11, 12), (11, 14), (11, 15), (11, 16), (12, 16), (13, 14), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 30], [[4, 5, 30]]⟩,
  ⟨[(0, 3)], 1, [25, 35], [[25, 26, 35]]⟩,
  ⟨[(0, 3)], 2, [27, 31], [[27, 30, 34], [31, 34, 35]]⟩,
  ⟨[(0, 4)], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[(0, 4)], 2, [19, 20], [[19, 21, 24], [20, 21, 31]]⟩,
  ⟨[(3, 5)], 1, [29, 32], [[27, 29, 32]]⟩,
  ⟨[(3, 5)], 2, [22, 37], [[32, 33, 37], [20, 22, 33]]⟩,
  ⟨[(5, 6)], 1, [17, 18], [[17, 18, 22]]⟩,
  ⟨[(5, 6)], 2, [13, 15], [[15, 16, 37], [13, 16, 18]]⟩,
  ⟨[(3, 6)], 2, [14, 28], [[14, 15, 36], [28, 29, 36]]⟩,
  ⟨[], 1, [9, 10], [[9, 10, 28]]⟩,
  ⟨[(2, 8)], 2, [3, 6], [[6, 7, 9], [3, 4, 7]]⟩,
  ⟨[(2, 7), (6, 8)], 2, [8, 11], [[8, 10, 12], [11, 12, 14]]⟩,
  ⟨[(0, 1), (1, 2), (2, 6), (3, 7), (4, 8), (5, 7), (6, 7), (7, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 1190217, 2238793, 1097, 35145, 67913, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [20], [], [3], [], [2, 3], [], [], [0], [], [0, 1], [], [], [], [8], [], [], [], [8, 9], [], [13], [13, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [2, 3, 4], [0, 1, 2, 3, 4, 5, 6], [19, 20], [14], [7, 8, 9, 10, 11], [8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 19, 20], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20], [0, 1, 5], [7]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0056


open D0056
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
end Bench.D0056
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0057
namespace D0057
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 13), (1, 14), (1, 16), (2, 3), (2, 10), (3, 4), (3, 10), (3, 12), (4, 5), (4, 12), (5, 6), (5, 11), (5, 12), (6, 7), (6, 11), (7, 8), (7, 11), (7, 15), (8, 9), (8, 15), (9, 15), (9, 16), (10, 12), (10, 13), (11, 12), (11, 13), (11, 14), (11, 15), (12, 13), (13, 14), (14, 15), (14, 16), (15, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 7], [[0, 2, 7]]⟩,
  ⟨[], 1, [6, 36], [[6, 7, 36]]⟩,
  ⟨[(0, 2)], 2, [25, 35], [[25, 26, 37], [35, 36, 37]]⟩,
  ⟨[(0, 3)], 1, [5, 34], [[5, 6, 34]]⟩,
  ⟨[(0, 3)], 2, [30, 32], [[30, 31, 34], [31, 32, 35]]⟩,
  ⟨[(3, 4)], 1, [29, 33], [[29, 30, 33]]⟩,
  ⟨[(0, 4)], 2, [4, 27], [[4, 5, 28], [27, 28, 33]]⟩,
  ⟨[(0, 5)], 1, [16, 17], [[16, 17, 29]]⟩,
  ⟨[(5, 6)], 1, [15, 19], [[15, 16, 19]]⟩,
  ⟨[(3, 6)], 2, [18, 22], [[18, 19, 21], [21, 22, 32]]⟩,
  ⟨[(2, 6)], 2, [20, 23], [[20, 22, 24], [23, 24, 25]]⟩,
  ⟨[(0, 7)], 1, [11, 12], [[11, 12, 27]]⟩,
  ⟨[(4, 8)], 2, [3, 8], [[8, 9, 11], [3, 4, 9]]⟩,
  ⟨[(4, 7), (5, 8)], 2, [10, 13], [[10, 12, 14], [13, 14, 17]]⟩,
  ⟨[(0, 1), (1, 4), (2, 5), (3, 7), (4, 8), (5, 7), (6, 7)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 75017, 4361, 33, 65, 4498697, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [], [20], [], [3], [], [2, 3], [], [], [0], [], [], [0, 1], [], [9], [], [7, 9], [], [], [5], [5, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [2, 3, 4], [11], [0, 1, 10], [0, 1, 2, 3, 4, 10, 11, 12, 13], [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 16], [7, 8, 9], [2, 3, 4, 11, 12], [16], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [19, 20], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0057


open D0057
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
end Bench.D0057
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0059
namespace D0059
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 10), (1, 13), (1, 16), (2, 3), (2, 10), (2, 12), (3, 4), (3, 12), (4, 5), (4, 11), (4, 12), (5, 6), (5, 11), (5, 15), (6, 7), (6, 15), (7, 8), (7, 14), (7, 15), (8, 9), (8, 14), (9, 14), (9, 16), (10, 11), (10, 12), (10, 13), (10, 15), (11, 12), (11, 15), (13, 14), (13, 15), (13, 16), (14, 15), (14, 16)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 26], [[1, 2, 26]]⟩,
  ⟨[(0, 1)], 1, [0, 6], [[0, 2, 6]]⟩,
  ⟨[], 1, [5, 35], [[5, 6, 35]]⟩,
  ⟨[(0, 2)], 2, [25, 33], [[33, 35, 37], [25, 26, 37]]⟩,
  ⟨[], 1, [34, 36], [[33, 34, 36]]⟩,
  ⟨[(0, 4)], 2, [4, 30], [[29, 30, 34], [4, 5, 29]]⟩,
  ⟨[], 1, [27, 32], [[27, 30, 32]]⟩,
  ⟨[(4, 5)], 1, [28, 31], [[27, 28, 31]]⟩,
  ⟨[(3, 6)], 2, [3, 9], [[8, 9, 28], [3, 4, 8]]⟩,
  ⟨[(3, 6)], 1, [13, 14], [[13, 14, 31]]⟩,
  ⟨[(3, 6)], 2, [7, 10], [[10, 11, 14], [7, 9, 11]]⟩,
  ⟨[(3, 6), (4, 7)], 2, [12, 17], [[12, 13, 16], [16, 17, 32]]⟩,
  ⟨[(0, 7)], 1, [21, 22], [[21, 22, 36]]⟩,
  ⟨[(2, 8)], 2, [20, 23], [[20, 21, 24], [23, 24, 25]]⟩,
  ⟨[(0, 7), (2, 8)], 2, [15, 18], [[15, 17, 19], [18, 19, 22]]⟩,
  ⟨[(0, 1), (1, 5), (2, 3), (3, 4), (4, 6), (5, 7), (6, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[17, 9353, 521, 33, 2397321, 136329, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [20], [], [11], [], [], [8], [], [], [7, 8], [], [5], [], [], [0], [], [], [0, 1], [], [2], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [7, 8, 9, 10, 11, 12], [10, 11], [15], [5, 6, 7, 8, 9, 10, 11, 12, 13], [7, 8, 9], [5, 6], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [19, 20], [0, 1, 4], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0059


open D0059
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
end Bench.D0059
end
section

open DFlat DFlat.Slice DFlat.Trit DFlat.Trace Wires10 Routes10
namespace Bench.D0063
namespace D0063
noncomputable def patch : Patch := ⟨10, 7, [(0, 1), (0, 9), (0, 16), (1, 2), (1, 13), (1, 15), (1, 16), (2, 3), (2, 15), (3, 4), (3, 11), (3, 15), (4, 5), (4, 11), (4, 12), (5, 6), (5, 12), (6, 7), (6, 12), (6, 14), (7, 8), (7, 10), (7, 14), (8, 9), (8, 10), (9, 10), (9, 16), (10, 13), (10, 14), (10, 16), (11, 12), (11, 14), (11, 15), (12, 14), (13, 14), (13, 15), (13, 16), (14, 15)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [34, 35, 37], [[34, 35, 37]]⟩,
  ⟨[(0, 2)], 1, [27, 28], [[27, 28, 34]]⟩,
  ⟨[(2, 3)], 1, [29, 36], [[27, 29, 36]]⟩,
  ⟨[(1, 3)], 2, [5, 6], [[4, 5, 35], [4, 6, 36]]⟩,
  ⟨[], 1, [0, 2], [[0, 2, 6]]⟩,
  ⟨[], 1, [26], [[1, 2, 26]]⟩,
  ⟨[(1, 4)], 2, [25], [[25, 26, 29]]⟩,
  ⟨[], 1, [23, 24], [[23, 24, 25]]⟩,
  ⟨[(2, 4)], 2, [20, 22], [[20, 21, 24], [21, 22, 28]]⟩,
  ⟨[(0, 5)], 1, [31, 32], [[31, 32, 37]]⟩,
  ⟨[(5, 6)], 1, [30, 33], [[30, 31, 33]]⟩,
  ⟨[(0, 6)], 2, [17, 18], [[18, 19, 33], [17, 19, 22]]⟩,
  ⟨[(5, 7)], 1, [10, 11], [[10, 11, 32]]⟩,
  ⟨[(0, 8)], 2, [9, 14], [[9, 10, 13], [13, 14, 30]]⟩,
  ⟨[(0, 7), (3, 8)], 2, [3, 7], [[3, 5, 8], [7, 8, 11]]⟩,
  ⟨[(3, 7), (5, 8)], 2, [12, 15], [[12, 14, 16], [15, 16, 18]]⟩,
  ⟨[(0, 1), (1, 3), (2, 5), (4, 7), (5, 8)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[2265737, 1161, 17033, 17, 561801, 33, 4],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], [], [], [], [], [16], [], [2], [], [], [2, 3], [], [4], [], [], [0], [], [0, 1], [], [], [], [8], [], [11], [11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 17, 20, 21], [8, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21], [4, 5], [0, 1, 4, 5, 7, 9], [2, 3, 6], [0, 1, 7], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 17, 21], [17], [16, 18], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0063


open D0063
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
end Bench.D0063
end
