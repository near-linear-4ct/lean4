import DFlat.Generic.Exact
open DFlat.Trit DFlat.Trace
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace DFlat.Frontiers

namespace D0000
def patch : Patch := ⟨6, 4, [(0, 1), (0, 5), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (3, 4), (3, 6), (4, 5), (4, 6), (4, 9), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8), (7, 9), (8, 9)]⟩
def events : List Event := [
  ⟨[], 0, [2, 14], [[1, 2, 14]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[], 1, [4, 18], [[4, 5, 18]]⟩,
  ⟨[(0, 2)], 2, [15, 19], [[18, 19, 20], [14, 15, 20]]⟩,
  ⟨[(2, 3)], 1, [11, 13], [[11, 13, 15]]⟩,
  ⟨[(2, 3)], 2, [12, 16], [[12, 13, 17], [16, 17, 19]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 4, 8], [7, 8, 16]]⟩,
  ⟨[(0, 3)], 2, [6, 9], [[9, 10, 12], [6, 7, 10]]⟩,
  ⟨[(0, 1), (2, 3), (3, 4)], 0, [], []⟩]
def basis : Basis := ⟨[137, 17, 4, 8777],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [], [], [], [10], [], [], [2], [], [1], [], [0, 1], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6], [2, 3], [0, 1, 4], [9, 10], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 7, 9, 10]]⟩
theorem steps_ok : legal empty events := by decide +kernel
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0000

namespace D0001
def patch : Patch := ⟨7, 4, [(0, 1), (0, 6), (0, 7), (1, 2), (1, 7), (1, 10), (2, 3), (2, 9), (2, 10), (3, 4), (3, 9), (4, 5), (4, 8), (4, 9), (5, 6), (5, 8), (6, 7), (6, 8), (7, 8), (7, 10), (8, 9), (8, 10), (9, 10)]⟩
def events : List Event := [
  ⟨[], 0, [2, 16], [[1, 2, 16]]⟩,
  ⟨[(0, 1)], 1, [0, 4], [[0, 2, 4]]⟩,
  ⟨[], 1, [5, 19], [[4, 5, 19]]⟩,
  ⟨[(0, 2)], 2, [17, 21], [[18, 19, 21], [16, 17, 18]]⟩,
  ⟨[], 1, [20, 22], [[20, 21, 22]]⟩,
  ⟨[(0, 3)], 2, [3, 7], [[3, 5, 8], [7, 8, 22]]⟩,
  ⟨[(2, 4)], 1, [14, 15], [[14, 15, 17]]⟩,
  ⟨[(0, 4)], 2, [11, 13], [[11, 12, 15], [12, 13, 20]]⟩,
  ⟨[(2, 4)], 2, [6, 9], [[6, 7, 10], [9, 10, 13]]⟩,
  ⟨[(0, 1), (1, 3), (2, 4), (3, 5)], 0, [], []⟩]
def basis : Basis := ⟨[4, 4681, 137, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [], [], [11], [], [], [], [5], [], [0], [], [], [0, 1], [], [2], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 4], [0, 1, 3, 5, 6, 7, 8, 10, 11], [10, 11], [0, 1, 3], [0, 1, 3, 5, 6, 7], [5, 6]]⟩
theorem steps_ok : legal empty events := by decide +kernel
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0001

namespace D0002
def patch : Patch := ⟨8, 7, [(0, 1), (0, 7), (0, 13), (1, 2), (1, 13), (1, 14), (2, 3), (2, 10), (2, 11), (2, 14), (3, 4), (3, 11), (3, 12), (4, 5), (4, 12), (5, 6), (5, 8), (5, 12), (6, 7), (6, 8), (6, 9), (6, 10), (7, 9), (7, 13), (8, 10), (8, 11), (8, 12), (9, 10), (9, 13), (9, 14), (10, 11), (10, 14), (11, 12), (13, 14)]⟩
def events : List Event := [
  ⟨[], 0, [20, 21, 27], [[20, 21, 27]]⟩,
  ⟨[], 1, [29, 31], [[27, 29, 31]]⟩,
  ⟨[(2, 3)], 1, [28, 33], [[28, 29, 33]]⟩,
  ⟨[(0, 4)], 2, [18, 23], [[22, 23, 28], [18, 20, 22]]⟩,
  ⟨[], 1, [2], [[1, 2, 23]]⟩,
  ⟨[(0, 3)], 2, [0, 5], [[0, 2, 4], [4, 5, 33]]⟩,
  ⟨[(2, 3)], 2, [3, 7], [[3, 5, 9], [7, 9, 31]]⟩,
  ⟨[(1, 4)], 1, [19, 24], [[19, 21, 24]]⟩,
  ⟨[(1, 4)], 2, [8, 25], [[24, 25, 30], [7, 8, 30]]⟩,
  ⟨[], 1, [26, 32], [[25, 26, 32]]⟩,
  ⟨[(1, 6)], 2, [15, 17], [[15, 16, 19], [16, 17, 26]]⟩,
  ⟨[(1, 5), (4, 6)], 2, [6, 12], [[6, 8, 11], [11, 12, 32]]⟩,
  ⟨[(4, 5)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(0, 2), (1, 3), (2, 4), (3, 5), (4, 6)], 0, [], []⟩]
def basis : Basis := ⟨[74825, 1090633, 137, 265, 4169, 4, 33],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], [], [], [12], [], [], [], [], [10], [], [2], [], [], [1], [], [], [0, 1], [], [4], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19], [0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6], [0, 1, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [8], [10, 11], [2, 3], [12, 13]]⟩
theorem steps_ok : legal empty events := by decide +kernel
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D0002

end DFlat.Frontiers
