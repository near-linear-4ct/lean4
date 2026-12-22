import Wide15x1
import LocalDB
import Snapshot

noncomputable section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open DFlat DFlat.Interleave DFlat.Slice DFlat.Trit DFlat.Trace Wires15 Routes15
namespace Bench.D6478
namespace D6478
noncomputable def patch : Patch := ⟨15, 11, [(0, 1), (0, 14), (0, 24), (1, 2), (1, 20), (1, 24), (2, 3), (2, 15), (2, 19), (2, 20), (3, 4), (3, 19), (3, 22), (4, 5), (4, 22), (5, 6), (5, 18), (5, 22), (6, 7), (6, 18), (7, 8), (7, 17), (7, 18), (8, 9), (8, 16), (8, 17), (9, 10), (9, 16), (10, 11), (10, 15), (10, 16), (10, 21), (11, 12), (11, 21), (11, 23), (12, 13), (12, 23), (13, 14), (13, 23), (13, 25), (14, 24), (14, 25), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (15, 21), (16, 17), (17, 18), (18, 19), (18, 22), (19, 22), (20, 21), (20, 23), (20, 24), (20, 25), (21, 23), (23, 25), (24, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [11, 12, 52], [[11, 12, 52]]⟩,
  ⟨[], 1, [50, 51], [[50, 51, 52]]⟩,
  ⟨[(2, 3)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 3)], 2, [6, 7], [[6, 8, 11], [7, 8, 45]]⟩,
  ⟨[(2, 4)], 1, [16, 17], [[16, 17, 51]]⟩,
  ⟨[(1, 4)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(2, 5)], 1, [9, 46], [[7, 9, 46]]⟩,
  ⟨[], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [54, 57], [[53, 54, 57]]⟩,
  ⟨[(7, 8)], 1, [56, 58], [[54, 56, 58]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 58]]⟩,
  ⟨[], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[(8, 10)], 2, [40, 55], [[40, 41, 59], [55, 56, 59]]⟩,
  ⟨[(5, 10)], 2, [3, 5], [[4, 5, 55], [3, 4, 9]]⟩,
  ⟨[(5, 11)], 1, [2], [[1, 2, 40]]⟩,
  ⟨[(5, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 10)], 1, [29, 31], [[29, 31, 47]]⟩,
  ⟨[(7, 10)], 2, [28, 34], [[28, 31, 33], [33, 34, 57]]⟩,
  ⟨[(7, 11)], 1, [30, 42], [[29, 30, 42]]⟩,
  ⟨[(0, 11)], 2, [48, 49], [[43, 44, 49], [42, 43, 48]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [32, 35], [[35, 36, 38], [32, 34, 36]]⟩,
  ⟨[(0, 12)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(7, 12)], 2, [23, 25], [[23, 24, 27], [24, 25, 48]]⟩,
  ⟨[(9, 12)], 2, [20, 22], [[21, 22, 49], [20, 21, 25]]⟩,
  ⟨[(1, 12)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 6), (1, 5), (2, 3), (3, 4), (5, 12), (6, 13), (7, 12), (8, 9), (9, 12), (12, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[137, 18129993, 2401353, 74825, 265, 17, 2224333897, 4169, 17525154889, 4, 588755805257],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [], [], [], [15], [], [], [], [18], [], [30], [], [], [28], [], [], [27, 28], [], [0], [], [], [0, 1], [], [], [3], [], [4], [], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 27, 28, 29, 30, 31, 32, 33, 34], [4, 6], [], [], [12], [], [], [8], [], [7, 8], [], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [21], [0, 1, 2, 3, 5, 9, 10, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 9, 27, 28, 29, 30, 31, 32, 33, 34], [27, 28, 29, 30, 31, 32, 33, 34], [31], [18, 26], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 27, 28, 29, 30, 31, 32, 33, 34], [3, 5], [0, 1, 2], [27, 28, 29, 30, 33, 34], [27, 28, 29], [30, 34], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 14, 18, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 18, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [15, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [12, 13], [7, 8, 22], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6478


open D6478
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6478
namespace Bench.D6607
namespace D6607
noncomputable def patch : Patch := ⟨15, 11, [(0, 1), (0, 14), (0, 24), (1, 2), (1, 18), (1, 24), (2, 3), (2, 18), (3, 4), (3, 15), (3, 18), (4, 5), (4, 15), (5, 6), (5, 15), (5, 17), (6, 7), (6, 17), (6, 21), (7, 8), (7, 21), (8, 9), (8, 16), (8, 20), (8, 21), (9, 10), (9, 20), (9, 23), (10, 11), (10, 23), (11, 12), (11, 19), (11, 23), (11, 25), (12, 13), (12, 25), (13, 14), (13, 22), (13, 25), (14, 22), (14, 24), (15, 16), (15, 17), (15, 18), (15, 19), (15, 20), (16, 17), (16, 20), (16, 21), (17, 21), (18, 19), (18, 22), (18, 24), (19, 20), (19, 22), (19, 23), (19, 25), (20, 23), (22, 24), (22, 25)]⟩
noncomputable def events : List Event := [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [39, 58], [[39, 40, 58]]⟩,
  ⟨[(0, 2)], 2, [4, 51], [[4, 5, 52], [51, 52, 58]]⟩,
  ⟨[], 1, [50, 54], [[50, 51, 54]]⟩,
  ⟨[], 1, [56, 59], [[54, 56, 59]]⟩,
  ⟨[(0, 4)], 2, [36, 38], [[37, 38, 59], [36, 37, 39]]⟩,
  ⟨[(0, 5)], 1, [31, 33], [[31, 33, 56]]⟩,
  ⟨[(5, 6)], 1, [32, 55], [[31, 32, 55]]⟩,
  ⟨[], 1, [53, 57], [[53, 55, 57]]⟩,
  ⟨[(3, 8)], 2, [43, 45], [[44, 45, 53], [43, 44, 50]]⟩,
  ⟨[], 1, [41, 47], [[41, 45, 47]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[(3, 9)], 2, [21, 27], [[21, 23, 26], [26, 27, 57]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [30, 34], [[30, 33, 35], [34, 35, 38]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(7, 10)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(2, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 11)], 1, [24, 48], [[22, 24, 48]]⟩,
  ⟨[(8, 11)], 2, [42, 49], [[46, 48, 49], [41, 42, 46]]⟩,
  ⟨[(11, 12)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(2, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(2, 12), (11, 13)], 2, [13, 18], [[17, 18, 49], [13, 15, 17]]⟩,
  ⟨[(8, 12)], 2, [16, 19], [[16, 18, 20], [19, 20, 24]]⟩,
  ⟨[(0, 1), (1, 10), (2, 3), (4, 11), (5, 8), (6, 12), (7, 13), (8, 10), (10, 13), (11, 13)], 0, [], []⟩]
noncomputable def basis : Basis := ⟨[585, 4794697, 35145, 17, 2452171081, 8989001, 272713, 155997251913, 136915273, 4, 8894622025],
  [[], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], [], [], [], [33], [], [11], [], [], [10, 11], [], [4], [], [4, 5], [], [], [3], [], [], [0], [], [], [], [0, 1], [], [17], [], [], [13], [], [], [13, 14], [], [], [15], [], [], [15, 16], [27], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [4, 5, 6], [10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 18, 19, 20, 21, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20], [0, 1, 2, 3, 7, 9], [19], [0, 1, 9], [2, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29], [30, 33], [13, 14, 17, 18, 23, 24], [15, 16, 25, 26, 28], [13, 14, 24], [25], [17, 18], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33], [15, 16, 26]]⟩
theorem localSteps : DFlat.Cache.check LocalDB.db empty events = true := by decide +kernel
theorem steps_ok : legal empty events := DFlat.Cache.to_legal LocalDB.valid localSteps
theorem basis_ok : Checks patch (events.foldl after empty) basis := by decide +kernel
theorem cyclic_rows : Faithful patch (events.foldl after empty) := by decide +kernel

theorem exact_seed {w : Word} (len : w.length = patch.ring)
    (colors : ∀ x ∈ w, x=1 ∨ x=2 ∨ x=3) (hw : closed w = true) :
    ((compile empty events).foldl Probe.triangleStep 1).testBit (basisCode w) = true ↔
      ∃ extra, proper patch w extra = true :=
  initial_iff steps_ok basis_ok cyclic_rows len colors hw
end D6607


open D6607
theorem program_ok : Program patch events basis := ⟨steps_ok,basis_ok,cyclic_rows⟩
noncomputable def init := DFlat.Cache.init LocalDB.db events cnv
end Bench.D6607
noncomputable def D6478seed1_0 := weave 22 Bench.D6478.init Bench.D6607.init
theorem D6478v0 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 0 D6478seed1_0 := start _ _ _
def D6478x4 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (weave 22 (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [11, 12, 52], [[11, 12, 52]]⟩,
  ⟨[], 1, [50, 51], [[50, 51, 52]]⟩,
  ⟨[(2, 3)], 1, [44, 45], [[44, 45, 50]]⟩,
  ⟨[(0, 3)], 2, [6, 7], [[6, 8, 11], [7, 8, 45]]⟩,
  ⟨[(2, 4)], 1, [16, 17], [[16, 17, 51]]⟩,
  ⟨[(1, 4)], 2, [10, 13], [[13, 14, 17], [10, 12, 14]]⟩,
  ⟨[(2, 5)], 1, [9, 46], [[7, 9, 46]]⟩,
  ⟨[], 1, [47, 53], [[46, 47, 53]]⟩,
  ⟨[], 1, [54, 57], [[53, 54, 57]]⟩,
  ⟨[(7, 8)], 1, [56, 58], [[54, 56, 58]]⟩,
  ⟨[], 1, [38, 39], [[38, 39, 58]]⟩,
  ⟨[], 1, [37, 41], [[37, 39, 41]]⟩,
  ⟨[(8, 10)], 2, [40, 55], [[40, 41, 59], [55, 56, 59]]⟩,
  ⟨[(5, 10)], 2, [3, 5], [[4, 5, 55], [3, 4, 9]]⟩,
  ⟨[(5, 11)], 1, [2], [[1, 2, 40]]⟩,
  ⟨[(5, 10)], 2, [0], [[0, 2, 5]]⟩,
  ⟨[(6, 10)], 1, [29, 31], [[29, 31, 47]]⟩,
  ⟨[(7, 10)], 2, [28, 34], [[28, 31, 33], [33, 34, 57]]⟩,
  ⟨[(7, 11)], 1, [30, 42], [[29, 30, 42]]⟩,
  ⟨[(0, 11)], 2, [48, 49], [[43, 44, 49], [42, 43, 48]]⟩,
  ⟨[(7, 11), (9, 12)], 2, [32, 35], [[35, 36, 38], [32, 34, 36]]⟩,
  ⟨[(0, 12)], 1, [26, 27], [[26, 27, 30]]⟩,
  ⟨[(7, 12)], 2, [23, 25], [[23, 24, 27], [24, 25, 48]]⟩,
  ⟨[(9, 12)], 2, [20, 22], [[21, 22, 49], [20, 21, 25]]⟩,
  ⟨[(1, 12)], 2, [15, 18], [[15, 16, 19], [18, 19, 22]]⟩,
  ⟨[(0, 6), (1, 5), (2, 3), (3, 4), (5, 12), (6, 13), (7, 12), (8, 9), (9, 12), (12, 13)], 0, [], []⟩] cnv) (DFlat.Cache.init LocalDB.db [
  ⟨[], 0, [2, 40], [[1, 2, 40]]⟩,
  ⟨[(0, 1)], 1, [0, 5], [[0, 2, 5]]⟩,
  ⟨[(0, 2)], 1, [39, 58], [[39, 40, 58]]⟩,
  ⟨[(0, 2)], 2, [4, 51], [[4, 5, 52], [51, 52, 58]]⟩,
  ⟨[], 1, [50, 54], [[50, 51, 54]]⟩,
  ⟨[], 1, [56, 59], [[54, 56, 59]]⟩,
  ⟨[(0, 4)], 2, [36, 38], [[37, 38, 59], [36, 37, 39]]⟩,
  ⟨[(0, 5)], 1, [31, 33], [[31, 33, 56]]⟩,
  ⟨[(5, 6)], 1, [32, 55], [[31, 32, 55]]⟩,
  ⟨[], 1, [53, 57], [[53, 55, 57]]⟩,
  ⟨[(3, 8)], 2, [43, 45], [[44, 45, 53], [43, 44, 50]]⟩,
  ⟨[], 1, [41, 47], [[41, 45, 47]]⟩,
  ⟨[], 1, [22, 23], [[22, 23, 47]]⟩,
  ⟨[(3, 9)], 2, [21, 27], [[21, 23, 26], [26, 27, 57]]⟩,
  ⟨[(0, 9), (5, 10)], 2, [30, 34], [[30, 33, 35], [34, 35, 38]]⟩,
  ⟨[(5, 9), (6, 10)], 2, [25, 28], [[25, 27, 29], [28, 29, 32]]⟩,
  ⟨[(7, 10)], 1, [9, 10], [[9, 10, 43]]⟩,
  ⟨[(2, 10)], 2, [3, 6], [[6, 7, 10], [3, 4, 7]]⟩,
  ⟨[(3, 11)], 1, [24, 48], [[22, 24, 48]]⟩,
  ⟨[(8, 11)], 2, [42, 49], [[46, 48, 49], [41, 42, 46]]⟩,
  ⟨[(11, 12)], 1, [14, 15], [[14, 15, 42]]⟩,
  ⟨[(2, 13)], 2, [8, 11], [[8, 9, 12], [11, 12, 14]]⟩,
  ⟨[(2, 12), (11, 13)], 2, [13, 18], [[17, 18, 49], [13, 15, 17]]⟩,
  ⟨[(8, 12)], 2, [16, 19], [[16, 18, 20], [19, 20, 24]]⟩,
  ⟨[(0, 1), (1, 10), (2, 3), (4, 11), (5, 8), (6, 12), (7, 13), (8, 10), (10, 13), (11, 13)], 0, [], []⟩] cnv))))))))
theorem D6478ck4 : checkChunk Wide15x1.dims Wide15x1.wires D6478x4 4 D6478seed1_0 = true := by decide +kernel
theorem D6478v4 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 4 D6478x4 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D6478v0 D6478ck4
def D6478x8 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D6478x4))))))
theorem D6478ck8 : checkChunk Wide15x1.dims Wide15x1.wires D6478x8 4 D6478x4 = true := by decide +kernel
theorem D6478v8 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 8 D6478x8 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D6478v4 D6478ck8
def D6478x12 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D6478x8))))))
theorem D6478ck12 : checkChunk Wide15x1.dims Wide15x1.wires D6478x12 4 D6478x8 = true := by decide +kernel
theorem D6478v12 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 12 D6478x12 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D6478v8 D6478ck12
def D6478x16 := expandRows Wide15x1.dims (snapshot% (compressRows Wide15x1.dims (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires (Probe.Feasible.step Wide15x1.dims Wide15x1.wires D6478x12))))))
theorem D6478ck16 : checkChunk Wide15x1.dims Wide15x1.wires D6478x16 4 D6478x12 = true := by decide +kernel
theorem D6478v16 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 16 D6478x16 := chunk_verified (n:=4) Wide15x1.good Wide15x1.perm D6478v12 D6478ck16
theorem D6478ck17 : checkChunk Wide15x1.dims Wide15x1.wires (validMask Wide15x1.dims) 1 D6478x16 = true := by decide +kernel
theorem D6478v17 : Verified Wide15x1.dims Wide15x1.wires D6478seed1_0 17 (validMask Wide15x1.dims) := chunk_verified (n:=1) Wide15x1.good Wide15x1.perm D6478v16 D6478ck17
theorem D6478split1_0 : Full gs net Bench.D6478.init 17 ∧ Full gs net Bench.D6607.init 17 :=
  split_batch (n:=22) routing.layout Wide15x1.good Wide15x1.mapped rfl D6478v17
theorem Bench.D6478.result : Certified Bench.D6478.D6478.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6478.program_ok routing D6478split1_0.1
#print axioms Bench.D6478.result
theorem Bench.D6607.result : Certified Bench.D6607.D6607.patch 17 :=
  DFlat.Cache.certify LocalDB.valid Bench.D6607.program_ok routing D6478split1_0.2
#print axioms Bench.D6607.result
