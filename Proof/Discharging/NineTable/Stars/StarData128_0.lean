import PackedRows
import CommonRing128
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def prepared460 : PackedRows.Prepared :=
  ⟨adjRow8192, [[0, 1, 2, 24, 21, 25, 19, 18, 16, 17], [12, 13, 17, 15, 18, 23, 26], [0, 15, 16, 13, 14], [15, 19, 20, 23, 16], [15, 25, 22, 20, 18], [9, 23, 18, 19, 22], [4, 5, 25, 15, 24], [7, 8, 9, 20, 19, 25], [9, 10, 26, 16, 18, 20], [2, 3, 4, 21, 15], [5, 6, 7, 22, 19, 15, 21], [10, 11, 12, 16, 23]], ReverseStar.star_of_parts _ _ checkedRing8192_1634 (by decide +kernel)⟩
noncomputable def prepared461 : PackedRows.Prepared :=
  ⟨adjRow8192, [[17, 16, 18, 19, 25, 21, 24, 2, 1, 0], [26, 23, 18, 15, 17, 13, 12], [14, 13, 16, 15, 0], [16, 23, 20, 19, 15], [18, 20, 22, 25, 15], [22, 19, 18, 23, 9], [24, 15, 25, 5, 4], [25, 19, 20, 9, 8, 7], [20, 18, 16, 26, 10, 9], [15, 21, 4, 3, 2], [21, 15, 19, 22, 7, 6, 5], [23, 16, 12, 11, 10]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow8192 orders8192_1634 checkedRing8192_1634) (by decide +kernel)⟩
end DFlat.Cartwheel.Cover
