import PackedRows
import CommonRing0
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def prepared0 : PackedRows.Prepared :=
  ⟨adjRow0, [[2, 3, 4, 9, 7], [1, 2, 6, 9, 8], [0, 1, 7, 9, 5], [4, 5, 8, 7, 6]], ReverseStar.star_of_parts _ _ checkedRing0_0 (by decide +kernel)⟩
noncomputable def prepared1 : PackedRows.Prepared :=
  ⟨adjRow1, [[0, 1, 10, 8, 6], [4, 5, 6, 7, 10, 9], [2, 3, 4, 8, 10], [1, 2, 9, 8, 7]], ReverseStar.star_of_parts _ _ checkedRing1_1 (by decide +kernel)⟩
noncomputable def prepared2 : PackedRows.Prepared :=
  ⟨adjRow8, [[1, 2, 10, 13, 11, 14], [2, 3, 4, 12, 13, 9], [6, 7, 8, 14, 9, 13], [4, 5, 6, 13, 10], [6, 11, 9, 10, 12], [0, 1, 9, 11, 8]], ReverseStar.star_of_parts _ _ checkedRing8_2 (by decide +kernel)⟩
noncomputable def prepared3 : PackedRows.Prepared :=
  ⟨adjRow8, [[14, 11, 13, 10, 2, 1], [9, 13, 12, 4, 3, 2], [13, 9, 14, 8, 7, 6], [10, 13, 6, 5, 4], [12, 10, 9, 11, 6], [8, 11, 9, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow8 orders8_2 checkedRing8_2) (by decide +kernel)⟩
noncomputable def prepared4 : PackedRows.Prepared :=
  ⟨adjRow9, [[6, 7, 8, 12, 10], [4, 5, 6, 9, 12, 11], [3, 4, 10, 12, 13], [8, 14, 13, 11, 10, 9], [1, 2, 3, 11, 12, 14], [0, 1, 13, 12, 8]], ReverseStar.star_of_parts _ _ checkedRing9_3 (by decide +kernel)⟩
noncomputable def prepared5 : PackedRows.Prepared :=
  ⟨adjRow10, [[3, 11, 13, 8, 16, 15], [3, 4, 5, 12, 13, 10], [5, 6, 7, 13, 11], [7, 8, 10, 11, 12], [0, 1, 15, 16, 9], [1, 2, 3, 10, 16, 14], [8, 9, 14, 15, 10]], ReverseStar.star_of_parts _ _ checkedRing10_4 (by decide +kernel)⟩
noncomputable def prepared6 : PackedRows.Prepared :=
  ⟨adjRow11, [[0, 1, 15, 11, 9], [7, 8, 9, 10, 15, 13], [4, 5, 6, 14, 16], [2, 16, 14, 7, 11, 15], [6, 7, 13, 16, 12], [1, 2, 13, 11, 10], [2, 3, 4, 12, 14, 13]], ReverseStar.star_of_parts _ _ checkedRing11_5 (by decide +kernel)⟩
noncomputable def prepared7 : PackedRows.Prepared :=
  ⟨adjRow11, [[9, 11, 15, 1, 0], [13, 15, 10, 9, 8, 7], [16, 14, 6, 5, 4], [15, 11, 7, 14, 16, 2], [12, 16, 13, 7, 6], [10, 11, 13, 2, 1], [13, 14, 12, 4, 3, 2]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow11 orders11_5 checkedRing11_5) (by decide +kernel)⟩
noncomputable def prepared8 : PackedRows.Prepared :=
  ⟨adjRow12, [[14, 12, 8, 17, 13, 4], [6, 7, 12, 14, 5], [8, 10, 14, 11, 7], [4, 10, 17, 15, 16, 3], [5, 11, 12, 10, 4], [1, 16, 13, 17, 9, 0], [2, 3, 13, 15, 1], [9, 15, 13, 10, 8]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow12 orders12_6 checkedRing12_6) (by decide +kernel)⟩
noncomputable def prepared9 : PackedRows.Prepared :=
  ⟨adjRow12, [[4, 13, 17, 8, 12, 14], [5, 14, 12, 7, 6], [7, 11, 14, 10, 8], [3, 16, 15, 17, 10, 4], [4, 10, 12, 11, 5], [0, 9, 17, 13, 16, 1], [1, 15, 13, 3, 2], [8, 10, 13, 15, 9]], ReverseStar.star_of_parts _ _ checkedRing12_6 (by decide +kernel)⟩
noncomputable def prepared10 : PackedRows.Prepared :=
  ⟨adjRow13, [[1, 2, 17, 12, 13], [0, 1, 13, 14, 16, 9], [4, 5, 13, 10, 17], [1, 10, 12, 5, 14, 11], [5, 6, 15, 16, 11, 13], [6, 7, 8, 16, 14], [8, 9, 11, 14, 15], [2, 3, 4, 12, 10]], ReverseStar.star_of_parts _ _ checkedRing13_7 (by decide +kernel)⟩
noncomputable def prepared11 : PackedRows.Prepared :=
  ⟨adjRow13, [[13, 12, 17, 2, 1], [9, 16, 14, 13, 1, 0], [17, 10, 13, 5, 4], [11, 14, 5, 12, 10, 1], [13, 11, 16, 15, 6, 5], [14, 16, 8, 7, 6], [15, 14, 11, 9, 8], [10, 12, 4, 3, 2]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow13 orders13_7 checkedRing13_7) (by decide +kernel)⟩
noncomputable def prepared12 : PackedRows.Prepared :=
  ⟨adjRow15, [[1, 2, 14, 11, 12, 15], [6, 7, 12, 10, 14, 13], [7, 8, 9, 15, 10, 11], [4, 5, 6, 11, 14], [2, 3, 4, 13, 11, 10], [0, 1, 10, 12, 9]], ReverseStar.star_of_parts _ _ checkedRing15_8 (by decide +kernel)⟩
noncomputable def prepared13 : PackedRows.Prepared :=
  ⟨adjRow15, [[15, 12, 11, 14, 2, 1], [13, 14, 10, 12, 7, 6], [11, 10, 15, 9, 8, 7], [14, 11, 6, 5, 4], [10, 11, 13, 4, 3, 2], [9, 12, 10, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow15 orders15_8 checkedRing15_8) (by decide +kernel)⟩
noncomputable def prepared14 : PackedRows.Prepared :=
  ⟨adjRow17, [[1, 2, 3, 13, 15, 12], [0, 1, 11, 15, 10], [3, 4, 5, 14, 15, 11], [5, 17, 18, 9, 15, 13], [9, 10, 12, 11, 13, 14], [6, 7, 8, 18, 17], [5, 6, 16, 18, 14], [8, 9, 14, 17, 16]], ReverseStar.star_of_parts _ _ checkedRing17_9 (by decide +kernel)⟩
noncomputable def prepared15 : PackedRows.Prepared :=
  ⟨adjRow18, [[2, 3, 15, 14, 13], [1, 2, 13, 17, 18], [2, 11, 14, 8, 17, 12], [7, 8, 13, 11, 15, 16], [3, 4, 5, 16, 14, 11], [5, 6, 7, 14, 15], [8, 9, 10, 18, 12, 13], [0, 1, 12, 17, 10]], ReverseStar.star_of_parts _ _ checkedRing18_10 (by decide +kernel)⟩
noncomputable def prepared16 : PackedRows.Prepared :=
  ⟨adjRow18, [[13, 14, 15, 3, 2], [18, 17, 13, 2, 1], [12, 17, 8, 14, 11, 2], [16, 15, 11, 13, 8, 7], [11, 14, 16, 5, 4, 3], [15, 14, 7, 6, 5], [13, 12, 18, 10, 9, 8], [10, 17, 12, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow18 orders18_10 checkedRing18_10) (by decide +kernel)⟩
noncomputable def prepared17 : PackedRows.Prepared :=
  ⟨adjRow19, [[3, 4, 17, 18, 16], [7, 8, 15, 14, 13], [5, 6, 7, 12, 14], [4, 5, 13, 12, 15, 17], [8, 9, 10, 17, 14, 12], [1, 2, 3, 11, 18], [4, 14, 15, 10, 18, 11], [0, 1, 16, 11, 17, 10]], ReverseStar.star_of_parts _ _ checkedRing19_11 (by decide +kernel)⟩
noncomputable def prepared18 : PackedRows.Prepared :=
  ⟨adjRow19, [[16, 18, 17, 4, 3], [13, 14, 15, 8, 7], [14, 12, 7, 6, 5], [17, 15, 12, 13, 5, 4], [12, 14, 17, 10, 9, 8], [18, 11, 3, 2, 1], [11, 18, 10, 15, 14, 4], [10, 17, 11, 16, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow19 orders19_11 checkedRing19_11) (by decide +kernel)⟩
noncomputable def prepared19 : PackedRows.Prepared :=
  ⟨adjRow20, [[6, 7, 13, 14, 16], [0, 1, 18, 15, 17, 10], [2, 14, 11, 7, 15, 18], [2, 3, 4, 16, 11, 13], [7, 8, 17, 12, 18, 13], [4, 5, 6, 11, 14], [8, 9, 10, 12, 15], [1, 2, 13, 15, 12]], ReverseStar.star_of_parts _ _ checkedRing20_12 (by decide +kernel)⟩
noncomputable def prepared20 : PackedRows.Prepared :=
  ⟨adjRow20, [[16, 14, 13, 7, 6], [10, 17, 15, 18, 1, 0], [18, 15, 7, 11, 14, 2], [13, 11, 16, 4, 3, 2], [13, 18, 12, 17, 8, 7], [14, 11, 6, 5, 4], [15, 12, 10, 9, 8], [12, 15, 13, 2, 1]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow20 orders20_12 checkedRing20_12) (by decide +kernel)⟩
noncomputable def prepared21 : PackedRows.Prepared :=
  ⟨adjRow21, [[1, 2, 17, 15, 18], [7, 8, 17, 14, 13, 16], [4, 5, 16, 12, 14], [2, 3, 4, 13, 12, 17], [8, 9, 10, 18, 11, 17], [5, 6, 7, 12, 13], [2, 14, 12, 8, 15, 11], [0, 1, 11, 15, 10]], ReverseStar.star_of_parts _ _ checkedRing21_13 (by decide +kernel)⟩
noncomputable def prepared22 : PackedRows.Prepared :=
  ⟨adjRow21, [[18, 15, 17, 2, 1], [16, 13, 14, 17, 8, 7], [14, 12, 16, 5, 4], [17, 12, 13, 4, 3, 2], [17, 11, 18, 10, 9, 8], [13, 12, 7, 6, 5], [11, 15, 8, 12, 14, 2], [10, 15, 11, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow21 orders21_13 checkedRing21_13) (by decide +kernel)⟩
noncomputable def prepared23 : PackedRows.Prepared :=
  ⟨adjRow22, [[4, 5, 6, 15, 12, 13], [10, 14, 16, 13, 11, 15], [3, 4, 11, 12, 16], [0, 1, 16, 12, 10], [6, 18, 17, 10, 12, 11], [1, 2, 3, 13, 12, 14], [9, 10, 15, 18, 19], [6, 7, 19, 17, 15], [7, 8, 9, 17, 18]], ReverseStar.star_of_parts _ _ checkedRing22_14 (by decide +kernel)⟩
noncomputable def prepared24 : PackedRows.Prepared :=
  ⟨adjRow22, [[13, 12, 15, 6, 5, 4], [15, 11, 13, 16, 14, 10], [16, 12, 11, 4, 3], [10, 12, 16, 1, 0], [11, 12, 10, 17, 18, 6], [14, 12, 13, 3, 2, 1], [19, 18, 15, 10, 9], [15, 17, 19, 7, 6], [18, 17, 9, 8, 7]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow22 orders22_14 checkedRing22_14) (by decide +kernel)⟩
noncomputable def prepared25 : PackedRows.Prepared :=
  ⟨adjRow24, [[4, 5, 6, 13, 12, 14], [8, 9, 15, 14, 11, 13], [6, 7, 8, 12, 11], [3, 4, 11, 12, 15, 16], [9, 10, 17, 16, 14, 12], [1, 2, 3, 14, 15, 17], [0, 1, 16, 15, 10]], ReverseStar.star_of_parts _ _ checkedRing24_15 (by decide +kernel)⟩
noncomputable def prepared26 : PackedRows.Prepared :=
  ⟨adjRow25, [[5, 6, 7, 12, 14, 13], [7, 8, 9, 14, 11], [5, 11, 14, 17, 15, 16], [9, 10, 17, 13, 11, 12], [1, 2, 3, 16, 13, 17], [3, 4, 5, 13, 15], [0, 1, 15, 13, 14, 10]], ReverseStar.star_of_parts _ _ checkedRing25_16 (by decide +kernel)⟩
noncomputable def prepared27 : PackedRows.Prepared :=
  ⟨adjRow25, [[13, 14, 12, 7, 6, 5], [11, 14, 9, 8, 7], [16, 15, 17, 14, 11, 5], [12, 11, 13, 17, 10, 9], [17, 13, 16, 3, 2, 1], [15, 13, 5, 4, 3], [10, 14, 13, 15, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow25 orders25_16 checkedRing25_16) (by decide +kernel)⟩
noncomputable def prepared28 : PackedRows.Prepared :=
  ⟨adjRow26, [[7, 8, 9, 17, 16, 15], [9, 10, 11, 18, 19, 17], [3, 4, 5, 15, 16], [5, 6, 7, 12, 16, 14], [2, 3, 14, 15, 12, 17], [2, 16, 12, 9, 13, 19], [0, 1, 19, 13, 11], [1, 2, 17, 13, 18]], ReverseStar.star_of_parts _ _ checkedRing26_17 (by decide +kernel)⟩
noncomputable def prepared29 : PackedRows.Prepared :=
  ⟨adjRow26, [[15, 16, 17, 9, 8, 7], [17, 19, 18, 11, 10, 9], [16, 15, 5, 4, 3], [14, 16, 12, 7, 6, 5], [17, 12, 15, 14, 3, 2], [19, 13, 9, 12, 16, 2], [11, 13, 19, 1, 0], [18, 13, 17, 2, 1]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow26 orders26_17 checkedRing26_17) (by decide +kernel)⟩
noncomputable def prepared30 : PackedRows.Prepared :=
  ⟨adjRow27, [[4, 5, 6, 13, 15, 14], [6, 7, 8, 15, 12], [2, 3, 4, 12, 15, 17], [8, 9, 17, 14, 12, 13], [9, 10, 11, 19, 18, 17], [2, 14, 15, 9, 16, 18], [1, 2, 17, 16, 19], [0, 1, 18, 16, 11]], ReverseStar.star_of_parts _ _ checkedRing27_18 (by decide +kernel)⟩
noncomputable def prepared31 : PackedRows.Prepared :=
  ⟨adjRow27, [[14, 15, 13, 6, 5, 4], [12, 15, 8, 7, 6], [17, 15, 12, 4, 3, 2], [13, 12, 14, 17, 9, 8], [17, 18, 19, 11, 10, 9], [18, 16, 9, 15, 14, 2], [19, 16, 17, 2, 1], [11, 16, 18, 1, 0]], ReverseStar.star_of_parts _ _ (ReverseStar.reflected_ring adjRow27 orders27_18 checkedRing27_18) (by decide +kernel)⟩
end DFlat.Cartwheel.Cover
