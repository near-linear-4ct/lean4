import ReverseStar
import AdjProbeRows18
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1152_2016 : Rules.Star.Rows := [[5, 6, 7, 22, 18, 16], [1, 2, 17, 18, 22, 21, 20], [3, 4, 5, 14, 18, 17], [2, 3, 16, 18, 15], [14, 22, 15, 17, 16], [11, 12, 13, 23, 20, 21], [1, 15, 21, 19, 23], [9, 10, 11, 19, 20, 15, 22], [7, 8, 9, 21, 15, 18, 14], [0, 1, 20, 19, 13]]
theorem checkedRing1152_2016 : ReverseStar.ringCheck adjRow1152 orders1152_2016 = true := by decide +kernel
noncomputable def orders1153_2017 : Rules.Star.Rows := [[12, 13, 23, 15, 19, 22], [1, 2, 19, 14, 23], [3, 4, 5, 17, 18, 19], [5, 6, 21, 20, 18, 16], [16, 17, 20, 22, 19], [2, 3, 16, 18, 22, 14, 15], [8, 9, 10, 22, 18, 17, 21], [6, 7, 8, 20, 17], [10, 11, 12, 14, 19, 18, 20], [0, 1, 15, 14, 13]]
theorem checkedRing1153_2017 : ReverseStar.ringCheck adjRow1153 orders1153_2017 = true := by decide +kernel
noncomputable def orders1154_2018 : Rules.Star.Rows := [[9, 10, 15, 22, 21], [10, 11, 19, 16, 22, 14], [15, 19, 23, 18, 22], [3, 4, 5, 18, 20], [5, 6, 22, 16, 23, 20, 17], [11, 12, 13, 23, 16, 15], [1, 2, 3, 17, 18, 23], [7, 8, 9, 14, 22], [6, 7, 21, 14, 15, 16, 18], [0, 1, 20, 18, 16, 19, 13]]
theorem checkedRing1154_2018 : ReverseStar.ringCheck adjRow1154 orders1154_2018 = true := by decide +kernel
noncomputable def orders1155_2019 : Rules.Star.Rows := [[10, 11, 12, 21, 19, 17], [5, 6, 7, 18, 19, 16], [4, 5, 15, 19, 20], [8, 9, 10, 14, 19, 18], [7, 8, 17, 19, 15], [14, 21, 20, 16, 15, 18, 17], [2, 3, 4, 16, 19, 21, 22], [12, 13, 23, 22, 20, 19, 14], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing1155_2019 : ReverseStar.ringCheck adjRow1155 orders1155_2019 = true := by decide +kernel
noncomputable def orders1156_2020 : Rules.Star.Rows := [[9, 10, 11, 17, 18, 16], [1, 20, 23, 22, 18, 17, 19], [8, 9, 14, 18, 21], [11, 12, 13, 19, 15, 18, 14], [14, 17, 15, 22, 21, 16], [0, 1, 15, 17, 13], [1, 2, 3, 23, 15], [6, 7, 8, 16, 18, 22], [4, 5, 6, 21, 18, 15, 23], [3, 4, 22, 15, 20]]
theorem checkedRing1156_2020 : ReverseStar.ringCheck adjRow1156 orders1156_2020 = true := by decide +kernel
noncomputable def orders1157_2021 : Rules.Star.Rows := [[4, 5, 6, 19, 17, 20], [10, 11, 12, 21, 17, 16], [9, 10, 15, 17, 18], [14, 19, 18, 16, 15, 21, 20], [7, 8, 9, 16, 17, 19], [6, 7, 18, 17, 14], [2, 3, 4, 14, 17, 21, 22], [12, 13, 23, 22, 20, 17, 15], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing1157_2021 : ReverseStar.ringCheck adjRow1157 orders1157_2021 = true := by decide +kernel
noncomputable def orders1158_2022 : Rules.Star.Rows := [[1, 2, 3, 21, 20, 16], [11, 12, 13, 16, 20, 19, 23], [0, 1, 14, 20, 15, 13], [8, 9, 10, 23, 19], [6, 7, 19, 20, 22], [7, 8, 17, 23, 15, 20, 18], [14, 21, 22, 18, 19, 15, 16], [3, 4, 5, 22, 20, 14], [5, 6, 18, 20, 21], [10, 11, 15, 19, 17]]
theorem checkedRing1158_2022 : ReverseStar.ringCheck adjRow1158 orders1158_2022 = true := by decide +kernel
noncomputable def orders1159_2023 : Rules.Star.Rows := [[9, 10, 11, 15, 16, 22, 20], [11, 12, 13, 23, 18, 16, 14], [2, 3, 17, 22, 14, 15, 18], [3, 4, 5, 21, 22, 16], [1, 2, 16, 15, 23], [6, 7, 8, 20, 22, 21], [8, 9, 14, 22, 19], [5, 6, 19, 22, 17], [14, 16, 17, 21, 19, 20], [0, 1, 18, 15, 13]]
theorem checkedRing1159_2023 : ReverseStar.ringCheck adjRow1159 orders1159_2023 = true := by decide +kernel
noncomputable def orders1160_2024 : Rules.Star.Rows := [[7, 8, 9, 21, 22], [3, 4, 5, 22, 16, 18, 19], [10, 11, 17, 18, 15, 22, 21], [11, 12, 13, 23, 18, 16], [15, 16, 17, 23, 20, 19], [2, 3, 15, 18, 20], [1, 2, 19, 18, 23], [9, 10, 16, 22, 14], [5, 6, 7, 14, 21, 16, 15], [0, 1, 20, 18, 17, 13]]
theorem checkedRing1160_2024 : ReverseStar.ringCheck adjRow1160 orders1160_2024 = true := by decide +kernel
noncomputable def orders1161_2025 : Rules.Star.Rows := [[15, 16, 18, 20, 17], [13, 16, 14, 17, 19, 21, 23], [12, 18, 14, 15, 13], [5, 19, 15, 14, 20, 7, 6], [11, 22, 20, 14, 16, 12], [3, 21, 15, 17, 5, 4], [7, 17, 14, 18, 22, 9, 8], [1, 23, 15, 19, 3, 2], [9, 20, 18, 11, 10], [0, 13, 15, 21, 1]]
theorem checkedRing1161_2025 : ReverseStar.ringCheck adjRow1161 orders1161_2025 = true := by decide +kernel
noncomputable def orders1162_2026 : Rules.Star.Rows := [[15, 17, 23, 22, 19, 20], [6, 16, 17, 14, 20, 7], [4, 17, 15, 6, 5], [3, 18, 23, 14, 15, 16, 4], [1, 23, 17, 3, 2], [8, 20, 14, 22, 21, 9], [7, 15, 14, 19, 8], [9, 19, 22, 11, 10], [11, 21, 19, 14, 23, 13, 12], [0, 13, 22, 14, 17, 18, 1]]
theorem checkedRing1162_2026 : ReverseStar.ringCheck adjRow1162 orders1162_2026 = true := by decide +kernel
noncomputable def orders1163_2027 : Rules.Star.Rows := [[11, 12, 13, 19, 21, 20], [7, 8, 9, 20, 18, 17, 22], [3, 4, 17, 18, 21, 23], [4, 5, 22, 15, 18, 16], [15, 20, 21, 16, 17], [0, 1, 21, 14, 13], [9, 10, 11, 14, 21, 18, 15], [1, 23, 16, 18, 20, 14, 19], [5, 6, 7, 15, 17], [1, 2, 3, 16, 21]]
theorem checkedRing1163_2027 : ReverseStar.ringCheck adjRow1163 orders1163_2027 = true := by decide +kernel
noncomputable def orders1164_2028 : Rules.Star.Rows := [[10, 11, 17, 20, 21, 15], [9, 10, 14, 21, 22, 18], [4, 5, 6, 22, 19], [11, 12, 13, 23, 20, 14], [7, 8, 9, 15, 22], [2, 3, 4, 16, 22, 21, 20], [1, 2, 19, 21, 14, 17, 23], [14, 20, 19, 22, 15], [6, 7, 18, 15, 21, 19, 16], [0, 1, 20, 17, 13]]
theorem checkedRing1164_2028 : ReverseStar.ringCheck adjRow1164 orders1164_2028 = true := by decide +kernel
noncomputable def orders1165_2029 : Rules.Star.Rows := [[10, 11, 20, 16, 22, 15], [9, 10, 14, 22, 17, 18], [1, 23, 19, 22, 14, 20, 21], [5, 6, 7, 18, 15, 22, 19], [7, 8, 9, 15, 17], [3, 4, 5, 17, 22, 16, 23], [11, 12, 13, 21, 16, 14], [0, 1, 16, 20, 13], [14, 16, 19, 17, 15], [1, 2, 3, 19, 16]]
theorem checkedRing1165_2029 : ReverseStar.ringCheck adjRow1165 orders1165_2029 = true := by decide +kernel
noncomputable def orders1166_2030 : Rules.Star.Rows := [[4, 15, 17, 21, 22, 16, 19], [4, 5, 6, 17, 14], [14, 22, 20, 18, 19], [6, 7, 8, 21, 14, 15], [1, 2, 19, 16, 20, 23], [2, 3, 4, 14, 16, 18], [11, 12, 13, 23, 18, 16, 22], [8, 9, 22, 14, 17], [9, 10, 11, 20, 16, 14, 21], [0, 1, 18, 20, 13]]
theorem checkedRing1166_2030 : ReverseStar.ringCheck adjRow1166 orders1166_2030 = true := by decide +kernel
noncomputable def orders1167_2031 : Rules.Star.Rows := [[11, 12, 13, 23, 16, 15, 21], [14, 16, 17, 20, 19, 22, 21], [1, 2, 18, 17, 15, 14, 23], [4, 5, 20, 15, 16, 18], [2, 3, 4, 17, 16], [7, 8, 22, 15, 20], [5, 6, 7, 19, 15, 17], [10, 11, 14, 15, 22], [8, 9, 10, 21, 15, 19], [0, 1, 16, 14, 13]]
theorem checkedRing1167_2031 : ReverseStar.ringCheck adjRow1167 orders1167_2031 = true := by decide +kernel
noncomputable def orders1168_2032 : Rules.Star.Rows := [[10, 11, 17, 16, 15], [9, 10, 14, 16, 18], [14, 17, 22, 21, 19, 18, 15], [11, 12, 13, 23, 22, 16, 14], [7, 8, 9, 15, 16, 19], [5, 6, 7, 18, 16, 21], [2, 3, 4, 21, 22], [4, 5, 19, 16, 22, 20], [1, 2, 20, 21, 16, 17, 23], [0, 1, 22, 17, 13]]
theorem checkedRing1168_2032 : ReverseStar.ringCheck adjRow1168 orders1168_2032 = true := by decide +kernel
noncomputable def orders1169_2033 : Rules.Star.Rows := [[11, 12, 13, 16, 21, 20, 22], [7, 8, 9, 22, 20], [0, 1, 23, 21, 14, 13], [3, 4, 5, 18, 21, 19], [5, 6, 20, 21, 17], [2, 3, 17, 21, 23], [6, 7, 15, 22, 14, 21, 18], [14, 16, 23, 19, 17, 18, 20], [9, 10, 11, 14, 20, 15], [1, 2, 19, 21, 16]]
theorem checkedRing1169_2033 : ReverseStar.ringCheck adjRow1169 orders1169_2033 = true := by decide +kernel
noncomputable def orders1170_2034 : Rules.Star.Rows := [[11, 12, 13, 23, 15, 22, 21], [1, 2, 19, 16, 22, 14, 23], [15, 19, 17, 18, 20, 22], [3, 4, 5, 18, 16, 19], [5, 6, 20, 16, 17], [2, 3, 17, 16, 15], [6, 7, 8, 22, 16, 18], [9, 10, 11, 14, 22], [8, 9, 21, 14, 15, 16, 20], [0, 1, 15, 14, 13]]
theorem checkedRing1170_2034 : ReverseStar.ringCheck adjRow1170 orders1170_2034 = true := by decide +kernel
noncomputable def orders1171_2035 : Rules.Star.Rows := [[6, 7, 8, 21, 17, 18], [1, 2, 3, 19, 17, 22, 23], [10, 22, 16, 19, 18, 15, 21], [4, 5, 6, 15, 17, 19], [3, 4, 18, 17, 16], [12, 13, 14, 24, 23, 22], [8, 9, 10, 17, 15], [10, 11, 12, 20, 23, 16, 17], [1, 16, 22, 20, 24], [0, 1, 23, 20, 14]]
theorem checkedRing1171_2035 : ReverseStar.ringCheck adjRow1171 orders1171_2035 = true := by decide +kernel
noncomputable def orders1172_2036 : Rules.Star.Rows := [[6, 7, 8, 18, 22, 23], [10, 11, 12, 17, 20, 23, 22], [12, 13, 14, 24, 20, 16], [8, 9, 10, 22, 15], [3, 4, 5, 23, 20, 21], [1, 21, 19, 23, 16, 17, 24], [1, 2, 3, 19, 20], [10, 16, 23, 15, 18], [5, 6, 15, 22, 16, 20, 19], [0, 1, 20, 17, 14]]
theorem checkedRing1172_2036 : ReverseStar.ringCheck adjRow1172 orders1172_2036 = true := by decide +kernel
noncomputable def orders1173_2037 : Rules.Star.Rows := [[1, 2, 3, 17, 18, 24], [4, 5, 6, 20, 19, 17], [3, 4, 16, 19, 23, 18, 15], [11, 12, 21, 24, 15, 17, 23], [8, 9, 22, 23, 17, 16, 20], [6, 7, 8, 19, 16], [12, 13, 14, 24, 18], [9, 10, 11, 23, 19], [11, 18, 17, 19, 22], [0, 1, 15, 18, 21, 14]]
theorem checkedRing1173_2037 : ReverseStar.ringCheck adjRow1173 orders1173_2037 = true := by decide +kernel
noncomputable def orders1174_2038 : Rules.Star.Rows := [[8, 9, 19, 20, 23], [12, 13, 14, 24, 17, 21, 18], [3, 21, 16, 24, 22], [10, 11, 12, 16, 21, 19], [9, 10, 18, 21, 20, 15], [4, 5, 6, 23, 15, 19, 21], [3, 4, 20, 19, 18, 16, 17], [1, 2, 3, 17, 24], [6, 7, 8, 15, 20], [0, 1, 22, 17, 16, 14]]
theorem checkedRing1174_2038 : ReverseStar.ringCheck adjRow1174 orders1174_2038 = true := by decide +kernel
noncomputable def orders1175_2039 : Rules.Star.Rows := [[11, 12, 18, 19, 16, 20], [6, 7, 8, 23, 20, 15, 19], [3, 4, 19, 18, 22], [12, 21, 24, 22, 17, 19, 15], [4, 5, 6, 16, 15, 18, 17], [10, 11, 15, 16, 23], [12, 13, 14, 24, 18], [1, 2, 3, 17, 18, 24], [8, 9, 10, 20, 16], [0, 1, 22, 18, 21, 14]]
theorem checkedRing1175_2039 : ReverseStar.ringCheck adjRow1175 orders1175_2039 = true := by decide +kernel
noncomputable def orders1176_2040 : Rules.Star.Rows := [[10, 11, 12, 17, 16], [10, 15, 17, 18, 21, 20], [12, 19, 24, 22, 18, 16, 15], [3, 4, 5, 21, 16, 17, 22], [12, 13, 14, 24, 17], [9, 10, 16, 21, 23], [5, 6, 7, 23, 20, 16, 18], [1, 2, 3, 18, 17, 24], [7, 8, 9, 20, 21], [0, 1, 22, 17, 19, 14]]
theorem checkedRing1176_2040 : ReverseStar.ringCheck adjRow1176 orders1176_2040 = true := by decide +kernel
noncomputable def orders1177_2041 : Rules.Star.Rows := [[6, 7, 8, 23, 22], [10, 11, 12, 19, 21, 22, 23], [1, 2, 21, 19, 18], [0, 1, 17, 19, 14], [12, 13, 14, 18, 17, 21, 16], [4, 5, 6, 22, 24], [2, 24, 22, 16, 19, 17], [6, 15, 23, 16, 21, 24, 20], [8, 9, 10, 16, 22, 15], [2, 3, 4, 20, 22, 21]]
theorem checkedRing1177_2041 : ReverseStar.ringCheck adjRow1177 orders1177_2041 = true := by decide +kernel
noncomputable def orders1178_2042 : Rules.Star.Rows := [[11, 12, 13, 19, 16], [11, 15, 19, 17, 21, 18], [3, 4, 5, 21, 16, 19, 22], [9, 10, 11, 16, 21, 23], [13, 14, 24, 22, 17, 16, 15], [6, 7, 8, 23, 21], [5, 6, 20, 23, 18, 16, 17], [1, 2, 3, 17, 19, 24], [8, 9, 18, 21, 20], [0, 1, 22, 19, 14]]
theorem checkedRing1178_2042 : ReverseStar.ringCheck adjRow1178 orders1178_2042 = true := by decide +kernel
noncomputable def orders1179_2043 : Rules.Star.Rows := [[6, 7, 20, 21, 16], [4, 5, 6, 15, 21], [11, 12, 23, 18, 19], [3, 21, 19, 17, 23, 24, 22], [9, 10, 11, 17, 18, 21, 20], [7, 8, 9, 19, 21, 15], [3, 4, 16, 15, 20, 19, 18], [1, 2, 3, 18, 24], [12, 13, 14, 24, 18, 17], [0, 1, 22, 18, 23, 14]]
theorem checkedRing1179_2043 : ReverseStar.ringCheck adjRow1179 orders1179_2043 = true := by decide +kernel
noncomputable def orders1180_2044 : Rules.Star.Rows := [[4, 5, 16, 19, 17, 21, 22], [5, 6, 7, 20, 19, 15], [11, 12, 13, 21, 15, 19], [8, 9, 10, 19, 20], [10, 11, 17, 15, 16, 20, 18], [7, 8, 18, 19, 16], [13, 14, 24, 23, 22, 15, 17], [2, 3, 4, 15, 21, 23], [1, 2, 22, 21, 24], [0, 1, 23, 21, 14]]
theorem checkedRing1180_2044 : ReverseStar.ringCheck adjRow1180 orders1180_2044 = true := by decide +kernel
noncomputable def orders1181_2045 : Rules.Star.Rows := [[4, 5, 20, 21, 16], [3, 4, 15, 21, 23, 24, 22], [8, 9, 19, 20, 18], [6, 7, 8, 17, 20], [9, 10, 11, 21, 20, 17], [5, 6, 18, 17, 19, 21, 15], [11, 12, 23, 16, 15, 20, 19], [1, 2, 3, 16, 24], [12, 13, 14, 24, 16, 21], [0, 1, 22, 16, 23, 14]]
theorem checkedRing1181_2045 : ReverseStar.ringCheck adjRow1181 orders1181_2045 = true := by decide +kernel
noncomputable def orders1182_2046 : Rules.Star.Rows := [[12, 13, 14, 23, 21, 22, 17], [7, 8, 19, 20, 17, 18], [12, 15, 22, 24, 18, 16, 20], [5, 6, 7, 16, 17, 24], [8, 9, 10, 20, 16], [10, 11, 12, 17, 16, 19], [1, 2, 22, 15, 23], [2, 3, 4, 24, 17, 15, 21], [0, 1, 21, 15, 14], [4, 5, 18, 17, 22]]
theorem checkedRing1182_2046 : ReverseStar.ringCheck adjRow1182 orders1182_2046 = true := by decide +kernel
noncomputable def orders1183_2047 : Rules.Star.Rows := [[3, 4, 5, 16, 23, 19], [5, 6, 7, 21, 17, 23, 15], [9, 10, 23, 16, 21], [11, 12, 20, 19, 23], [3, 15, 23, 18, 20, 24, 22], [12, 13, 14, 24, 19, 18], [7, 8, 9, 17, 16], [1, 2, 3, 19, 24], [10, 11, 18, 19, 15, 16, 17], [0, 1, 22, 19, 20, 14]]
theorem checkedRing1183_2047 : ReverseStar.ringCheck adjRow1183 orders1183_2047 = true := by decide +kernel
noncomputable def orders1184_2048 : Rules.Star.Rows := [[4, 5, 6, 19, 20, 21, 17], [10, 11, 12, 24, 18, 21], [3, 4, 15, 21, 18, 23], [14, 22, 23, 17, 21, 16, 24], [6, 7, 8, 20, 15], [8, 9, 21, 15, 19], [9, 10, 16, 18, 17, 15, 20], [0, 1, 23, 18, 14], [1, 2, 3, 17, 18, 22], [12, 13, 14, 18, 16]]
theorem checkedRing1184_2048 : ReverseStar.ringCheck adjRow1184 orders1184_2048 = true := by decide +kernel
noncomputable def orders1185_2049 : Rules.Star.Rows := [[2, 3, 16, 23, 22, 17], [3, 4, 5, 23, 15], [1, 2, 15, 22, 19, 18, 24], [12, 13, 14, 24, 17, 19], [10, 11, 12, 18, 17, 22], [8, 9, 22, 23, 21], [6, 7, 8, 20, 23], [9, 10, 19, 17, 15, 23, 20], [5, 6, 21, 20, 22, 15, 16], [0, 1, 17, 18, 14]]
theorem checkedRing1185_2049 : ReverseStar.ringCheck adjRow1185 orders1185_2049 = true := by decide +kernel
noncomputable def orders1186_2050 : Rules.Star.Rows := [[4, 5, 6, 20, 21, 23, 17], [1, 24, 17, 23, 18, 19, 22], [3, 4, 15, 23, 16, 24], [10, 11, 12, 19, 16, 23], [12, 13, 14, 22, 16, 18], [6, 7, 8, 21, 15], [8, 9, 23, 15, 20], [0, 1, 16, 19, 14], [9, 10, 18, 16, 17, 15, 21], [1, 2, 3, 17, 16]]
theorem checkedRing1186_2050 : ReverseStar.ringCheck adjRow1186 orders1186_2050 = true := by decide +kernel
noncomputable def orders1187_2051 : Rules.Star.Rows := [[9, 10, 20, 22, 16, 17], [4, 5, 18, 17, 15, 22, 21], [7, 8, 9, 15, 16, 18], [5, 6, 7, 17, 16], [12, 13, 14, 24, 23, 22, 20], [10, 11, 12, 19, 22, 15], [2, 3, 4, 16, 22], [2, 21, 16, 15, 20, 19, 23], [1, 2, 22, 19, 24], [0, 1, 23, 19, 14]]
theorem checkedRing1187_2051 : ReverseStar.ringCheck adjRow1187 orders1187_2051 = true := by decide +kernel
noncomputable def orders1188_2052 : Rules.Star.Rows := [[8, 9, 10, 22, 19, 20, 23], [11, 12, 13, 17, 22], [13, 14, 24, 21, 22, 16], [3, 4, 5, 20, 19], [2, 3, 18, 20, 15, 22, 21], [5, 6, 23, 15, 19, 18], [1, 2, 19, 22, 17, 24], [10, 11, 16, 17, 21, 19, 15], [6, 7, 8, 15, 20], [0, 1, 21, 17, 14]]
theorem checkedRing1188_2052 : ReverseStar.ringCheck adjRow1188 orders1188_2052 = true := by decide +kernel
noncomputable def orders1189_2053 : Rules.Star.Rows := [[5, 17, 21, 20, 19, 18, 23], [8, 9, 10, 20, 21], [5, 6, 7, 21, 15], [3, 23, 15, 19, 24, 22], [12, 13, 14, 24, 18, 15, 20], [10, 11, 12, 19, 15, 21, 16], [7, 8, 16, 20, 15, 17], [1, 2, 3, 18, 24], [3, 4, 5, 15, 18], [0, 1, 22, 18, 19, 14]]
theorem checkedRing1189_2053 : ReverseStar.ringCheck adjRow1189 orders1189_2053 = true := by decide +kernel
noncomputable def orders1190_2054 : Rules.Star.Rows := [[12, 13, 14, 21, 18, 17, 16], [10, 11, 12, 15, 17], [9, 10, 16, 15, 18, 19], [6, 7, 19, 17, 15, 21, 20], [7, 8, 9, 17, 18], [5, 6, 18, 21, 23], [14, 24, 22, 23, 20, 18, 15], [1, 2, 3, 23, 21, 24], [3, 4, 5, 20, 21, 22], [0, 1, 22, 21, 14]]
theorem checkedRing1190_2054 : ReverseStar.ringCheck adjRow1190 orders1190_2054 = true := by decide +kernel
noncomputable def orders1191_2055 : Rules.Star.Rows := [[9, 10, 17, 16, 19, 21], [12, 18, 24, 20, 19, 15, 17], [10, 11, 12, 16, 15], [12, 13, 14, 24, 16], [7, 21, 15, 16, 20, 23, 22], [1, 2, 3, 23, 19, 16, 24], [7, 8, 9, 15, 19], [5, 6, 7, 19, 23], [3, 4, 5, 22, 19, 20], [0, 1, 20, 16, 18, 14]]
theorem checkedRing1191_2055 : ReverseStar.ringCheck adjRow1191 orders1191_2055 = true := by decide +kernel
noncomputable def orders1192_2056 : Rules.Star.Rows := [[7, 8, 9, 18, 17, 19], [10, 11, 12, 24, 21, 17, 18], [5, 19, 15, 18, 16, 21, 20], [9, 10, 16, 17, 15], [5, 6, 7, 15, 17], [3, 4, 5, 17, 21, 23], [14, 22, 23, 20, 17, 16, 24], [0, 1, 23, 21, 14], [1, 2, 3, 20, 21, 22], [12, 13, 14, 21, 16]]
theorem checkedRing1192_2056 : ReverseStar.ringCheck adjRow1192 orders1192_2056 = true := by decide +kernel
noncomputable def orders1193_2057 : Rules.Star.Rows := [[7, 17, 21, 20, 18, 16, 19], [9, 19, 15, 18, 11, 10], [5, 23, 21, 15, 7, 6], [11, 16, 15, 20, 12], [7, 15, 16, 9, 8], [12, 18, 15, 21, 24, 14, 13], [3, 22, 24, 20, 15, 17, 23], [1, 24, 21, 3, 2], [3, 21, 17, 5, 4], [0, 14, 20, 21, 22, 1]]
theorem checkedRing1193_2057 : ReverseStar.ringCheck adjRow1193 orders1193_2057 = true := by decide +kernel
noncomputable def orders1194_2058 : Rules.Star.Rows := [[11, 12, 19, 16, 17], [7, 18, 17, 15, 19, 21, 20], [9, 10, 11, 15, 16, 18], [7, 8, 9, 17, 16], [12, 13, 14, 24, 21, 16, 15], [5, 6, 7, 16, 21], [5, 20, 16, 19, 24, 22, 23], [1, 2, 3, 23, 21, 24], [3, 4, 5, 21, 22], [0, 1, 22, 21, 19, 14]]
theorem checkedRing1194_2058 : ReverseStar.ringCheck adjRow1194 orders1194_2058 = true := by decide +kernel
noncomputable def orders1195_2059 : Rules.Star.Rows := [[16, 17, 19, 20, 18], [3, 21, 23, 15, 19, 17, 4], [11, 20, 19, 14, 23, 12], [6, 17, 13, 18, 22, 8, 7], [4, 14, 19, 13, 16, 6, 5], [10, 22, 16, 13, 20, 11], [13, 17, 14, 15, 20], [11, 18, 13, 19, 15], [1, 23, 14, 3, 2], [8, 16, 18, 10, 9], [0, 12, 15, 14, 21, 1]]
theorem checkedRing1195_2059 : ReverseStar.ringCheck adjRow1195 orders1195_2059 = true := by decide +kernel
noncomputable def orders1196_2060 : Rules.Star.Rows := [[14, 15, 18, 16, 17], [11, 15, 13, 17, 20], [10, 18, 13, 14, 11], [5, 22, 17, 13, 18, 19, 6], [13, 16, 22, 21, 23, 20, 14], [8, 19, 16, 13, 15, 10, 9], [6, 16, 18, 8, 7], [11, 14, 17, 23, 12], [1, 23, 17, 22, 3, 2], [3, 21, 17, 16, 5, 4], [0, 12, 20, 17, 21, 1]]
theorem checkedRing1196_2060 : ReverseStar.ringCheck adjRow1196 orders1196_2060 = true := by decide +kernel
noncomputable def orders1197_2061 : Rules.Star.Rows := [[16, 20, 19, 17, 22, 21, 23], [6, 15, 17, 19, 18, 8, 7], [4, 17, 14, 6, 5], [9, 20, 13, 23, 11, 10], [3, 22, 13, 19, 14, 15, 4], [8, 14, 19, 20, 9], [13, 20, 18, 14, 17], [9, 18, 19, 13, 16], [0, 12, 23, 13, 22, 1], [1, 21, 13, 17, 3, 2], [11, 16, 13, 21, 12]]
theorem checkedRing1197_2061 : ReverseStar.ringCheck adjRow1197 orders1197_2061 = true := by decide +kernel
noncomputable def orders1198_2062 : Rules.Star.Rows := [[9, 10, 17, 18, 15], [9, 14, 18, 16, 19], [6, 7, 19, 15, 18, 21, 20], [10, 11, 12, 21, 18, 14], [14, 17, 21, 16, 15], [7, 8, 9, 15, 16], [5, 6, 16, 21, 24, 22, 23], [12, 13, 24, 20, 16, 18, 17], [1, 2, 3, 23, 20, 24], [3, 4, 5, 20, 22], [0, 1, 22, 20, 21, 13]]
theorem checkedRing1198_2062 : ReverseStar.ringCheck adjRow1198 orders1198_2062 = true := by decide +kernel
noncomputable def orders1199_2063 : Rules.Star.Rows := [[1, 22, 16, 21, 23], [8, 9, 10, 17, 18], [14, 22, 24, 20, 17, 21], [10, 11, 21, 16, 20, 18, 15], [6, 7, 8, 15, 17, 20, 19], [4, 5, 6, 18, 20], [4, 19, 18, 17, 16, 24], [11, 12, 13, 23, 14, 16, 17], [1, 2, 24, 16, 14], [0, 1, 14, 21, 13], [2, 3, 4, 20, 16, 22]]
theorem checkedRing1199_2063 : ReverseStar.ringCheck adjRow1199 orders1199_2063 = true := by decide +kernel
noncomputable def orders1200_2064 : Rules.Star.Rows := [[1, 2, 3, 24, 17, 22, 15], [1, 14, 22, 16, 21], [11, 12, 13, 21, 15, 22], [14, 24, 23, 19, 18, 22], [8, 9, 10, 22, 17, 19, 20], [5, 6, 20, 18, 17, 23], [6, 7, 8, 18, 19], [0, 1, 15, 16, 13], [10, 11, 16, 15, 14, 17, 18], [4, 5, 19, 17, 24], [3, 4, 23, 17, 14]]
theorem checkedRing1200_2064 : ReverseStar.ringCheck adjRow1200 orders1200_2064 = true := by decide +kernel
noncomputable def orders1201_2065 : Rules.Star.Rows := [[13, 16, 20, 21, 23, 24], [6, 18, 19, 17, 22, 7], [11, 17, 19, 20, 14, 13, 12], [9, 22, 15, 19, 16, 11, 10], [5, 20, 19, 15, 6], [15, 18, 20, 16, 17], [4, 21, 14, 16, 19, 18, 5], [2, 23, 14, 20, 4, 3], [7, 15, 17, 9, 8], [1, 24, 14, 21, 2], [0, 13, 14, 23, 1]]
theorem checkedRing1201_2065 : ReverseStar.ringCheck adjRow1201 orders1201_2065 = true := by decide +kernel
noncomputable def orders1202_2066 : Rules.Star.Rows := [[7, 8, 9, 16, 23, 22, 19], [10, 11, 17, 23, 16], [9, 10, 15, 23, 14], [11, 12, 13, 24, 23, 15], [2, 3, 4, 21, 20, 19, 22], [7, 14, 22, 18, 20], [6, 7, 19, 18, 21], [4, 5, 6, 20, 18], [1, 2, 18, 19, 14, 23, 24], [14, 16, 15, 17, 24, 22], [0, 1, 22, 23, 17, 13]]
theorem checkedRing1202_2066 : ReverseStar.ringCheck adjRow1202 orders1202_2066 = true := by decide +kernel
noncomputable def orders1203_2067 : Rules.Star.Rows := [[15, 16, 17, 23, 20, 18], [4, 5, 6, 16, 14, 18], [6, 7, 17, 14, 15], [7, 8, 23, 14, 16], [2, 3, 4, 15, 14, 20, 21], [11, 12, 13, 24, 22, 21, 20], [10, 11, 19, 21, 18, 14, 23], [2, 18, 20, 19, 22], [1, 2, 21, 19, 24], [8, 9, 10, 20, 14, 17], [0, 1, 22, 19, 13]]
theorem checkedRing1203_2067 : ReverseStar.ringCheck adjRow1203 orders1203_2067 = true := by decide +kernel
noncomputable def orders1204_2068 : Rules.Star.Rows := [[15, 16, 23, 22, 19, 17], [9, 10, 16, 14, 17], [10, 11, 23, 14, 15], [7, 8, 9, 15, 14, 19], [6, 7, 19, 21, 20], [7, 17, 14, 22, 21, 18], [4, 5, 6, 18, 21], [2, 3, 4, 20, 18, 19, 22], [1, 2, 21, 19, 14, 23, 24], [11, 12, 13, 24, 22, 14, 16], [0, 1, 22, 23, 13]]
theorem checkedRing1204_2068 : ReverseStar.ringCheck adjRow1204 orders1204_2068 = true := by decide +kernel
noncomputable def orders1205_2069 : Rules.Star.Rows := [[11, 12, 22, 16, 18, 20, 15], [9, 10, 11, 14, 20, 19], [4, 5, 18, 14, 22, 21], [7, 8, 19, 20, 18], [5, 6, 7, 17, 20, 14, 16], [8, 9, 15, 20, 17], [14, 18, 17, 19, 15], [2, 3, 4, 16, 22, 24], [12, 13, 23, 24, 21, 16, 14], [0, 1, 24, 22, 13], [1, 2, 21, 22, 23]]
theorem checkedRing1205_2069 : ReverseStar.ringCheck adjRow1205 orders1205_2069 = true := by decide +kernel
noncomputable def orders1206_2070 : Rules.Star.Rows := [[5, 6, 16, 15, 18, 19, 17], [8, 9, 18, 14, 16], [6, 7, 8, 15, 14], [3, 4, 5, 14, 19, 21, 20], [9, 10, 11, 19, 14, 15], [11, 23, 21, 17, 14, 18], [1, 2, 3, 17, 21, 22, 24], [17, 19, 23, 22, 20], [12, 13, 24, 20, 21, 23], [11, 12, 22, 21, 19], [0, 1, 20, 22, 13]]
theorem checkedRing1206_2070 : ReverseStar.ringCheck adjRow1206 orders1206_2070 = true := by decide +kernel
noncomputable def orders1207_2071 : Rules.Star.Rows := [[10, 11, 12, 21, 19, 18], [5, 6, 7, 16, 19], [7, 8, 18, 19, 15], [3, 4, 5, 19, 21, 20, 22], [8, 9, 10, 14, 19, 16], [5, 15, 16, 18, 14, 21, 17], [17, 21, 24, 23, 22], [12, 13, 24, 20, 17, 19, 14], [2, 3, 17, 20, 23], [1, 2, 22, 20, 24], [0, 1, 23, 20, 21, 13]]
theorem checkedRing1207_2071 : ReverseStar.ringCheck adjRow1207 orders1207_2071 = true := by decide +kernel
noncomputable def orders1208_2072 : Rules.Star.Rows := [[11, 12, 13, 23, 21, 18], [8, 9, 10, 24, 20, 19], [3, 4, 5, 17, 22], [5, 6, 19, 22, 16], [11, 14, 21, 20, 24], [6, 7, 8, 15, 20, 22, 17], [15, 24, 18, 21, 22, 19], [1, 2, 22, 20, 18, 14, 23], [2, 3, 16, 17, 19, 20, 21], [0, 1, 21, 14, 13], [10, 11, 18, 20, 15]]
theorem checkedRing1208_2072 : ReverseStar.ringCheck adjRow1208 orders1208_2072 = true := by decide +kernel
noncomputable def orders1209_2073 : Rules.Star.Rows := [[15, 16, 17, 23, 20, 22], [4, 5, 6, 16, 14, 22], [6, 7, 17, 14, 15], [7, 8, 23, 14, 16], [1, 2, 20, 21, 24], [10, 11, 21, 20, 23], [2, 22, 14, 23, 19, 21, 18], [11, 12, 13, 24, 18, 20, 19], [2, 3, 4, 15, 14, 20], [8, 9, 10, 19, 20, 14, 17], [0, 1, 18, 21, 13]]
theorem checkedRing1209_2073 : ReverseStar.ringCheck adjRow1209 orders1209_2073 = true := by decide +kernel
noncomputable def orders1210_2074 : Rules.Star.Rows := [[11, 12, 13, 24, 23, 17, 19], [5, 6, 7, 16, 18, 20, 17], [7, 8, 9, 18, 15], [4, 5, 15, 20, 19, 14, 23], [9, 10, 21, 20, 15, 16], [11, 14, 17, 20, 21], [15, 18, 21, 19, 17], [10, 11, 19, 20, 18], [1, 2, 3, 23, 24], [3, 4, 17, 14, 24, 22], [0, 1, 22, 23, 14, 13]]
theorem checkedRing1210_2074 : ReverseStar.ringCheck adjRow1210 orders1210_2074 = true := by decide +kernel
noncomputable def orders1211_2075 : Rules.Star.Rows := [[15, 16, 18, 19, 17], [6, 16, 14, 17, 20, 8, 7], [5, 23, 21, 18, 14, 15, 6], [10, 20, 15, 14, 19, 11], [12, 19, 14, 16, 21], [11, 17, 14, 18, 12], [8, 15, 17, 10, 9], [12, 18, 16, 23, 22, 24, 13], [1, 24, 21, 23, 3, 2], [3, 22, 21, 16, 5, 4], [0, 13, 21, 22, 1]]
theorem checkedRing1211_2075 : ReverseStar.ringCheck adjRow1211 orders1211_2075 = true := by decide +kernel
noncomputable def orders1212_2076 : Rules.Star.Rows := [[15, 17, 18, 16, 19], [11, 12, 17, 14, 19], [9, 10, 19, 14, 18, 20], [12, 13, 24, 21, 18, 14, 15], [6, 7, 20, 16, 14, 17, 21], [10, 11, 15, 14, 16], [7, 8, 9, 16, 18], [5, 6, 18, 17, 24, 22, 23], [1, 2, 3, 23, 21, 24], [3, 4, 5, 21, 22], [0, 1, 22, 21, 17, 13]]
theorem checkedRing1212_2076 : ReverseStar.ringCheck adjRow1212 orders1212_2076 = true := by decide +kernel
noncomputable def orders1213_2077 : Rules.Star.Rows := [[1, 22, 20, 23, 18, 17, 24], [5, 6, 16, 20, 22, 19], [6, 7, 23, 20, 15], [11, 12, 13, 24, 14, 18, 21], [8, 9, 21, 17, 14, 23], [3, 4, 5, 15, 22], [14, 22, 15, 16, 23], [9, 10, 11, 17, 18], [1, 2, 3, 19, 15, 20, 14], [7, 8, 18, 14, 20, 16], [0, 1, 14, 17, 13]]
theorem checkedRing1213_2077 : ReverseStar.ringCheck adjRow1213 orders1213_2077 = true := by decide +kernel
noncomputable def orders1214_2078 : Rules.Star.Rows := [[11, 12, 19, 17, 18, 15, 16], [7, 8, 9, 16, 14, 18], [9, 10, 11, 14, 15], [5, 6, 18, 14, 19, 21, 20], [6, 7, 15, 14, 17], [12, 13, 23, 22, 21, 17, 14], [3, 4, 5, 17, 21, 24], [17, 19, 22, 24, 20], [1, 2, 24, 21, 19, 23], [0, 1, 22, 19, 13], [2, 3, 20, 21, 22]]
theorem checkedRing1214_2078 : ReverseStar.ringCheck adjRow1214 orders1214_2078 = true := by decide +kernel
noncomputable def orders1215_2079 : Rules.Star.Rows := [[6, 16, 23, 15, 22], [14, 23, 17, 20, 21, 24, 22], [6, 7, 8, 18, 23, 14], [11, 12, 13, 19, 20, 15, 23], [8, 9, 10, 23, 16], [0, 1, 20, 17, 13], [1, 2, 21, 15, 17, 19], [2, 3, 24, 15, 20], [4, 5, 6, 14, 15, 24], [10, 11, 17, 15, 14, 16, 18], [3, 4, 22, 15, 21]]
theorem checkedRing1215_2079 : ReverseStar.ringCheck adjRow1215 orders1215_2079 = true := by decide +kernel
end DFlat.Cartwheel.Cover
