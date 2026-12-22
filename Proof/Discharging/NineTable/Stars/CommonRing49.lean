import ReverseStar
import AdjProbeRows49
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders3136_4148 : Rules.Star.Rows := [[9, 16, 15, 14, 13, 18, 17], [3, 20, 18, 12, 14], [1, 2, 3, 13, 12, 15], [1, 14, 12, 16, 19], [9, 10, 11, 19, 15, 12], [7, 8, 9, 12, 18], [5, 6, 7, 17, 12, 13, 20], [0, 1, 15, 16, 11], [3, 4, 5, 18, 13]]
theorem checkedRing3136_4148 : ReverseStar.ringCheck adjRow3136 orders3136_4148 = true := by decide +kernel
noncomputable def orders3137_4149 : Rules.Star.Rows := [[5, 6, 19, 18, 17, 13, 14], [0, 1, 15, 14, 12, 17, 20], [4, 5, 12, 13, 15, 16], [1, 2, 16, 14, 13], [2, 3, 4, 14, 15], [10, 20, 13, 12, 18], [8, 9, 10, 17, 12, 19], [6, 7, 8, 18, 12], [0, 13, 17, 10, 11]]
theorem checkedRing3137_4149 : ReverseStar.ringCheck adjRow3137 orders3137_4149 = true := by decide +kernel
noncomputable def orders3138_4150 : Rules.Star.Rows := [[8, 9, 16, 15, 14, 13, 19], [3, 4, 18, 19, 12, 14, 17], [1, 17, 13, 12, 15], [0, 1, 14, 12, 16, 20], [9, 10, 20, 15, 12], [1, 2, 3, 13, 14], [4, 5, 6, 19, 13], [6, 7, 8, 12, 13, 18], [0, 15, 16, 10, 11]]
theorem checkedRing3138_4150 : ReverseStar.ringCheck adjRow3138 orders3138_4150 = true := by decide +kernel
noncomputable def orders3139_4151 : Rules.Star.Rows := [[10, 18, 16, 17, 14, 13, 20], [0, 20, 12, 14, 15, 2, 1], [4, 15, 13, 12, 17, 5], [2, 13, 14, 4, 3], [6, 17, 12, 18, 19], [5, 14, 12, 16, 6], [8, 19, 16, 12, 10, 9], [6, 16, 18, 8, 7], [0, 11, 10, 12, 13]]
theorem checkedRing3139_4151 : ReverseStar.ringCheck adjRow3139 orders3139_4151 = true := by decide +kernel
noncomputable def orders3140_4152 : Rules.Star.Rows := [[1, 2, 18, 17, 14, 13, 15], [7, 8, 9, 16, 15, 12, 14], [6, 7, 13, 12, 17], [0, 1, 12, 13, 16, 20], [9, 10, 20, 15, 13], [5, 6, 14, 12, 18, 19], [2, 3, 19, 17, 12], [3, 4, 5, 17, 18], [0, 15, 16, 10, 11]]
theorem checkedRing3140_4152 : ReverseStar.ringCheck adjRow3140 orders3140_4152 = true := by decide +kernel
noncomputable def orders3141_4153 : Rules.Star.Rows := [[0, 1, 2, 14, 16, 13, 17], [10, 17, 12, 16, 15, 18, 19], [2, 3, 4, 16, 12], [4, 5, 18, 13, 16], [4, 15, 13, 12, 14], [0, 12, 13, 10, 11], [5, 6, 20, 19, 13, 15], [8, 9, 10, 13, 18, 20], [6, 7, 8, 19, 18]]
theorem checkedRing3141_4153 : ReverseStar.ringCheck adjRow3141 orders3141_4153 = true := by decide +kernel
noncomputable def orders3142_4154 : Rules.Star.Rows := [[6, 7, 8, 14, 13, 16, 18], [0, 17, 16, 12, 14, 15, 11], [8, 9, 15, 13, 12], [9, 10, 11, 13, 14], [4, 18, 12, 13, 17, 19], [0, 1, 20, 19, 16, 13], [4, 5, 6, 12, 16], [3, 4, 16, 17, 20], [1, 2, 3, 19, 17]]
theorem checkedRing3142_4154 : ReverseStar.ringCheck adjRow3142 orders3142_4154 = true := by decide +kernel
noncomputable def orders3143_4155 : Rules.Star.Rows := [[0, 14, 21, 6, 19, 18, 15], [0, 1, 2, 16, 17, 21, 13], [0, 13, 18, 11, 12], [2, 3, 4, 17, 14], [4, 5, 21, 14, 16], [10, 11, 15, 13, 19, 20], [6, 7, 8, 20, 18, 13], [8, 9, 10, 18, 19], [5, 6, 13, 14, 17]]
theorem checkedRing3143_4155 : ReverseStar.ringCheck adjRow3143 orders3143_4155 = true := by decide +kernel
noncomputable def orders3144_4156 : Rules.Star.Rows := [[6, 14, 16, 11, 19, 17, 18], [6, 7, 8, 15, 16, 13], [8, 9, 10, 16, 14], [10, 11, 13, 14, 15], [3, 4, 18, 13, 19, 20, 21], [4, 5, 6, 13, 17], [0, 20, 17, 13, 11, 12], [0, 1, 21, 17, 19], [1, 2, 3, 17, 20]]
theorem checkedRing3144_4156 : ReverseStar.ringCheck adjRow3144 orders3144_4156 = true := by decide +kernel
noncomputable def orders3145_4157 : Rules.Star.Rows := [[6, 16, 14, 11, 19, 17, 18], [9, 10, 11, 13, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 13], [3, 4, 18, 13, 19, 20, 21], [4, 5, 6, 13, 17], [0, 20, 17, 13, 11, 12], [0, 1, 21, 17, 19], [1, 2, 3, 17, 20]]
theorem checkedRing3145_4157 : ReverseStar.ringCheck adjRow3145 orders3145_4157 = true := by decide +kernel
noncomputable def orders3146_4158 : Rules.Star.Rows := [[9, 10, 11, 15, 18], [11, 12, 16, 19, 20, 17, 15], [6, 21, 18, 13, 11, 14, 17], [0, 1, 19, 14, 12], [5, 6, 15, 14, 20], [8, 9, 13, 15, 21], [1, 2, 3, 20, 14, 16], [3, 4, 5, 17, 14, 19], [6, 7, 8, 18, 15]]
theorem checkedRing3146_4158 : ReverseStar.ringCheck adjRow3146 orders3146_4158 = true := by decide +kernel
noncomputable def orders3147_4159 : Rules.Star.Rows := [[2, 14, 20, 15, 7, 16, 17], [2, 3, 4, 20, 13], [5, 6, 7, 13, 20], [7, 8, 19, 21, 18, 17, 13], [0, 1, 2, 13, 16, 18], [0, 17, 16, 21, 11, 12], [8, 9, 10, 21, 16], [4, 5, 15, 13, 14], [10, 11, 18, 16, 19]]
theorem checkedRing3147_4159 : ReverseStar.ringCheck adjRow3147 orders3147_4159 = true := by decide +kernel
noncomputable def orders3148_4160 : Rules.Star.Rows := [[3, 13, 14, 15, 16, 17, 18], [3, 4, 19, 14, 12], [6, 15, 12, 13, 19], [6, 7, 8, 16, 12, 14], [8, 9, 21, 20, 17, 12, 15], [1, 18, 12, 16, 20], [1, 2, 3, 12, 17], [4, 5, 6, 14, 13], [0, 1, 17, 16, 21, 11], [9, 10, 11, 20, 16]]
theorem checkedRing3148_4160 : ReverseStar.ringCheck adjRow3148 orders3148_4160 = true := by decide +kernel
noncomputable def orders3149_4161 : Rules.Star.Rows := [[3, 16, 15, 10, 14, 13, 17], [12, 14, 18, 20, 17], [9, 18, 13, 12, 10], [10, 12, 16, 19, 11], [1, 19, 15, 12, 3, 2], [3, 12, 13, 20, 21, 5, 4], [8, 20, 13, 14, 9], [0, 11, 15, 16, 1], [7, 21, 17, 13, 18, 8], [5, 17, 20, 7, 6]]
theorem checkedRing3149_4161 : ReverseStar.ringCheck adjRow3149 orders3149_4161 = true := by decide +kernel
noncomputable def orders3150_4162 : Rules.Star.Rows := [[0, 1, 16, 20, 11], [3, 15, 14, 7, 18, 17, 16], [6, 7, 13, 15, 19], [3, 4, 19, 14, 13], [1, 2, 3, 13, 17, 20, 12], [13, 18, 21, 20, 16], [7, 8, 9, 21, 17, 13], [4, 5, 6, 14, 15], [11, 12, 16, 17, 21], [9, 10, 11, 20, 17, 18]]
theorem checkedRing3150_4162 : ReverseStar.ringCheck adjRow3150 orders3150_4162 = true := by decide +kernel
noncomputable def orders3151_4163 : Rules.Star.Rows := [[5, 6, 16, 17, 13, 14, 15], [1, 14, 12, 17, 20], [1, 2, 18, 15, 12, 13], [5, 12, 14, 18, 19], [6, 7, 8, 17, 12], [8, 9, 21, 20, 13, 12, 16], [2, 3, 19, 15, 14], [3, 4, 5, 15, 18], [0, 1, 13, 17, 21, 11], [9, 10, 11, 20, 17]]
theorem checkedRing3151_4163 : ReverseStar.ringCheck adjRow3151 orders3151_4163 = true := by decide +kernel
noncomputable def orders3152_4164 : Rules.Star.Rows := [[1, 14, 16, 15, 7, 19, 21], [0, 18, 16, 13, 1], [7, 13, 16, 9, 8], [9, 15, 13, 14, 18, 17, 10], [10, 16, 18, 12, 11], [0, 12, 17, 16, 14], [6, 22, 20, 21, 13, 7], [3, 21, 19, 22, 4], [1, 13, 19, 20, 3, 2], [4, 20, 19, 6, 5]]
theorem checkedRing3152_4164 : ReverseStar.ringCheck adjRow3152 orders3152_4164 = true := by decide +kernel
noncomputable def orders3153_4165 : Rules.Star.Rows := [[4, 14, 17, 10, 15, 19, 16], [2, 18, 20, 17, 13, 4, 3], [8, 19, 13, 10, 9], [4, 13, 19, 22, 5], [10, 13, 14, 20, 21], [0, 20, 14, 2, 1], [7, 22, 16, 13, 15, 8], [0, 12, 21, 17, 14, 18], [10, 17, 20, 12, 11], [5, 16, 19, 7, 6]]
theorem checkedRing3153_4165 : ReverseStar.ringCheck adjRow3153 orders3153_4165 = true := by decide +kernel
noncomputable def orders3154_4166 : Rules.Star.Rows := [[0, 17, 14, 19, 7, 15, 18], [2, 3, 21, 22, 19, 13, 17], [7, 8, 16, 20, 18, 13], [8, 9, 10, 20, 15], [0, 1, 2, 14, 13], [0, 13, 15, 20, 12], [6, 7, 13, 14, 22], [10, 11, 12, 18, 15, 16], [3, 4, 5, 22, 14], [5, 6, 19, 14, 21]]
theorem checkedRing3154_4166 : ReverseStar.ringCheck adjRow3154 orders3154_4166 = true := by decide +kernel
noncomputable def orders3155_4167 : Rules.Star.Rows := [[0, 1, 19, 14, 12], [11, 12, 13, 19, 15, 22], [9, 22, 14, 19, 18], [5, 6, 7, 20, 17], [3, 4, 5, 16, 20, 18], [3, 17, 20, 21, 9, 15, 19], [1, 2, 3, 18, 15, 14, 13], [7, 21, 18, 17, 16], [7, 8, 9, 18, 20], [9, 10, 11, 14, 15]]
theorem checkedRing3155_4167 : ReverseStar.ringCheck adjRow3155 orders3155_4167 = true := by decide +kernel
noncomputable def orders3156_4168 : Rules.Star.Rows := [[4, 17, 16, 11, 15, 14, 18], [9, 20, 18, 13, 15], [9, 14, 13, 11, 10], [11, 13, 17, 19, 12], [3, 21, 19, 16, 13, 4], [4, 13, 14, 20, 22, 6, 5], [0, 12, 16, 17, 21, 1], [8, 22, 18, 14, 9], [1, 19, 17, 3, 2], [6, 18, 20, 8, 7]]
theorem checkedRing3156_4168 : ReverseStar.ringCheck adjRow3156 orders3156_4168 = true := by decide +kernel
noncomputable def orders3157_4169 : Rules.Star.Rows := [[2, 16, 15, 14, 8, 18, 17], [6, 7, 8, 13, 15], [6, 14, 13, 16, 19], [2, 3, 4, 19, 15, 13], [1, 2, 13, 18, 20, 22, 21], [8, 9, 20, 17, 13], [4, 5, 6, 15, 16], [9, 10, 11, 22, 17, 18], [0, 1, 17, 22, 12], [11, 12, 21, 17, 20]]
theorem checkedRing3157_4169 : ReverseStar.ringCheck adjRow3157 orders3157_4169 = true := by decide +kernel
noncomputable def orders3158_4170 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 20, 19], [3, 15, 17, 10, 16, 13], [3, 4, 18, 22, 21, 17, 14], [10, 11, 20, 13, 14], [8, 9, 10, 14, 15, 21], [4, 5, 6, 22, 15], [0, 1, 13, 20, 12], [11, 12, 19, 13, 16], [7, 8, 17, 15, 22], [6, 7, 21, 15, 18]]
theorem checkedRing3158_4170 : ReverseStar.ringCheck adjRow3158 orders3158_4170 = true := by decide +kernel
noncomputable def orders3160_4171 : Rules.Star.Rows := [[2, 17, 16, 9, 15, 14, 18], [7, 20, 18, 13, 15], [7, 14, 13, 9, 8], [9, 13, 17, 19, 11, 10], [1, 21, 19, 16, 13, 2], [2, 13, 14, 20, 22, 4, 3], [11, 16, 17, 21, 12], [6, 22, 18, 14, 7], [0, 12, 19, 17, 1], [4, 18, 20, 6, 5]]
theorem checkedRing3160_4171 : ReverseStar.ringCheck adjRow3160 orders3160_4171 = true := by decide +kernel
noncomputable def orders3161_4172 : Rules.Star.Rows := [[4, 16, 15, 14, 10, 18, 17], [10, 13, 15, 12, 11], [12, 14, 13, 16, 19, 21], [3, 19, 15, 13, 4], [4, 13, 18, 20, 22, 6, 5], [9, 20, 17, 13, 10], [1, 21, 15, 16, 3, 2], [8, 22, 17, 18, 9], [0, 12, 15, 19, 1], [6, 17, 20, 8, 7]]
theorem checkedRing3161_4172 : ReverseStar.ringCheck adjRow3161 orders3161_4172 = true := by decide +kernel
noncomputable def orders3162_4173 : Rules.Star.Rows := [[0, 16, 14, 15, 5, 19, 20], [7, 15, 13, 16, 17, 18, 8], [5, 13, 14, 7, 6], [0, 22, 17, 14, 13], [10, 18, 14, 16, 22, 11], [8, 14, 17, 10, 9], [3, 21, 20, 13, 5, 4], [0, 13, 19, 21, 1], [1, 20, 19, 3, 2], [0, 12, 11, 17, 16]]
theorem checkedRing3162_4173 : ReverseStar.ringCheck adjRow3162 orders3162_4173 = true := by decide +kernel
noncomputable def orders3163_4174 : Rules.Star.Rows := [[2, 16, 15, 14, 8, 18, 17], [6, 7, 8, 13, 15], [5, 6, 14, 13, 16, 19], [2, 3, 19, 15, 13], [1, 2, 13, 18, 20, 22, 21], [8, 9, 20, 17, 13], [3, 4, 5, 15, 16], [9, 10, 22, 17, 18], [0, 1, 17, 22, 12], [10, 11, 12, 21, 17, 20]]
theorem checkedRing3163_4174 : ReverseStar.ringCheck adjRow3163 orders3163_4174 = true := by decide +kernel
noncomputable def orders3164_4175 : Rules.Star.Rows := [[1, 2, 3, 14, 16, 20, 19], [3, 15, 17, 10, 16, 13], [3, 4, 18, 22, 21, 17, 14], [10, 11, 20, 13, 14], [9, 10, 14, 15, 21], [4, 5, 6, 22, 15], [0, 1, 13, 20, 12], [11, 12, 19, 13, 16], [8, 9, 17, 15, 22], [6, 7, 8, 21, 15, 18]]
theorem checkedRing3164_4175 : ReverseStar.ringCheck adjRow3164 orders3164_4175 = true := by decide +kernel
noncomputable def orders3165_4176 : Rules.Star.Rows := [[3, 15, 14, 7, 18, 17, 16], [6, 7, 13, 15, 19], [3, 4, 19, 14, 13], [1, 2, 3, 13, 17], [1, 16, 13, 18, 20, 22, 21], [7, 8, 9, 20, 17, 13], [4, 5, 6, 14, 15], [9, 10, 11, 22, 17, 18], [0, 1, 17, 22, 12], [11, 12, 21, 17, 20]]
theorem checkedRing3165_4176 : ReverseStar.ringCheck adjRow3165 orders3165_4176 = true := by decide +kernel
noncomputable def orders3166_4177 : Rules.Star.Rows := [[2, 16, 15, 14, 8, 18, 17], [6, 7, 8, 13, 15], [6, 14, 13, 16, 19], [2, 3, 4, 19, 15, 13], [1, 2, 13, 18, 20, 22, 21], [8, 9, 20, 17, 13], [4, 5, 6, 15, 16], [9, 10, 22, 17, 18], [0, 1, 17, 22, 12], [10, 11, 12, 21, 17, 20]]
theorem checkedRing3166_4177 : ReverseStar.ringCheck adjRow3166 orders3166_4177 = true := by decide +kernel
noncomputable def orders3167_4178 : Rules.Star.Rows := [[4, 16, 15, 14, 10, 18, 17], [10, 13, 15, 12, 11], [12, 14, 13, 16, 19], [3, 21, 19, 15, 13, 4], [4, 13, 18, 20, 22, 6, 5], [9, 20, 17, 13, 10], [0, 12, 15, 16, 21, 1], [8, 22, 17, 18, 9], [1, 19, 16, 3, 2], [6, 17, 20, 8, 7]]
theorem checkedRing3167_4178 : ReverseStar.ringCheck adjRow3167 orders3167_4178 = true := by decide +kernel
noncomputable def orders3168_4179 : Rules.Star.Rows := [[4, 17, 16, 11, 15, 14, 18], [9, 20, 18, 13, 15], [9, 14, 13, 11, 10], [11, 13, 17, 19, 21, 12], [2, 19, 16, 13, 4, 3], [4, 13, 14, 20, 22, 6, 5], [1, 21, 16, 17, 2], [8, 22, 18, 14, 9], [0, 12, 16, 19, 1], [6, 18, 20, 8, 7]]
theorem checkedRing3168_4179 : ReverseStar.ringCheck adjRow3168 orders3168_4179 = true := by decide +kernel
noncomputable def orders3170_4180 : Rules.Star.Rows := [[5, 16, 15, 14, 11, 18, 17], [11, 13, 15, 19, 12], [3, 21, 19, 14, 13, 16], [3, 15, 13, 5, 4], [5, 13, 18, 20, 22, 7, 6], [10, 20, 17, 13, 11], [0, 12, 14, 15, 21, 1], [9, 22, 17, 18, 10], [1, 19, 15, 3, 2], [7, 17, 20, 9, 8]]
theorem checkedRing3170_4180 : ReverseStar.ringCheck adjRow3170 orders3170_4180 = true := by decide +kernel
noncomputable def orders3171_4181 : Rules.Star.Rows := [[0, 17, 14, 15, 5, 20, 18], [8, 16, 15, 13, 17, 21, 9], [5, 13, 14, 16, 6], [6, 15, 14, 8, 7], [0, 22, 21, 14, 13], [0, 13, 20, 19, 1], [1, 18, 20, 3, 2], [3, 19, 18, 13, 5, 4], [9, 14, 17, 22, 11, 10], [0, 12, 11, 21, 17]]
theorem checkedRing3171_4181 : ReverseStar.ringCheck adjRow3171 orders3171_4181 = true := by decide +kernel
noncomputable def orders3173_4182 : Rules.Star.Rows := [[3, 14, 15, 7, 16, 17, 18], [3, 4, 19, 15, 13], [6, 7, 13, 14, 19], [7, 8, 20, 17, 13], [10, 22, 21, 18, 13, 16, 20], [1, 2, 3, 13, 17, 21], [4, 5, 6, 15, 14], [8, 9, 10, 17, 16], [0, 1, 18, 17, 22, 12], [10, 11, 12, 21, 17]]
theorem checkedRing3173_4182 : ReverseStar.ringCheck adjRow3173 orders3173_4182 = true := by decide +kernel
noncomputable def orders3174_4183 : Rules.Star.Rows := [[1, 14, 16, 15, 7, 19, 21], [0, 18, 16, 13, 1], [7, 13, 16, 17, 8], [10, 17, 15, 13, 14, 18, 11], [8, 15, 16, 10, 9], [0, 12, 11, 16, 14], [5, 20, 21, 13, 7, 6], [4, 22, 21, 19, 5], [1, 13, 19, 20, 22, 2], [2, 21, 20, 4, 3]]
theorem checkedRing3174_4183 : ReverseStar.ringCheck adjRow3174 orders3174_4183 = true := by decide +kernel
noncomputable def orders3175_4184 : Rules.Star.Rows := [[1, 14, 16, 15, 7, 19, 21], [0, 18, 16, 13, 1], [7, 13, 16, 9, 8], [9, 15, 13, 14, 18, 17, 10], [10, 16, 18, 12, 11], [0, 12, 17, 16, 14], [5, 20, 21, 13, 7, 6], [4, 22, 21, 19, 5], [1, 13, 19, 20, 22, 2], [2, 21, 20, 4, 3]]
theorem checkedRing3175_4184 : ReverseStar.ringCheck adjRow3175 orders3175_4184 = true := by decide +kernel
noncomputable def orders3176_4185 : Rules.Star.Rows := [[4, 15, 14, 8, 18, 17, 16], [7, 8, 13, 15, 19], [4, 5, 19, 14, 13], [2, 3, 4, 13, 17], [1, 2, 16, 13, 18, 20, 21], [8, 9, 22, 20, 17, 13], [5, 6, 7, 14, 15], [11, 12, 21, 17, 18, 22], [0, 1, 17, 20, 12], [9, 10, 11, 20, 18]]
theorem checkedRing3176_4185 : ReverseStar.ringCheck adjRow3176 orders3176_4185 = true := by decide +kernel
noncomputable def orders3177_4186 : Rules.Star.Rows := [[4, 14, 17, 10, 15, 19, 16], [2, 18, 20, 17, 13, 4, 3], [9, 22, 19, 13, 10], [4, 13, 19, 6, 5], [10, 13, 14, 20, 21], [0, 20, 14, 2, 1], [6, 16, 13, 15, 22, 7], [0, 12, 21, 17, 14, 18], [10, 17, 20, 12, 11], [7, 19, 15, 9, 8]]
theorem checkedRing3177_4186 : ReverseStar.ringCheck adjRow3177 orders3177_4186 = true := by decide +kernel
noncomputable def orders3178_4187 : Rules.Star.Rows := [[2, 3, 4, 14, 17], [4, 15, 18, 22, 21, 17, 13], [4, 16, 19, 8, 23, 18, 14], [4, 5, 20, 19, 15], [1, 2, 13, 14, 21], [10, 11, 22, 14, 15, 23], [7, 8, 15, 16, 20], [5, 6, 7, 19, 16], [0, 1, 17, 14, 22, 12], [11, 12, 21, 14, 18], [8, 9, 10, 18, 15]]
theorem checkedRing3178_4187 : ReverseStar.ringCheck adjRow3178 orders3178_4187 = true := by decide +kernel
noncomputable def orders3181_4188 : Rules.Star.Rows := [[4, 15, 14, 8, 18, 17, 16], [7, 8, 13, 15, 19], [4, 5, 19, 14, 13], [3, 4, 13, 17, 20], [1, 20, 16, 13, 18, 21], [8, 9, 23, 22, 21, 17, 13], [5, 6, 7, 14, 15], [1, 2, 3, 16, 17], [0, 1, 17, 18, 22, 12], [11, 12, 21, 18, 23], [9, 10, 11, 22, 18]]
theorem checkedRing3181_4188 : ReverseStar.ringCheck adjRow3181 orders3181_4188 = true := by decide +kernel
noncomputable def orders3182_4189 : Rules.Star.Rows := [[0, 14, 18, 19, 8, 16, 17], [0, 1, 15, 18, 13], [1, 2, 3, 18, 14], [8, 23, 22, 17, 13], [0, 13, 16, 22, 11, 12], [3, 20, 19, 13, 14, 15], [6, 7, 8, 13, 18, 20, 21], [3, 4, 21, 19, 18], [4, 5, 6, 19, 20], [10, 11, 17, 16, 23], [8, 9, 10, 22, 16]]
theorem checkedRing3182_4189 : ReverseStar.ringCheck adjRow3182 orders3182_4189 = true := by decide +kernel
noncomputable def orders3185_4190 : Rules.Star.Rows := [[2, 15, 18, 10, 19, 14, 17], [6, 22, 17, 13, 19, 21, 7], [0, 16, 18, 13, 2, 1], [0, 12, 20, 18, 15], [2, 13, 14, 22, 23], [10, 13, 15, 16, 20], [9, 21, 14, 13, 10], [10, 18, 16, 12, 11], [7, 14, 19, 9, 8], [4, 23, 17, 14, 6, 5], [2, 17, 22, 4, 3]]
theorem checkedRing3185_4190 : ReverseStar.ringCheck adjRow3185 orders3185_4190 = true := by decide +kernel
noncomputable def orders3186_4191 : Rules.Star.Rows := [[2, 15, 18, 10, 19, 14, 17], [7, 21, 22, 17, 13, 19, 8], [0, 16, 18, 13, 2, 1], [0, 12, 20, 18, 15], [2, 13, 14, 22, 23], [10, 13, 15, 16, 20], [8, 14, 13, 10, 9], [10, 18, 16, 12, 11], [5, 22, 14, 7, 6], [4, 23, 17, 14, 21, 5], [2, 17, 22, 4, 3]]
theorem checkedRing3186_4191 : ReverseStar.ringCheck adjRow3186 orders3186_4191 = true := by decide +kernel
noncomputable def orders3187_4192 : Rules.Star.Rows := [[5, 6, 16, 17, 13, 14, 15], [12, 17, 20, 18, 14], [1, 19, 15, 12, 13, 18], [3, 4, 5, 12, 14, 19], [6, 7, 8, 17, 12], [8, 9, 10, 20, 13, 12, 16], [0, 1, 14, 13, 20, 11], [1, 2, 3, 15, 14], [10, 11, 18, 13, 17]]
theorem checkedRing3187_4192 : ReverseStar.ringCheck adjRow3187 orders3187_4192 = true := by decide +kernel
noncomputable def orders3188_4193 : Rules.Star.Rows := [[0, 1, 2, 15, 14, 13, 18], [7, 8, 19, 18, 12, 14, 17], [12, 15, 16, 17, 13], [2, 3, 16, 14, 12], [3, 4, 5, 17, 14, 15], [5, 6, 7, 13, 14, 16], [0, 12, 13, 19, 20, 11], [8, 9, 20, 18, 13], [9, 10, 11, 18, 19]]
theorem checkedRing3188_4193 : ReverseStar.ringCheck adjRow3188 orders3188_4193 = true := by decide +kernel
noncomputable def orders3189_4194 : Rules.Star.Rows := [[1, 2, 3, 18, 13, 14, 15], [9, 16, 14, 12, 18, 19, 20], [12, 13, 16, 17, 15], [0, 1, 12, 14, 17], [9, 10, 11, 17, 14, 13], [0, 15, 14, 16, 11], [3, 4, 5, 19, 13, 12], [5, 6, 7, 20, 13, 18], [7, 8, 9, 13, 19]]
theorem checkedRing3189_4194 : ReverseStar.ringCheck adjRow3189 orders3189_4194 = true := by decide +kernel
noncomputable def orders3190_4195 : Rules.Star.Rows := [[4, 5, 6, 17, 15, 14, 13], [2, 3, 4, 12, 14, 16, 18], [12, 15, 19, 20, 16, 13], [8, 9, 19, 14, 12, 17], [0, 18, 13, 14, 20, 11], [6, 7, 8, 15, 12], [0, 1, 2, 13, 16], [9, 10, 20, 14, 15], [10, 11, 16, 14, 19]]
theorem checkedRing3190_4195 : ReverseStar.ringCheck adjRow3190 orders3190_4195 = true := by decide +kernel
noncomputable def orders3191_4196 : Rules.Star.Rows := [[3, 4, 5, 15, 16, 13, 14], [12, 16, 20, 17, 14], [1, 2, 3, 12, 13, 17], [5, 18, 19, 16, 12], [9, 10, 20, 13, 12, 15, 19], [0, 1, 14, 13, 20, 11], [5, 6, 7, 19, 15], [7, 8, 9, 16, 15, 18], [10, 11, 17, 13, 16]]
theorem checkedRing3191_4196 : ReverseStar.ringCheck adjRow3191 orders3191_4196 = true := by decide +kernel
noncomputable def orders3192_4197 : Rules.Star.Rows := [[0, 1, 2, 20, 19, 15, 14], [0, 13, 15, 16, 17, 18, 12], [5, 6, 16, 14, 13, 19], [6, 7, 21, 17, 14, 15], [9, 10, 18, 14, 16, 21], [10, 11, 12, 14, 17], [4, 5, 15, 13, 20], [2, 3, 4, 19, 13], [7, 8, 9, 17, 16]]
theorem checkedRing3192_4197 : ReverseStar.ringCheck adjRow3192 orders3192_4197 = true := by decide +kernel
noncomputable def orders3193_4198 : Rules.Star.Rows := [[5, 17, 16, 14, 15, 20, 21], [0, 19, 18, 15, 13, 16, 1], [9, 20, 13, 14, 18, 10], [1, 14, 13, 17, 3, 2], [3, 16, 13, 5, 4], [10, 15, 14, 19, 11], [0, 12, 11, 18, 14], [7, 21, 13, 15, 9, 8], [5, 13, 20, 7, 6]]
theorem checkedRing3193_4198 : ReverseStar.ringCheck adjRow3193 orders3193_4198 = true := by decide +kernel
noncomputable def orders3194_4199 : Rules.Star.Rows := [[7, 8, 14, 15, 16, 17, 18], [8, 9, 10, 15, 13], [10, 21, 19, 16, 13, 14], [1, 2, 17, 13, 15, 19], [2, 3, 4, 20, 18, 13, 16], [6, 7, 13, 17, 20], [0, 1, 16, 15, 21, 12], [4, 5, 6, 18, 17], [10, 11, 12, 19, 15]]
theorem checkedRing3194_4199 : ReverseStar.ringCheck adjRow3194 orders3194_4199 = true := by decide +kernel
noncomputable def orders3195_4200 : Rules.Star.Rows := [[0, 14, 15, 16, 17, 18, 19], [0, 1, 2, 15, 13], [2, 3, 16, 13, 14], [3, 4, 17, 13, 15], [4, 5, 6, 18, 13, 16], [6, 7, 8, 20, 19, 13, 17], [0, 13, 18, 20, 21, 12], [8, 9, 10, 21, 19, 18], [10, 11, 12, 19, 20]]
theorem checkedRing3195_4200 : ReverseStar.ringCheck adjRow3195 orders3195_4200 = true := by decide +kernel
noncomputable def orders3196_4201 : Rules.Star.Rows := [[7, 8, 21, 14, 18], [10, 11, 19, 18, 13, 21], [0, 1, 16, 17, 18, 19, 12], [1, 2, 3, 20, 17, 15], [5, 6, 18, 15, 16, 20], [6, 7, 13, 14, 19, 15, 17], [11, 12, 15, 18, 14], [3, 4, 5, 17, 16], [8, 9, 10, 14, 13]]
theorem checkedRing3196_4201 : ReverseStar.ringCheck adjRow3196 orders3196_4201 = true := by decide +kernel
noncomputable def orders3197_4202 : Rules.Star.Rows := [[1, 2, 14, 15, 16, 17, 18], [2, 3, 4, 15, 13], [4, 5, 19, 16, 13, 14], [7, 8, 17, 13, 15, 19], [8, 9, 21, 20, 18, 13, 16], [0, 1, 13, 17, 20, 12], [5, 6, 7, 16, 15], [11, 12, 18, 17, 21], [9, 10, 11, 20, 17]]
theorem checkedRing3197_4202 : ReverseStar.ringCheck adjRow3197 orders3197_4202 = true := by decide +kernel
noncomputable def orders3198_4203 : Rules.Star.Rows := [[3, 14, 15, 16, 17, 18, 19], [3, 4, 5, 15, 13], [5, 6, 7, 16, 13, 14], [7, 8, 20, 17, 13, 15], [10, 21, 18, 13, 16, 20], [0, 1, 19, 13, 17, 21, 12], [1, 2, 3, 13, 18], [8, 9, 10, 17, 16], [10, 11, 12, 18, 17]]
theorem checkedRing3198_4203 : ReverseStar.ringCheck adjRow3198 orders3198_4203 = true := by decide +kernel
noncomputable def orders3199_4204 : Rules.Star.Rows := [[6, 7, 18, 17, 16, 15, 14], [4, 5, 6, 13, 15], [2, 3, 4, 14, 13, 16], [1, 2, 15, 13, 17, 19], [12, 19, 16, 13, 18, 20], [7, 8, 9, 21, 20, 17, 13], [0, 1, 16, 17, 12], [11, 12, 17, 18, 21], [9, 10, 11, 20, 18]]
theorem checkedRing3199_4204 : ReverseStar.ringCheck adjRow3199 orders3199_4204 = true := by decide +kernel
noncomputable def orders3169_4205 : Rules.Star.Rows := [[10, 11, 12, 17, 14], [10, 13, 17, 20, 21, 18, 15], [5, 22, 19, 16, 10, 14, 18], [8, 9, 10, 15, 19], [0, 1, 20, 14, 13, 12], [4, 5, 15, 14, 21], [7, 8, 16, 15, 22], [1, 2, 21, 14, 17], [2, 3, 4, 18, 14, 20], [5, 6, 7, 19, 15]]
theorem checkedRing3169_4205 : ReverseStar.ringCheck adjRow3169 orders3169_4205 = true := by decide +kernel
noncomputable def orders3172_4206 : Rules.Star.Rows := [[1, 14, 22, 8, 15, 19, 16], [1, 2, 18, 17, 20, 22, 13], [8, 9, 10, 19, 13], [0, 1, 13, 19, 21], [4, 5, 20, 14, 18], [2, 3, 4, 17, 14], [10, 11, 21, 16, 13, 15], [5, 6, 22, 14, 17], [0, 16, 19, 11, 12], [6, 7, 8, 13, 14, 20]]
theorem checkedRing3172_4206 : ReverseStar.ringCheck adjRow3172 orders3172_4206 = true := by decide +kernel
noncomputable def orders3179_4207 : Rules.Star.Rows := [[3, 16, 15, 14, 11, 19, 18], [0, 12, 11, 13, 15], [0, 14, 13, 16, 17], [2, 17, 15, 13, 3], [0, 15, 16, 2, 1], [3, 13, 19, 20, 22, 23, 21], [9, 20, 18, 13, 11, 10], [8, 22, 18, 19, 9], [3, 18, 23, 5, 4], [7, 23, 18, 20, 8], [5, 21, 18, 22, 7, 6]]
theorem checkedRing3179_4207 : ReverseStar.ringCheck adjRow3179 orders3179_4207 = true := by decide +kernel
noncomputable def orders3183_4208 : Rules.Star.Rows := [[9, 10, 11, 16, 20], [11, 12, 17, 21, 22, 18, 15], [11, 14, 18, 19, 16], [6, 23, 20, 13, 11, 15, 19], [0, 1, 21, 14, 12], [4, 5, 19, 15, 14, 22], [5, 6, 16, 15, 18], [8, 9, 13, 16, 23], [1, 2, 3, 22, 14, 17], [3, 4, 18, 14, 21], [6, 7, 8, 20, 16]]
theorem checkedRing3183_4208 : ReverseStar.ringCheck adjRow3183 orders3183_4208 = true := by decide +kernel
noncomputable def orders3184_4209 : Rules.Star.Rows := [[6, 7, 17, 20, 16], [4, 5, 6, 15, 18], [6, 16, 19, 22, 21, 18, 14], [6, 13, 20, 10, 23, 19, 15], [7, 8, 9, 20, 13], [2, 3, 4, 14, 15, 21], [12, 22, 15, 16, 23], [9, 10, 16, 13, 17], [1, 2, 18, 15, 22], [0, 1, 21, 15, 19, 12], [10, 11, 12, 19, 16]]
theorem checkedRing3184_4209 : ReverseStar.ringCheck adjRow3184 orders3184_4209 = true := by decide +kernel
end DFlat.Cartwheel.Cover
