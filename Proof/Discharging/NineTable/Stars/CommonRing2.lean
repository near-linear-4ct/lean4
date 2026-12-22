import ReverseStar
import AdjProbeRows2
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders138_2839 : Rules.Star.Rows := [[3, 4, 17, 19, 18], [4, 5, 6, 16, 17], [9, 10, 17, 16, 15], [7, 8, 9, 14, 16], [6, 7, 15, 14, 17, 13], [4, 13, 16, 14, 10, 19, 12], [1, 2, 3, 12, 19, 20], [10, 11, 20, 18, 12, 17], [0, 1, 18, 19, 11]]
theorem checkedRing138_2839 : ReverseStar.ringCheck adjRow138 orders138_2839 = true := by decide +kernel
noncomputable def orders139_2840 : Rules.Star.Rows := [[1, 14, 19, 18, 13, 15], [3, 15, 12, 18, 5, 4], [1, 20, 17, 16, 8, 19, 12], [1, 12, 13, 3, 2], [8, 14, 17, 10, 9], [10, 16, 14, 20, 11], [5, 13, 12, 19, 6], [6, 18, 12, 14, 8, 7], [0, 11, 17, 14, 1]]
theorem checkedRing139_2840 : ReverseStar.ringCheck adjRow139 orders139_2840 = true := by decide +kernel
noncomputable def orders128_2841 : Rules.Star.Rows := [[3, 4, 5, 17, 18, 12], [1, 2, 3, 11, 18], [5, 6, 16, 14, 15, 17], [8, 9, 15, 13, 16], [9, 10, 19, 18, 17, 13, 14], [6, 7, 8, 14, 13], [5, 13, 15, 18, 11], [1, 12, 11, 17, 15, 19], [0, 1, 18, 15, 10]]
theorem checkedRing128_2841 : ReverseStar.ringCheck adjRow128 orders128_2841 = true := by decide +kernel
noncomputable def orders129_2842 : Rules.Star.Rows := [[1, 2, 16, 18, 19], [13, 16, 14, 15, 17], [6, 7, 8, 16, 12, 17], [2, 3, 4, 15, 12, 16], [4, 5, 17, 12, 14], [2, 14, 12, 13, 8, 18, 11], [5, 6, 13, 12, 15], [8, 9, 10, 19, 11, 16], [0, 1, 11, 18, 10]]
theorem checkedRing129_2842 : ReverseStar.ringCheck adjRow129 orders129_2842 = true := by decide +kernel
noncomputable def orders130_2843 : Rules.Star.Rows := [[7, 8, 16, 15, 17], [8, 9, 10, 19, 13, 16], [1, 2, 16, 12, 19], [2, 3, 4, 18, 15, 16], [11, 16, 14, 18, 17], [2, 14, 15, 11, 8, 12, 13], [6, 7, 11, 15, 18], [4, 5, 6, 17, 15, 14], [0, 1, 13, 12, 10]]
theorem checkedRing130_2843 : ReverseStar.ringCheck adjRow130 orders130_2843 = true := by decide +kernel
noncomputable def orders131_2844 : Rules.Star.Rows := [[2, 13, 18, 6, 19, 16], [1, 20, 14, 17, 18, 12, 2], [10, 17, 13, 20, 11], [3, 16, 19, 5, 4], [2, 12, 19, 15, 3], [8, 18, 13, 14, 10, 9], [6, 12, 13, 17, 8, 7], [5, 15, 16, 12, 6], [0, 11, 14, 13, 1]]
theorem checkedRing131_2844 : ReverseStar.ringCheck adjRow131 orders131_2844 = true := by decide +kernel
noncomputable def orders132_2845 : Rules.Star.Rows := [[4, 15, 16, 8, 14, 20, 17], [5, 6, 7, 16, 15], [8, 9, 10, 20, 12], [4, 5, 13, 16, 12], [7, 8, 12, 15, 13], [3, 4, 12, 20, 18, 19], [0, 1, 19, 17, 20, 11], [1, 2, 3, 17, 18], [10, 11, 18, 17, 12, 14]]
theorem checkedRing132_2845 : ReverseStar.ringCheck adjRow132 orders132_2845 = true := by decide +kernel
noncomputable def orders133_2846 : Rules.Star.Rows := [[4, 5, 15, 13, 20], [1, 2, 20, 12, 15], [5, 6, 7, 17, 15], [1, 13, 12, 5, 14, 17, 18], [7, 8, 9, 19, 17], [7, 16, 19, 18, 15, 14], [0, 1, 15, 17, 19, 11], [9, 10, 11, 18, 17, 16], [2, 3, 4, 12, 13]]
theorem checkedRing133_2846 : ReverseStar.ringCheck adjRow133 orders133_2846 = true := by decide +kernel
noncomputable def orders134_2847 : Rules.Star.Rows := [[3, 4, 5, 17, 13], [3, 12, 17, 15, 20, 16], [7, 8, 19, 18, 15], [7, 14, 18, 11, 20, 13, 17], [1, 2, 3, 13, 20], [5, 6, 7, 15, 13, 12], [10, 11, 15, 14, 19], [8, 9, 10, 18, 14], [0, 1, 16, 13, 15, 11]]
theorem checkedRing134_2847 : ReverseStar.ringCheck adjRow134 orders134_2847 = true := by decide +kernel
noncomputable def orders135_2848 : Rules.Star.Rows := [[1, 2, 19, 14, 20], [3, 4, 15, 16, 17], [9, 10, 11, 20, 12, 19], [4, 5, 6, 18, 16, 13], [8, 9, 19, 17, 13, 15, 18], [2, 3, 13, 16, 19], [6, 7, 8, 16, 15], [2, 17, 16, 9, 14, 12], [0, 1, 12, 14, 11]]
theorem checkedRing135_2848 : ReverseStar.ringCheck adjRow135 orders135_2848 = true := by decide +kernel
noncomputable def orders136_2849 : Rules.Star.Rows := [[5, 14, 13, 10, 15, 17], [10, 12, 14, 19, 18, 20, 11], [4, 19, 13, 12, 5], [9, 16, 17, 12, 10], [7, 17, 15, 9, 8], [5, 12, 15, 16, 7, 6], [1, 20, 13, 19, 3, 2], [3, 18, 13, 14, 4], [0, 11, 13, 18, 1]]
theorem checkedRing136_2849 : ReverseStar.ringCheck adjRow136 orders136_2849 = true := by decide +kernel
noncomputable def orders137_2850 : Rules.Star.Rows := [[5, 16, 14, 11, 20, 18, 19], [8, 9, 14, 16, 15], [9, 10, 11, 12, 16, 13], [6, 7, 8, 13, 16], [5, 6, 15, 13, 14, 12], [2, 3, 4, 19, 18], [1, 2, 17, 19, 12, 20], [4, 5, 12, 18, 17], [0, 1, 18, 12, 11]]
theorem checkedRing137_2850 : ReverseStar.ringCheck adjRow137 orders137_2850 = true := by decide +kernel
noncomputable def orders142_2851 : Rules.Star.Rows := [[5, 6, 16, 17, 15, 12], [3, 4, 5, 11, 15], [0, 1, 15, 17, 14, 10], [8, 9, 10, 13, 17, 16], [1, 2, 3, 12, 11, 17, 13], [6, 7, 8, 14, 17, 11], [11, 16, 14, 13, 15]]
theorem checkedRing142_2851 : ReverseStar.ringCheck adjRow142 orders142_2851 = true := by decide +kernel
noncomputable def orders143_2852 : Rules.Star.Rows := [[7, 13, 14, 18, 16, 17, 15], [7, 8, 9, 14, 12], [9, 10, 11, 18, 12, 13], [5, 6, 7, 12, 17], [1, 2, 3, 17, 12, 18], [3, 4, 5, 15, 12, 16], [0, 1, 16, 12, 14, 11]]
theorem checkedRing143_2852 : ReverseStar.ringCheck adjRow143 orders143_2852 = true := by decide +kernel
noncomputable def orders144_2853 : Rules.Star.Rows := [[12, 13, 14, 17, 15], [5, 6, 7, 16, 14, 13], [3, 4, 5, 13, 10, 15], [5, 11, 14, 10, 12], [10, 13, 11, 16, 17], [1, 2, 3, 12, 10, 17], [7, 8, 9, 17, 14, 11], [0, 1, 15, 10, 14, 16, 9]]
theorem checkedRing144_2853 : ReverseStar.ringCheck adjRow144 orders144_2853 = true := by decide +kernel
noncomputable def orders145_2854 : Rules.Star.Rows := [[12, 16, 17, 13, 14, 18], [1, 2, 3, 15, 16, 11, 18], [6, 7, 8, 14, 11, 17], [8, 9, 10, 18, 11, 13], [3, 4, 5, 16, 12], [5, 17, 11, 12, 15], [5, 6, 13, 11, 16], [0, 1, 12, 11, 14, 10]]
theorem checkedRing145_2854 : ReverseStar.ringCheck adjRow145 orders145_2854 = true := by decide +kernel
noncomputable def orders146_2855 : Rules.Star.Rows := [[3, 4, 5, 13, 15, 14, 12], [1, 2, 3, 11, 14, 18], [5, 6, 7, 15, 11], [11, 15, 17, 16, 18, 12], [7, 8, 17, 14, 11, 13], [9, 10, 18, 14, 17], [8, 9, 16, 14, 15], [0, 1, 12, 14, 16, 10]]
theorem checkedRing146_2855 : ReverseStar.ringCheck adjRow146 orders146_2855 = true := by decide +kernel
noncomputable def orders147_2856 : Rules.Star.Rows := [[6, 7, 8, 12, 15, 14], [8, 9, 10, 18, 13, 15, 11], [1, 2, 17, 15, 12, 18], [5, 6, 11, 15, 16], [11, 12, 13, 17, 16, 14], [3, 4, 5, 14, 15, 17], [2, 3, 16, 15, 13], [0, 1, 13, 12, 10]]
theorem checkedRing147_2856 : ReverseStar.ringCheck adjRow147 orders147_2856 = true := by decide +kernel
noncomputable def orders148_2857 : Rules.Star.Rows := [[7, 8, 9, 13, 12], [5, 6, 7, 11, 13, 14, 15], [9, 10, 18, 14, 12, 11], [12, 13, 18, 17, 16, 15], [3, 4, 5, 12, 14, 16], [2, 3, 15, 14, 17], [1, 2, 16, 14, 18], [0, 1, 17, 14, 13, 10]]
theorem checkedRing148_2857 : ReverseStar.ringCheck adjRow148 orders148_2857 = true := by decide +kernel
noncomputable def orders149_2858 : Rules.Star.Rows := [[4, 5, 6, 13, 12, 15], [11, 13, 14, 16, 17, 15], [6, 7, 14, 12, 11], [7, 8, 16, 12, 13], [2, 3, 4, 11, 12, 17], [8, 9, 10, 18, 17, 12, 14], [1, 2, 15, 12, 16, 18], [0, 1, 17, 16, 10]]
theorem checkedRing149_2858 : ReverseStar.ringCheck adjRow149 orders149_2858 = true := by decide +kernel
noncomputable def orders150_2859 : Rules.Star.Rows := [[2, 3, 4, 16, 14, 13], [1, 13, 14, 17, 15, 18], [1, 2, 11, 14, 12], [11, 16, 17, 12, 13], [8, 9, 10, 18, 12, 17], [4, 5, 6, 17, 14, 11], [6, 7, 8, 15, 12, 14, 16], [0, 1, 12, 15, 10]]
theorem checkedRing150_2859 : ReverseStar.ringCheck adjRow150 orders150_2859 = true := by decide +kernel
noncomputable def orders151_2860 : Rules.Star.Rows := [[13, 15, 14, 17, 16], [8, 9, 10, 18, 13, 16], [1, 15, 11, 16, 12, 18], [3, 4, 5, 17, 11, 15], [1, 2, 3, 14, 11, 13], [6, 7, 8, 12, 13, 11, 17], [5, 6, 16, 11, 14], [0, 1, 13, 12, 10]]
theorem checkedRing151_2860 : ReverseStar.ringCheck adjRow151 orders151_2860 = true := by decide +kernel
noncomputable def orders152_2861 : Rules.Star.Rows := [[5, 6, 7, 13, 14, 12], [3, 4, 5, 11, 14, 15], [7, 8, 9, 17, 14, 11], [11, 13, 17, 15, 12], [3, 12, 14, 17, 16], [1, 2, 3, 15, 17, 18], [9, 10, 18, 16, 15, 14, 13], [0, 1, 16, 17, 10]]
theorem checkedRing152_2861 : ReverseStar.ringCheck adjRow152 orders152_2861 = true := by decide +kernel
noncomputable def orders153_2862 : Rules.Star.Rows := [[5, 6, 7, 15, 13, 12], [4, 5, 11, 13, 14], [11, 15, 17, 14, 12], [3, 4, 12, 13, 17, 16], [7, 8, 9, 17, 13, 11], [1, 2, 3, 14, 17, 18], [9, 10, 18, 16, 14, 13, 15], [0, 1, 16, 17, 10]]
theorem checkedRing153_2862 : ReverseStar.ringCheck adjRow153 orders153_2862 = true := by decide +kernel
noncomputable def orders154_2863 : Rules.Star.Rows := [[1, 2, 13, 18, 17, 19], [2, 3, 4, 14, 18, 12], [4, 5, 6, 18, 13], [0, 1, 19, 16, 11], [9, 10, 11, 15, 19, 17], [7, 8, 9, 16, 19, 12, 18], [6, 7, 17, 12, 13, 14], [1, 12, 17, 16, 15]]
theorem checkedRing154_2863 : ReverseStar.ringCheck adjRow154 orders154_2863 = true := by decide +kernel
noncomputable def orders155_2864 : Rules.Star.Rows := [[7, 14, 13, 19, 18, 15], [9, 10, 11, 19, 12, 14], [7, 8, 9, 13, 12], [7, 12, 18, 16, 17], [3, 4, 5, 17, 15, 18], [5, 6, 7, 15, 16], [1, 2, 3, 16, 15, 12, 19], [0, 1, 18, 12, 13, 11]]
theorem checkedRing155_2864 : ReverseStar.ringCheck adjRow155 orders155_2864 = true := by decide +kernel
noncomputable def orders156_2865 : Rules.Star.Rows := [[6, 7, 8, 17, 13, 14], [3, 4, 14, 12, 17, 16], [4, 5, 6, 12, 13], [1, 16, 17, 18, 19], [1, 2, 3, 13, 17, 15], [8, 9, 18, 15, 16, 13, 12], [9, 10, 11, 19, 15, 17], [0, 1, 15, 18, 11]]
theorem checkedRing156_2865 : ReverseStar.ringCheck adjRow156 orders156_2865 = true := by decide +kernel
noncomputable def orders157_2866 : Rules.Star.Rows := [[3, 4, 5, 18, 13, 14], [7, 8, 15, 14, 12, 18], [1, 2, 3, 12, 13, 15, 19], [8, 9, 16, 19, 14, 13], [9, 10, 11, 17, 19, 15], [0, 1, 19, 16, 11], [5, 6, 7, 13, 12], [1, 14, 15, 16, 17]]
theorem checkedRing157_2866 : ReverseStar.ringCheck adjRow157 orders157_2866 = true := by decide +kernel
noncomputable def orders158_2867 : Rules.Star.Rows := [[6, 7, 8, 13, 14], [8, 9, 16, 14, 12], [5, 6, 12, 13, 16, 15], [3, 4, 5, 14, 16, 18, 17], [9, 10, 18, 15, 14, 13], [1, 2, 3, 15, 18, 19], [10, 11, 19, 17, 15, 16], [0, 1, 17, 18, 11]]
theorem checkedRing158_2867 : ReverseStar.ringCheck adjRow158 orders158_2867 = true := by decide +kernel
noncomputable def orders159_2868 : Rules.Star.Rows := [[6, 7, 13, 18, 15, 17], [7, 8, 9, 14, 18, 12], [9, 10, 11, 19, 18, 13], [2, 3, 16, 17, 12, 18], [3, 4, 5, 17, 15], [5, 6, 12, 15, 16], [1, 2, 15, 12, 13, 14, 19], [0, 1, 18, 14, 11]]
theorem checkedRing159_2868 : ReverseStar.ringCheck adjRow159 orders159_2868 = true := by decide +kernel
noncomputable def orders160_2869 : Rules.Star.Rows := [[7, 8, 15, 18, 17], [2, 3, 4, 18, 15, 16], [9, 10, 11, 19, 16, 15], [8, 9, 14, 16, 13, 18, 12], [1, 2, 13, 15, 14, 19], [5, 6, 7, 12, 18], [4, 5, 17, 12, 15, 13], [0, 1, 16, 14, 11]]
theorem checkedRing160_2869 : ReverseStar.ringCheck adjRow160 orders160_2869 = true := by decide +kernel
noncomputable def orders161_2870 : Rules.Star.Rows := [[5, 6, 7, 17, 18, 14], [9, 10, 11, 19, 16, 15, 18], [3, 4, 5, 12, 18, 15], [2, 3, 14, 18, 13, 16], [1, 2, 15, 13, 19], [7, 8, 9, 18, 12], [9, 13, 15, 14, 12, 17], [0, 1, 16, 13, 11]]
theorem checkedRing161_2870 : ReverseStar.ringCheck adjRow161 orders161_2870 = true := by decide +kernel
noncomputable def orders162_2871 : Rules.Star.Rows := [[9, 10, 16, 13, 14, 15], [4, 5, 14, 12, 16, 17], [5, 6, 7, 15, 12, 13], [7, 8, 9, 12, 14], [10, 11, 18, 19, 17, 13, 12], [2, 3, 4, 13, 16, 19], [0, 1, 19, 16, 11], [1, 2, 17, 16, 18]]
theorem checkedRing162_2871 : ReverseStar.ringCheck adjRow162 orders162_2871 = true := by decide +kernel
noncomputable def orders163_2872 : Rules.Star.Rows := [[6, 7, 8, 13, 14], [8, 9, 18, 14, 12], [5, 6, 12, 13, 18, 15, 16], [11, 19, 17, 16, 14, 18], [3, 4, 5, 14, 15, 17], [1, 2, 3, 16, 15, 19], [9, 10, 11, 15, 14, 13], [0, 1, 17, 15, 11]]
theorem checkedRing163_2872 : ReverseStar.ringCheck adjRow163 orders163_2872 = true := by decide +kernel
noncomputable def orders164_2873 : Rules.Star.Rows := [[6, 7, 13, 16, 15, 19], [7, 8, 9, 16, 12], [10, 11, 17, 18, 15, 16], [3, 4, 19, 12, 16, 14, 18], [9, 10, 14, 15, 12, 13], [0, 1, 18, 14, 11], [1, 2, 3, 15, 14, 17], [4, 5, 6, 12, 15]]
theorem checkedRing164_2873 : ReverseStar.ringCheck adjRow164 orders164_2873 = true := by decide +kernel
noncomputable def orders165_2874 : Rules.Star.Rows := [[2, 3, 4, 15, 13, 18, 14], [6, 7, 17, 18, 12, 15], [1, 2, 12, 18, 16, 19], [4, 5, 6, 13, 12], [9, 10, 11, 19, 14, 18], [7, 8, 9, 18, 13], [9, 16, 14, 12, 13, 17], [0, 1, 14, 16, 11]]
theorem checkedRing165_2874 : ReverseStar.ringCheck adjRow165 orders165_2874 = true := by decide +kernel
noncomputable def orders166_2875 : Rules.Star.Rows := [[0, 1, 16, 15, 13, 11], [9, 10, 11, 12, 15], [6, 7, 19, 16, 18, 17], [8, 9, 13, 12, 16, 19], [1, 2, 18, 14, 19, 15, 12], [4, 5, 6, 14, 18], [2, 3, 4, 17, 14, 16], [7, 8, 15, 16, 14]]
theorem checkedRing166_2875 : ReverseStar.ringCheck adjRow166 orders166_2875 = true := by decide +kernel
noncomputable def orders167_2876 : Rules.Star.Rows := [[7, 8, 9, 14, 13], [5, 6, 7, 12, 14, 16], [9, 10, 19, 16, 13, 12], [3, 4, 5, 16, 18], [5, 13, 14, 19, 17, 18, 15], [0, 1, 18, 16, 19, 11], [1, 2, 3, 15, 16, 17], [10, 11, 17, 16, 14]]
theorem checkedRing167_2876 : ReverseStar.ringCheck adjRow167 orders167_2876 = true := by decide +kernel
noncomputable def orders168_2877 : Rules.Star.Rows := [[9, 10, 11, 16, 18], [4, 5, 6, 15, 14, 17], [8, 9, 18, 17, 13, 15], [6, 7, 8, 14, 13], [0, 1, 19, 18, 12, 11], [2, 3, 4, 13, 14, 18, 19], [9, 12, 16, 19, 17, 14], [1, 2, 17, 18, 16]]
theorem checkedRing168_2877 : ReverseStar.ringCheck adjRow168 orders168_2877 = true := by decide +kernel
noncomputable def orders169_2878 : Rules.Star.Rows := [[6, 7, 8, 13, 17, 15], [8, 9, 10, 17, 12], [4, 5, 6, 15, 16], [6, 12, 17, 18, 16, 14], [2, 3, 4, 14, 15, 18], [10, 11, 19, 18, 15, 12, 13], [1, 2, 16, 15, 17, 19], [0, 1, 18, 17, 11]]
theorem checkedRing169_2878 : ReverseStar.ringCheck adjRow169 orders169_2878 = true := by decide +kernel
noncomputable def orders170_2879 : Rules.Star.Rows := [[4, 5, 6, 15, 14, 13], [3, 4, 12, 14, 19, 17, 18], [8, 16, 19, 13, 12, 15], [6, 7, 8, 14, 12], [8, 9, 10, 19, 14], [0, 1, 18, 13, 19, 11], [1, 2, 3, 13, 17], [10, 11, 17, 13, 14, 16]]
theorem checkedRing170_2879 : ReverseStar.ringCheck adjRow170 orders170_2879 = true := by decide +kernel
noncomputable def orders171_2880 : Rules.Star.Rows := [[5, 6, 18, 15, 13, 14], [1, 2, 3, 14, 12, 15], [3, 4, 5, 12, 13], [1, 13, 12, 18, 17, 16, 19], [9, 10, 11, 19, 15, 17], [8, 9, 16, 15, 18], [6, 7, 8, 17, 15, 12], [0, 1, 15, 16, 11]]
theorem checkedRing171_2880 : ReverseStar.ringCheck adjRow171 orders171_2880 = true := by decide +kernel
noncomputable def orders172_2881 : Rules.Star.Rows := [[5, 6, 7, 15, 13, 14], [3, 14, 12, 15, 16, 18], [3, 4, 5, 12, 13], [7, 8, 9, 17, 16, 13, 12], [1, 18, 13, 15, 17, 19], [9, 10, 11, 19, 16, 15], [1, 2, 3, 13, 16], [0, 1, 16, 17, 11]]
theorem checkedRing172_2881 : ReverseStar.ringCheck adjRow172 orders172_2881 = true := by decide +kernel
noncomputable def orders173_2882 : Rules.Star.Rows := [[7, 8, 9, 13, 14], [9, 10, 11, 16, 14, 12], [7, 12, 13, 16, 18, 15], [5, 6, 7, 14, 18], [11, 19, 17, 18, 14, 13], [1, 2, 3, 18, 16, 19], [3, 4, 5, 15, 14, 16, 17], [0, 1, 17, 16, 11]]
theorem checkedRing173_2882 : ReverseStar.ringCheck adjRow173 orders173_2882 = true := by decide +kernel
noncomputable def orders174_2883 : Rules.Star.Rows := [[1, 2, 15, 14, 16, 18, 19], [3, 4, 5, 17, 14, 15], [7, 16, 12, 15, 13, 17], [2, 3, 13, 14, 12], [7, 8, 9, 18, 12, 14], [5, 6, 7, 14, 13], [9, 10, 11, 19, 12, 16], [0, 1, 12, 18, 11]]
theorem checkedRing174_2883 : ReverseStar.ringCheck adjRow174 orders174_2883 = true := by decide +kernel
noncomputable def orders175_2884 : Rules.Star.Rows := [[7, 8, 9, 15, 13], [6, 7, 12, 15, 14], [5, 6, 13, 15, 17, 16], [9, 17, 14, 13, 12], [5, 14, 17, 20, 18, 19], [9, 10, 11, 20, 16, 14, 15], [1, 2, 3, 19, 16, 20], [3, 4, 5, 16, 18], [0, 1, 18, 16, 17, 11]]
theorem checkedRing175_2884 : ReverseStar.ringCheck adjRow175 orders175_2884 = true := by decide +kernel
noncomputable def orders176_2885 : Rules.Star.Rows := [[1, 2, 14, 19, 17, 18, 20], [5, 6, 7, 19, 14, 15], [2, 16, 15, 13, 19, 12], [4, 5, 13, 14, 16], [2, 3, 4, 15, 14], [8, 9, 18, 12, 19], [9, 10, 11, 20, 12, 17], [7, 8, 17, 12, 14, 13], [0, 1, 12, 18, 11]]
theorem checkedRing176_2885 : ReverseStar.ringCheck adjRow176 orders176_2885 = true := by decide +kernel
noncomputable def orders177_2886 : Rules.Star.Rows := [[7, 8, 9, 14, 15, 13], [6, 7, 12, 15, 16], [9, 10, 17, 18, 15, 12], [4, 16, 13, 12, 14, 18], [4, 5, 6, 13, 15], [10, 11, 20, 19, 18, 14], [2, 3, 4, 15, 14, 17, 19], [1, 2, 18, 17, 20], [0, 1, 19, 17, 11]]
theorem checkedRing177_2886 : ReverseStar.ringCheck adjRow177 orders177_2886 = true := by decide +kernel
noncomputable def orders178_2887 : Rules.Star.Rows := [[1, 2, 16, 13, 20], [10, 11, 20, 12, 16, 19], [6, 7, 8, 17, 15, 18], [3, 4, 18, 14, 17, 16], [2, 3, 15, 17, 19, 13, 12], [8, 19, 16, 15, 14], [4, 5, 6, 14, 15], [8, 9, 10, 13, 16, 17], [0, 1, 12, 13, 11]]
theorem checkedRing178_2887 : ReverseStar.ringCheck adjRow178 orders178_2887 = true := by decide +kernel
noncomputable def orders179_2888 : Rules.Star.Rows := [[9, 13, 15, 14, 16, 17], [7, 15, 12, 9, 8], [3, 16, 12, 15, 5, 4], [5, 14, 12, 13, 7, 6], [2, 18, 19, 17, 12, 14, 3], [9, 12, 16, 19, 10], [1, 20, 19, 16, 2], [10, 17, 16, 18, 20, 11], [0, 11, 19, 18, 1]]
theorem checkedRing179_2888 : ReverseStar.ringCheck adjRow179 orders179_2888 = true := by decide +kernel
noncomputable def orders180_2889 : Rules.Star.Rows := [[10, 13, 14, 15, 16, 18], [10, 11, 20, 19, 17, 14, 12], [4, 5, 15, 12, 13, 17], [5, 6, 16, 12, 14], [6, 7, 8, 18, 12, 15], [2, 3, 4, 14, 13, 19], [8, 9, 10, 12, 16], [1, 2, 17, 13, 20], [0, 1, 19, 13, 11]]
theorem checkedRing180_2889 : ReverseStar.ringCheck adjRow180 orders180_2889 = true := by decide +kernel
noncomputable def orders181_2890 : Rules.Star.Rows := [[9, 15, 13, 14, 16, 19], [5, 14, 12, 15, 7, 6], [4, 16, 12, 13, 5], [7, 13, 12, 9, 8], [4, 17, 18, 19, 12, 14], [2, 18, 16, 4, 3], [1, 20, 19, 16, 17, 2], [9, 12, 16, 18, 20, 11, 10], [0, 11, 19, 18, 1]]
theorem checkedRing181_2890 : ReverseStar.ringCheck adjRow181 orders181_2890 = true := by decide +kernel
noncomputable def orders182_2891 : Rules.Star.Rows := [[8, 9, 14, 15, 13, 18], [4, 5, 6, 18, 12, 15], [9, 16, 17, 15, 12], [3, 4, 13, 12, 14, 17, 20], [9, 10, 11, 19, 17, 14], [1, 20, 15, 14, 16, 19], [6, 7, 8, 12, 13], [0, 1, 17, 16, 11], [1, 2, 3, 15, 17]]
theorem checkedRing182_2891 : ReverseStar.ringCheck adjRow182 orders182_2891 = true := by decide +kernel
noncomputable def orders183_2892 : Rules.Star.Rows := [[1, 2, 14, 19, 18, 13], [0, 1, 12, 18, 11], [2, 3, 20, 19, 12], [7, 8, 9, 19, 16, 17], [4, 5, 17, 15, 19, 20], [5, 6, 7, 15, 16], [9, 10, 11, 13, 12, 19], [9, 18, 12, 14, 20, 16, 15], [3, 4, 16, 19, 14]]
theorem checkedRing183_2892 : ReverseStar.ringCheck adjRow183 orders183_2892 = true := by decide +kernel
noncomputable def orders184_2893 : Rules.Star.Rows := [[3, 14, 15, 13, 16, 17], [7, 16, 12, 15, 8], [2, 18, 15, 12, 3], [8, 13, 12, 14, 18, 19, 9], [5, 17, 12, 13, 7, 6], [3, 12, 16, 5, 4], [1, 20, 19, 15, 14, 2], [9, 15, 18, 20, 11, 10], [0, 11, 19, 18, 1]]
theorem checkedRing184_2893 : ReverseStar.ringCheck adjRow184 orders184_2893 = true := by decide +kernel
noncomputable def orders186_2894 : Rules.Star.Rows := [[6, 7, 14, 13, 16], [11, 17, 16, 12, 14, 15], [7, 8, 9, 15, 13, 12], [9, 10, 11, 13, 14], [4, 5, 6, 12, 13, 17, 19], [11, 20, 19, 16, 13], [1, 2, 3, 19, 20], [3, 4, 16, 17, 20, 18], [0, 1, 18, 19, 17, 11]]
theorem checkedRing186_2894 : ReverseStar.ringCheck adjRow186 orders186_2894 = true := by decide +kernel
noncomputable def orders187_2895 : Rules.Star.Rows := [[10, 11, 16, 13, 14, 17], [6, 14, 12, 16, 15], [6, 7, 8, 17, 12, 13], [4, 5, 6, 13, 16, 19], [11, 20, 18, 19, 15, 13, 12], [8, 9, 10, 12, 14], [1, 2, 3, 19, 16, 20], [3, 4, 15, 16, 18], [0, 1, 18, 16, 11]]
theorem checkedRing187_2895 : ReverseStar.ringCheck adjRow187 orders187_2895 = true := by decide +kernel
noncomputable def orders188_2896 : Rules.Star.Rows := [[8, 9, 13, 14, 20, 17, 16], [9, 10, 11, 14, 12], [0, 1, 20, 12, 13, 11], [4, 5, 6, 19, 16, 18], [8, 12, 17, 18, 15, 19], [2, 3, 18, 16, 12, 20], [3, 4, 15, 16, 17], [6, 7, 8, 16, 15], [1, 2, 17, 12, 14]]
theorem checkedRing188_2896 : ReverseStar.ringCheck adjRow188 orders188_2896 = true := by decide +kernel
noncomputable def orders190_2897 : Rules.Star.Rows := [[6, 7, 8, 15, 14, 17], [2, 3, 16, 17, 13, 15, 19], [8, 9, 10, 19, 14, 13], [3, 4, 5, 17, 14], [5, 6, 13, 14, 16], [1, 2, 19, 20, 21], [2, 14, 15, 10, 20, 18], [10, 11, 12, 21, 18, 19], [0, 1, 18, 20, 12]]
theorem checkedRing190_2897 : ReverseStar.ringCheck adjRow190 orders190_2897 = true := by decide +kernel
noncomputable def orders191_2898 : Rules.Star.Rows := [[1, 2, 19, 20, 21], [8, 9, 10, 19, 16, 15], [6, 7, 8, 14, 16, 17], [4, 17, 15, 14, 19, 18], [4, 5, 6, 15, 16], [2, 3, 4, 16, 19], [2, 18, 16, 14, 10, 20, 13], [10, 11, 12, 21, 13, 19], [0, 1, 13, 20, 12]]
theorem checkedRing191_2898 : ReverseStar.ringCheck adjRow191 orders191_2898 = true := by decide +kernel
noncomputable def orders140_2899 : Rules.Star.Rows := [[2, 3, 4, 19, 14], [1, 14, 19, 5, 21, 18], [1, 2, 12, 19, 13], [6, 7, 8, 17, 18, 21], [9, 10, 11, 20, 18, 17], [8, 9, 16, 18, 15], [1, 13, 21, 15, 17, 16, 20], [4, 5, 13, 14, 12], [0, 1, 18, 16, 11], [5, 6, 15, 18, 13]]
theorem checkedRing140_2899 : ReverseStar.ringCheck adjRow140 orders140_2899 = true := by decide +kernel
noncomputable def orders141_2900 : Rules.Star.Rows := [[4, 5, 13, 14, 19], [1, 14, 12, 5, 20, 17], [1, 2, 19, 12, 13], [7, 8, 16, 17, 20], [8, 9, 18, 17, 15], [1, 13, 20, 15, 16, 18, 21], [9, 10, 11, 21, 17, 16], [2, 3, 4, 12, 14], [5, 6, 7, 15, 17, 13], [0, 1, 17, 18, 11]]
theorem checkedRing141_2900 : ReverseStar.ringCheck adjRow141 orders141_2900 = true := by decide +kernel
noncomputable def orders185_2901 : Rules.Star.Rows := [[8, 9, 17, 13, 16, 15], [4, 16, 12, 17, 14], [3, 4, 13, 17, 20, 18, 19], [6, 7, 8, 12, 16], [4, 5, 6, 15, 12, 13], [9, 10, 20, 14, 13, 12], [0, 1, 19, 14, 20, 11], [1, 2, 3, 14, 18], [10, 11, 18, 14, 17]]
theorem checkedRing185_2901 : ReverseStar.ringCheck adjRow185 orders185_2901 = true := by decide +kernel
noncomputable def orders189_2902 : Rules.Star.Rows := [[6, 7, 14, 15, 17], [7, 8, 9, 15, 13], [9, 10, 18, 21, 17, 13, 14], [10, 11, 12, 20, 19, 18], [4, 5, 6, 13, 15, 21], [2, 21, 15, 10, 16, 19], [1, 2, 18, 16, 20], [0, 1, 19, 16, 12], [2, 3, 4, 17, 15, 18]]
theorem checkedRing189_2902 : ReverseStar.ringCheck adjRow189 orders189_2902 = true := by decide +kernel
end DFlat.Cartwheel.Cover
