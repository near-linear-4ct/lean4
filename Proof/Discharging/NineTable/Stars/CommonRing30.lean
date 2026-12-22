import ReverseStar
import AdjProbeRows30
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders1920_2903 : Rules.Star.Rows := [[9, 10, 20, 16, 18], [2, 3, 17, 16, 20, 15], [1, 2, 14, 20, 21], [7, 18, 13, 20, 14, 17, 19], [3, 4, 5, 19, 16, 14], [7, 8, 9, 13, 16], [5, 6, 7, 16, 17], [10, 11, 12, 21, 15, 14, 16, 13], [0, 1, 15, 20, 12]]
theorem checkedRing1920_2903 : ReverseStar.ringCheck adjRow1920 orders1920_2903 = true := by decide +kernel
noncomputable def orders1926_2904 : Rules.Star.Rows := [[8, 9, 10, 20, 16, 14], [6, 7, 8, 13, 16], [2, 3, 4, 17, 16, 18], [6, 14, 13, 20, 18, 15, 17], [4, 5, 6, 16, 15], [2, 15, 16, 20, 19], [1, 2, 18, 20, 21], [10, 11, 12, 21, 19, 18, 16, 13], [0, 1, 19, 20, 12]]
theorem checkedRing1926_2904 : ReverseStar.ringCheck adjRow1926 orders1926_2904 = true := by decide +kernel
noncomputable def orders1928_2905 : Rules.Star.Rows := [[11, 14, 16, 17, 18], [10, 15, 16, 13, 11], [9, 20, 16, 14, 10], [5, 17, 13, 14, 15, 20, 7, 6], [3, 19, 18, 13, 16, 5, 4], [11, 13, 17, 19, 21, 12], [1, 21, 18, 17, 3, 2], [7, 16, 15, 9, 8], [0, 12, 18, 19, 1]]
theorem checkedRing1928_2905 : ReverseStar.ringCheck adjRow1928 orders1928_2905 = true := by decide +kernel
noncomputable def orders1930_2906 : Rules.Star.Rows := [[7, 8, 14, 19, 16], [8, 9, 10, 18, 20, 19, 13], [5, 6, 16, 19, 17], [6, 7, 13, 19, 15], [3, 4, 5, 15, 19], [10, 11, 12, 21, 20, 14], [2, 3, 17, 15, 16, 13, 14, 20], [1, 2, 19, 14, 18, 21], [0, 1, 20, 18, 12]]
theorem checkedRing1930_2906 : ReverseStar.ringCheck adjRow1930 orders1930_2906 = true := by decide +kernel
noncomputable def orders1931_2907 : Rules.Star.Rows := [[1, 2, 20, 17, 21], [7, 8, 9, 18, 16, 15], [5, 6, 7, 14, 16], [4, 5, 15, 14, 18, 17, 19], [11, 12, 21, 13, 20, 19, 16, 18], [9, 10, 11, 17, 16, 14], [3, 4, 16, 17, 20], [2, 3, 19, 17, 13], [0, 1, 13, 17, 12]]
theorem checkedRing1931_2907 : ReverseStar.ringCheck adjRow1931 orders1931_2907 = true := by decide +kernel
noncomputable def orders1932_2908 : Rules.Star.Rows := [[3, 4, 14, 18, 17, 16, 15, 20], [4, 5, 6, 18, 13], [11, 12, 19, 20, 13, 16, 21], [8, 9, 21, 15, 13, 17], [7, 8, 16, 13, 18], [6, 7, 17, 13, 14], [0, 1, 20, 15, 12], [1, 2, 3, 13, 15, 19], [9, 10, 11, 15, 16]]
theorem checkedRing1932_2908 : ReverseStar.ringCheck adjRow1932 orders1932_2908 = true := by decide +kernel
noncomputable def orders1933_2909 : Rules.Star.Rows := [[11, 12, 21, 17, 16, 14, 20, 15], [3, 4, 18, 20, 13, 16], [9, 10, 11, 13, 20], [2, 3, 14, 13, 17], [1, 2, 16, 13, 21], [4, 5, 6, 19, 20, 14], [6, 7, 8, 20, 18], [8, 9, 15, 13, 14, 18, 19], [0, 1, 17, 13, 12]]
theorem checkedRing1933_2909 : ReverseStar.ringCheck adjRow1933 orders1933_2909 = true := by decide +kernel
noncomputable def orders1934_2910 : Rules.Star.Rows := [[6, 7, 8, 16, 20], [3, 21, 20, 16, 15, 17], [10, 11, 12, 19, 18, 17, 14, 16], [8, 9, 10, 15, 14, 20, 13], [2, 3, 14, 15, 18], [1, 2, 17, 15, 19], [0, 1, 18, 15, 12], [5, 6, 13, 16, 14, 21], [3, 4, 5, 20, 14]]
theorem checkedRing1934_2910 : ReverseStar.ringCheck adjRow1934 orders1934_2910 = true := by decide +kernel
noncomputable def orders1936_2911 : Rules.Star.Rows := [[1, 2, 3, 20, 18], [7, 8, 19, 20, 15], [6, 7, 14, 20, 21], [10, 11, 12, 17, 18, 19], [0, 1, 18, 16, 12], [1, 13, 20, 19, 16, 17], [8, 9, 10, 16, 18, 20, 14], [3, 4, 21, 15, 14, 19, 18, 13], [4, 5, 6, 15, 20]]
theorem checkedRing1936_2911 : ReverseStar.ringCheck adjRow1936 orders1936_2911 = true := by decide +kernel
noncomputable def orders1937_2912 : Rules.Star.Rows := [[11, 12, 21, 19, 20, 14, 16], [5, 6, 7, 17, 15, 16, 13, 20], [9, 10, 16, 14, 17], [10, 11, 13, 14, 15], [7, 8, 9, 15, 14], [2, 3, 4, 20, 19], [1, 2, 18, 20, 13, 21], [4, 5, 14, 13, 19, 18], [0, 1, 19, 13, 12]]
theorem checkedRing1937_2912 : ReverseStar.ringCheck adjRow1937 orders1937_2912 = true := by decide +kernel
noncomputable def orders1938_2913 : Rules.Star.Rows := [[2, 3, 16, 20, 18], [4, 5, 6, 15, 16], [6, 7, 8, 17, 16, 14], [3, 4, 14, 15, 17, 20, 13], [8, 9, 19, 20, 16, 15], [1, 2, 13, 20, 21], [9, 10, 11, 20, 17], [11, 12, 21, 18, 13, 16, 17, 19], [0, 1, 18, 20, 12]]
theorem checkedRing1938_2913 : ReverseStar.ringCheck adjRow1938 orders1938_2913 = true := by decide +kernel
noncomputable def orders1940_2914 : Rules.Star.Rows := [[3, 4, 5, 20, 17], [5, 6, 7, 19, 20], [9, 10, 16, 20, 19], [10, 11, 12, 21, 18, 17, 20, 15], [2, 3, 13, 20, 16, 18], [1, 2, 17, 16, 21], [7, 8, 9, 15, 20, 14], [5, 14, 19, 15, 16, 17, 13], [0, 1, 18, 16, 12]]
theorem checkedRing1940_2914 : ReverseStar.ringCheck adjRow1940 orders1940_2914 = true := by decide +kernel
noncomputable def orders1941_2915 : Rules.Star.Rows := [[9, 10, 18, 17, 14, 16], [5, 6, 7, 16, 13, 17, 15], [4, 5, 14, 17, 19], [7, 8, 9, 13, 14], [12, 21, 20, 19, 15, 14, 13, 18], [10, 11, 12, 17, 13], [2, 3, 4, 15, 17, 20], [1, 2, 19, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing1941_2915 : ReverseStar.ringCheck adjRow1941 orders1941_2915 = true := by decide +kernel
noncomputable def orders1951_2916 : Rules.Star.Rows := [[9, 10, 15, 14, 13, 16, 17], [12, 14, 21, 20, 16], [2, 3, 4, 21, 13, 12, 15, 18], [10, 11, 19, 18, 14, 12], [6, 7, 17, 12, 13, 20], [7, 8, 9, 12, 16], [1, 2, 14, 15, 19], [0, 1, 18, 15, 11], [5, 6, 16, 13, 21], [4, 5, 20, 13, 14]]
theorem checkedRing1951_2916 : ReverseStar.ringCheck adjRow1951 orders1951_2916 = true := by decide +kernel
noncomputable def orders1968_2917 : Rules.Star.Rows := [[7, 14, 16, 18, 21], [7, 8, 9, 15, 16, 13], [9, 10, 11, 16, 14], [11, 12, 17, 18, 13, 14, 15], [12, 22, 20, 18, 16], [4, 5, 21, 13, 16, 17, 20, 19], [2, 3, 4, 18, 20], [1, 2, 19, 18, 17, 22], [5, 6, 7, 13, 18], [0, 1, 20, 17, 12]]
theorem checkedRing1968_2917 : ReverseStar.ringCheck adjRow1968 orders1968_2917 = true := by decide +kernel
noncomputable def orders1969_2918 : Rules.Star.Rows := [[12, 14, 15, 20, 22], [12, 17, 16, 19, 18, 15, 13], [3, 20, 13, 14, 18, 21, 5, 4], [9, 19, 14, 17, 10], [10, 16, 14, 12, 11], [7, 21, 15, 14, 19], [7, 18, 14, 16, 9, 8], [1, 22, 13, 15, 3, 2], [5, 15, 18, 7, 6], [0, 12, 13, 20, 1]]
theorem checkedRing1969_2918 : ReverseStar.ringCheck adjRow1969 orders1969_2918 = true := by decide +kernel
noncomputable def orders1970_2919 : Rules.Star.Rows := [[10, 11, 12, 22, 17, 16], [2, 3, 4, 15, 17], [4, 21, 20, 17, 14], [9, 10, 13, 17, 20], [1, 2, 14, 15, 20, 16, 13, 22], [7, 8, 9, 20, 19], [6, 7, 18, 20, 21], [9, 16, 17, 15, 21, 19, 18], [4, 5, 6, 19, 20, 15], [0, 1, 17, 13, 12]]
theorem checkedRing1970_2919 : ReverseStar.ringCheck adjRow1970 orders1970_2919 = true := by decide +kernel
noncomputable def orders1974_2920 : Rules.Star.Rows := [[0, 1, 19, 14, 12], [11, 12, 13, 19, 16], [3, 4, 22, 21, 20], [10, 11, 14, 19, 17], [8, 9, 10, 16, 19, 18], [6, 7, 8, 17, 19, 20, 21], [1, 2, 20, 18, 17, 16, 14, 13], [2, 3, 15, 21, 18, 19], [6, 18, 20, 15, 22], [4, 5, 6, 21, 15]]
theorem checkedRing1974_2920 : ReverseStar.ringCheck adjRow1974 orders1974_2920 = true := by decide +kernel
noncomputable def orders1921_2921 : Rules.Star.Rows := [[11, 12, 21, 15, 16, 14], [9, 10, 11, 13, 16, 19], [1, 2, 20, 18, 16, 13, 21], [5, 6, 17, 19, 14, 13, 15, 18], [6, 7, 8, 19, 16], [4, 5, 16, 15, 20], [8, 9, 14, 16, 17], [2, 3, 4, 18, 15], [0, 1, 15, 13, 12]]
theorem checkedRing1921_2921 : ReverseStar.ringCheck adjRow1921 orders1921_2921 = true := by decide +kernel
noncomputable def orders1922_2922 : Rules.Star.Rows := [[6, 7, 8, 19, 20], [3, 4, 20, 15, 16], [9, 10, 18, 17, 16, 14, 20, 19], [2, 3, 14, 15, 17], [1, 2, 16, 15, 18, 21], [10, 11, 12, 21, 17, 15], [8, 9, 15, 20, 13], [4, 5, 6, 13, 19, 15, 14], [0, 1, 17, 18, 12]]
theorem checkedRing1922_2922 : ReverseStar.ringCheck adjRow1922 orders1922_2922 = true := by decide +kernel
noncomputable def orders1923_2923 : Rules.Star.Rows := [[8, 9, 10, 17, 14, 20], [2, 16, 15, 19, 20, 13, 17, 18], [4, 5, 19, 14, 16], [2, 3, 4, 15, 14], [10, 11, 12, 21, 18, 14, 13], [1, 2, 14, 17, 21], [5, 6, 7, 20, 14, 15], [7, 8, 13, 14, 19], [0, 1, 18, 17, 12]]
theorem checkedRing1923_2923 : ReverseStar.ringCheck adjRow1923 orders1923_2923 = true := by decide +kernel
noncomputable def orders1924_2924 : Rules.Star.Rows := [[9, 10, 15, 20, 14], [7, 8, 9, 13, 20], [10, 11, 12, 21, 20, 13], [2, 3, 4, 17, 18, 20, 19], [4, 5, 6, 18, 16], [6, 7, 20, 16, 17], [1, 2, 16, 20, 21], [7, 14, 13, 15, 21, 19, 16, 18], [0, 1, 19, 20, 15, 12]]
theorem checkedRing1924_2924 : ReverseStar.ringCheck adjRow1924 orders1924_2924 = true := by decide +kernel
noncomputable def orders1925_2925 : Rules.Star.Rows := [[2, 3, 4, 20, 16], [1, 2, 16, 15, 21], [10, 11, 12, 21, 14, 16, 18], [2, 13, 20, 19, 17, 18, 15, 14], [7, 8, 18, 16, 19], [8, 9, 10, 15, 16, 17], [6, 7, 17, 16, 20], [4, 5, 6, 19, 16, 13], [0, 1, 14, 15, 12]]
theorem checkedRing1925_2925 : ReverseStar.ringCheck adjRow1925 orders1925_2925 = true := by decide +kernel
noncomputable def orders1927_2926 : Rules.Star.Rows := [[4, 5, 6, 20, 17, 18], [10, 11, 12, 21, 19, 16, 17, 15], [8, 9, 10, 14, 17], [2, 18, 17, 14, 19], [8, 15, 14, 16, 18, 13, 20], [2, 3, 4, 13, 17, 16], [1, 2, 16, 14, 21], [6, 7, 8, 17, 13], [0, 1, 19, 14, 12]]
theorem checkedRing1927_2926 : ReverseStar.ringCheck adjRow1927 orders1927_2926 = true := by decide +kernel
noncomputable def orders1929_2927 : Rules.Star.Rows := [[11, 12, 16, 14, 15], [6, 7, 8, 18, 15, 13, 16, 17], [10, 11, 13, 14, 18], [12, 21, 17, 14, 13], [5, 6, 14, 16, 21, 19, 20], [8, 9, 10, 15, 14], [1, 2, 3, 20, 17, 21], [3, 4, 5, 17, 19], [0, 1, 19, 17, 16, 12]]
theorem checkedRing1929_2927 : ReverseStar.ringCheck adjRow1929 orders1929_2927 = true := by decide +kernel
noncomputable def orders1935_2928 : Rules.Star.Rows := [[5, 6, 17, 16, 15], [10, 18, 21, 16, 17, 20], [4, 5, 13, 16, 19], [1, 2, 19, 15, 13, 17, 14, 21], [6, 7, 8, 20, 14, 16, 13], [10, 11, 12, 21, 14], [2, 3, 4, 15, 16], [8, 9, 10, 14, 17], [0, 1, 16, 14, 18, 12]]
theorem checkedRing1935_2928 : ReverseStar.ringCheck adjRow1935 orders1935_2928 = true := by decide +kernel
noncomputable def orders1939_2929 : Rules.Star.Rows := [[8, 15, 14, 16, 21, 19, 17], [10, 11, 12, 16, 13, 15], [8, 9, 10, 14, 13], [0, 1, 21, 13, 14, 12], [7, 8, 13, 19, 18], [6, 7, 17, 19, 20], [2, 3, 4, 20, 18, 17, 13, 21], [4, 5, 6, 18, 19], [1, 2, 19, 13, 16]]
theorem checkedRing1939_2929 : ReverseStar.ringCheck adjRow1939 orders1939_2929 = true := by decide +kernel
noncomputable def orders1942_2930 : Rules.Star.Rows := [[2, 3, 20, 17, 13, 19], [12, 17, 18, 14, 19], [1, 19, 13, 18, 15], [1, 14, 18, 16, 21], [9, 10, 11, 21, 15, 18], [5, 6, 7, 18, 13, 12, 20], [7, 8, 9, 16, 15, 14, 13, 17], [1, 2, 12, 13, 14], [3, 4, 5, 17, 12], [0, 1, 15, 16, 11]]
theorem checkedRing1942_2930 : ReverseStar.ringCheck adjRow1942 orders1942_2930 = true := by decide +kernel
noncomputable def orders1943_2931 : Rules.Star.Rows := [[1, 13, 18, 15, 19], [1, 20, 17, 18, 12], [4, 21, 15, 18, 6, 5], [12, 18, 14, 21, 19], [7, 18, 17, 9, 8], [9, 16, 18, 13, 20, 11, 10], [6, 14, 15, 12, 13, 17, 16, 7], [1, 12, 15, 21, 2], [0, 11, 17, 13, 1], [2, 19, 15, 14, 4, 3]]
theorem checkedRing1943_2931 : ReverseStar.ringCheck adjRow1943 orders1943_2931 = true := by decide +kernel
noncomputable def orders1944_2932 : Rules.Star.Rows := [[10, 13, 16, 18, 21], [10, 19, 14, 16, 12], [13, 19, 20, 15, 16], [1, 2, 3, 17, 16, 14, 20], [5, 6, 18, 12, 13, 14, 15, 17], [3, 4, 5, 16, 15], [6, 7, 8, 21, 12, 16], [10, 11, 20, 14, 13], [0, 1, 15, 14, 19, 11], [8, 9, 10, 12, 18]]
theorem checkedRing1944_2932 : ReverseStar.ringCheck adjRow1944 orders1944_2932 = true := by decide +kernel
noncomputable def orders1945_2933 : Rules.Star.Rows := [[0, 1, 14, 20, 11], [3, 21, 18, 14, 19], [1, 19, 13, 18, 15, 17, 20, 12], [6, 7, 8, 17, 14, 18, 16], [4, 5, 6, 15, 18, 21], [8, 9, 20, 14, 15], [13, 21, 16, 15, 14], [1, 2, 3, 13, 14], [9, 10, 11, 12, 14, 17], [3, 4, 16, 18, 13]]
theorem checkedRing1945_2933 : ReverseStar.ringCheck adjRow1945 orders1945_2933 = true := by decide +kernel
noncomputable def orders1946_2934 : Rules.Star.Rows := [[4, 5, 6, 17, 14, 15, 13, 16], [11, 20, 18, 16, 12, 15, 21], [8, 19, 15, 12, 17], [12, 14, 19, 21, 13], [3, 4, 12, 13, 18], [6, 7, 8, 14, 12], [1, 2, 3, 16, 13, 20], [8, 9, 21, 15, 14], [0, 1, 18, 13, 11], [9, 10, 11, 13, 15, 19]]
theorem checkedRing1946_2934 : ReverseStar.ringCheck adjRow1946 orders1946_2934 = true := by decide +kernel
noncomputable def orders1947_2935 : Rules.Star.Rows := [[9, 10, 11, 20, 13, 15], [1, 18, 15, 12, 20], [6, 7, 8, 15, 17], [8, 9, 12, 13, 18, 16, 17, 14], [15, 18, 21, 19, 17], [4, 5, 6, 14, 15, 16, 19], [1, 2, 21, 16, 15, 13], [3, 4, 17, 16, 21], [0, 1, 13, 12, 11], [2, 3, 19, 16, 18]]
theorem checkedRing1947_2935 : ReverseStar.ringCheck adjRow1947 orders1947_2935 = true := by decide +kernel
noncomputable def orders1948_2936 : Rules.Star.Rows := [[9, 15, 13, 19, 20], [1, 2, 16, 17, 19, 12, 15, 14], [0, 1, 13, 15, 11], [9, 10, 11, 14, 13, 12], [2, 3, 21, 17, 13], [13, 16, 21, 18, 19], [4, 5, 6, 19, 17, 21], [6, 7, 20, 12, 13, 17, 18], [7, 8, 9, 12, 19], [3, 4, 18, 17, 16]]
theorem checkedRing1948_2936 : ReverseStar.ringCheck adjRow1948 orders1948_2936 = true := by decide +kernel
noncomputable def orders1949_2937 : Rules.Star.Rows := [[5, 6, 16, 18, 21], [9, 10, 11, 15, 19, 14], [9, 13, 19, 16, 20], [0, 1, 19, 13, 11], [6, 7, 20, 14, 19, 18, 12], [2, 3, 4, 21, 18, 19], [12, 16, 19, 17, 21], [1, 2, 17, 18, 16, 14, 13, 15], [7, 8, 9, 14, 16], [4, 5, 12, 18, 17]]
theorem checkedRing1949_2937 : ReverseStar.ringCheck adjRow1949 orders1949_2937 = true := by decide +kernel
noncomputable def orders1950_2938 : Rules.Star.Rows := [[7, 8, 9, 13, 15], [9, 14, 16, 15, 12], [9, 10, 11, 19, 17, 18, 16, 13], [6, 7, 12, 13, 16], [5, 6, 15, 13, 14, 18], [14, 19, 21, 20, 18], [3, 4, 5, 16, 14, 17, 20], [0, 1, 21, 17, 14, 11], [2, 3, 18, 17, 21], [1, 2, 20, 17, 19]]
theorem checkedRing1950_2938 : ReverseStar.ringCheck adjRow1950 orders1950_2938 = true := by decide +kernel
noncomputable def orders1952_2939 : Rules.Star.Rows := [[0, 1, 19, 17, 11], [2, 3, 16, 20, 19], [3, 4, 21, 15, 18, 16], [6, 7, 18, 14, 21], [3, 14, 18, 20, 13], [9, 10, 11, 12, 19, 20, 18], [7, 8, 9, 17, 20, 16, 14, 15], [1, 2, 13, 20, 17, 12], [13, 16, 18, 17, 19], [4, 5, 6, 15, 14]]
theorem checkedRing1952_2939 : ReverseStar.ringCheck adjRow1952 orders1952_2939 = true := by decide +kernel
noncomputable def orders1953_2940 : Rules.Star.Rows := [[9, 10, 20, 13, 14], [12, 20, 21, 18, 14], [8, 9, 12, 13, 18, 17, 16, 15], [7, 8, 14, 16, 19], [4, 5, 19, 15, 14, 17], [3, 4, 16, 14, 18], [1, 2, 3, 17, 14, 13, 21], [5, 6, 7, 15, 16], [10, 11, 21, 13, 12], [0, 1, 18, 13, 20, 11]]
theorem checkedRing1953_2940 : ReverseStar.ringCheck adjRow1953 orders1953_2940 = true := by decide +kernel
noncomputable def orders1954_2941 : Rules.Star.Rows := [[9, 10, 16, 13, 14], [5, 6, 7, 14, 12, 16, 15], [7, 8, 9, 12, 13], [3, 4, 5, 13, 16, 18, 17, 20], [10, 18, 15, 13, 12], [15, 18, 19, 21, 20], [10, 19, 17, 15, 16], [10, 11, 21, 17, 18], [1, 2, 3, 15, 17, 21], [0, 1, 20, 17, 19, 11]]
theorem checkedRing1954_2941 : ReverseStar.ringCheck adjRow1954 orders1954_2941 = true := by decide +kernel
noncomputable def orders1955_2942 : Rules.Star.Rows := [[2, 3, 20, 14, 19, 13], [1, 2, 12, 19, 21], [12, 20, 18, 15, 19], [8, 9, 19, 14, 18, 17, 16], [6, 7, 8, 15, 17], [4, 5, 6, 16, 15, 18], [4, 17, 15, 14, 20], [9, 10, 11, 21, 13, 12, 14, 15], [3, 4, 18, 14, 12], [0, 1, 13, 19, 11]]
theorem checkedRing1955_2942 : ReverseStar.ringCheck adjRow1955 orders1955_2942 = true := by decide +kernel
noncomputable def orders1956_2943 : Rules.Star.Rows := [[14, 18, 15, 19, 20], [5, 6, 7, 18, 14], [3, 4, 5, 13, 18, 12, 20], [1, 19, 12, 18, 16, 21], [10, 11, 21, 15, 18, 17], [8, 9, 10, 16, 18], [7, 8, 17, 16, 15, 12, 14, 13], [1, 2, 20, 12, 15], [2, 3, 14, 12, 19], [0, 1, 15, 16, 11]]
theorem checkedRing1956_2943 : ReverseStar.ringCheck adjRow1956 orders1956_2943 = true := by decide +kernel
noncomputable def orders1957_2944 : Rules.Star.Rows := [[3, 4, 13, 18, 14, 19, 21, 20], [4, 5, 6, 16, 17, 18, 12], [10, 19, 12, 18, 15], [9, 10, 14, 18, 17], [6, 7, 8, 17, 13], [8, 9, 15, 18, 13, 16], [12, 13, 17, 15, 14], [10, 11, 21, 12, 14], [1, 2, 3, 12, 21], [0, 1, 20, 12, 19, 11]]
theorem checkedRing1957_2944 : ReverseStar.ringCheck adjRow1957 orders1957_2944 = true := by decide +kernel
noncomputable def orders1958_2945 : Rules.Star.Rows := [[3, 4, 16, 18, 13, 14, 17, 15], [12, 18, 20, 21, 14], [11, 17, 12, 13, 21], [1, 2, 3, 12, 17], [4, 5, 6, 18, 12], [0, 1, 15, 12, 14, 11], [6, 7, 19, 20, 13, 12, 16], [7, 8, 9, 20, 18], [9, 10, 21, 13, 18, 19], [10, 11, 14, 13, 20]]
theorem checkedRing1958_2945 : ReverseStar.ringCheck adjRow1958 orders1958_2945 = true := by decide +kernel
noncomputable def orders1959_2946 : Rules.Star.Rows := [[4, 5, 6, 17, 14, 15, 13, 16], [11, 20, 18, 16, 12, 15, 19], [8, 9, 21, 15, 12, 17], [12, 14, 21, 19, 13], [3, 4, 12, 13, 18], [6, 7, 8, 14, 12], [1, 2, 3, 16, 13, 20], [10, 11, 13, 15, 21], [0, 1, 18, 13, 11], [9, 10, 19, 15, 14]]
theorem checkedRing1959_2946 : ReverseStar.ringCheck adjRow1959 orders1959_2946 = true := by decide +kernel
noncomputable def orders1960_2947 : Rules.Star.Rows := [[9, 10, 16, 13, 21], [12, 16, 15, 14, 21], [7, 8, 21, 13, 15, 18], [4, 5, 18, 14, 13, 16, 17], [10, 11, 19, 20, 17, 15, 13, 12], [3, 4, 15, 16, 20], [5, 6, 7, 14, 15], [0, 1, 20, 16, 11], [1, 2, 3, 17, 16, 19], [8, 9, 12, 13, 14]]
theorem checkedRing1960_2947 : ReverseStar.ringCheck adjRow1960 orders1960_2947 = true := by decide +kernel
noncomputable def orders1961_2948 : Rules.Star.Rows := [[10, 11, 15, 19, 21, 14], [8, 9, 10, 13, 21], [11, 12, 18, 16, 17, 19, 13], [1, 2, 3, 17, 15, 18], [3, 20, 19, 15, 16], [0, 1, 16, 15, 12], [5, 6, 22, 21, 13, 15, 17, 20], [3, 4, 5, 19, 17], [8, 14, 13, 19, 22], [6, 7, 8, 21, 19]]
theorem checkedRing1961_2948 : ReverseStar.ringCheck adjRow1961 orders1961_2948 = true := by decide +kernel
noncomputable def orders1962_2949 : Rules.Star.Rows := [[2, 3, 4, 19, 20], [1, 16, 21, 15, 22], [10, 11, 12, 22, 14, 21], [1, 20, 19, 21, 14], [7, 8, 9, 21, 18], [5, 6, 7, 17, 21, 19], [4, 5, 18, 21, 16, 20, 13], [1, 2, 13, 19, 16], [9, 10, 15, 14, 16, 19, 18, 17], [0, 1, 14, 15, 12]]
theorem checkedRing1962_2949 : ReverseStar.ringCheck adjRow1962 orders1962_2949 = true := by decide +kernel
noncomputable def orders1963_2950 : Rules.Star.Rows := [[0, 1, 17, 14, 12], [10, 11, 12, 13, 17, 16], [2, 3, 4, 19, 17], [10, 14, 17, 19, 18], [1, 2, 15, 19, 16, 14, 13], [10, 16, 19, 21, 22], [4, 5, 20, 21, 18, 16, 17, 15], [5, 6, 7, 21, 19], [7, 8, 22, 18, 19, 20], [8, 9, 10, 18, 21]]
theorem checkedRing1963_2950 : ReverseStar.ringCheck adjRow1963 orders1963_2950 = true := by decide +kernel
noncomputable def orders1964_2951 : Rules.Star.Rows := [[12, 17, 19, 21, 20], [6, 22, 19, 17, 15], [6, 14, 17, 16, 7], [7, 15, 17, 18, 9, 8], [11, 18, 16, 15, 14, 19, 13, 12], [9, 16, 17, 11, 10], [3, 21, 13, 17, 14, 22, 4], [0, 12, 13, 21, 1], [1, 20, 13, 19, 3, 2], [4, 19, 14, 6, 5]]
theorem checkedRing1964_2951 : ReverseStar.ringCheck adjRow1964 orders1964_2951 = true := by decide +kernel
noncomputable def orders1965_2952 : Rules.Star.Rows := [[3, 16, 19, 18, 21], [6, 7, 8, 22, 15, 19], [10, 17, 19, 14, 22], [3, 4, 5, 19, 13], [10, 11, 18, 19, 15], [11, 12, 20, 21, 13, 19, 17], [5, 6, 14, 15, 17, 18, 13, 16], [0, 1, 21, 18, 12], [1, 2, 3, 13, 18, 20], [8, 9, 10, 15, 14]]
theorem checkedRing1965_2952 : ReverseStar.ringCheck adjRow1965 orders1965_2952 = true := by decide +kernel
noncomputable def orders1966_2953 : Rules.Star.Rows := [[7, 8, 22, 14, 19, 15], [10, 18, 19, 13, 22], [5, 6, 7, 13, 19], [11, 12, 20, 21, 17, 19, 18], [3, 4, 19, 16, 21], [10, 11, 16, 19, 14], [4, 5, 15, 13, 14, 18, 16, 17], [0, 1, 21, 16, 12], [1, 2, 3, 17, 16, 20], [8, 9, 10, 14, 13]]
theorem checkedRing1966_2953 : ReverseStar.ringCheck adjRow1966 orders1966_2953 = true := by decide +kernel
noncomputable def orders1967_2954 : Rules.Star.Rows := [[11, 12, 22, 20, 18, 16, 21], [1, 2, 19, 15, 18, 20], [4, 5, 18, 14, 19], [8, 9, 21, 13, 18, 17], [6, 7, 8, 16, 18], [5, 6, 17, 16, 13, 20, 14, 15], [2, 3, 4, 15, 14], [1, 14, 18, 13, 22], [9, 10, 11, 13, 16], [0, 1, 20, 13, 12]]
theorem checkedRing1967_2954 : ReverseStar.ringCheck adjRow1967 orders1967_2954 = true := by decide +kernel
noncomputable def orders1971_2955 : Rules.Star.Rows := [[9, 16, 20, 14, 18], [1, 19, 21, 18, 13, 20, 17], [4, 22, 17, 20, 5], [7, 20, 13, 9, 8], [1, 14, 20, 15, 22, 2], [9, 13, 14, 21, 11, 10], [0, 12, 21, 14, 1], [5, 15, 17, 14, 13, 16, 7, 6], [11, 18, 14, 19, 12], [2, 17, 15, 4, 3]]
theorem checkedRing1971_2955 : ReverseStar.ringCheck adjRow1971 orders1971_2955 = true := by decide +kernel
noncomputable def orders1973_2956 : Rules.Star.Rows := [[8, 9, 10, 16, 17, 18, 14], [8, 13, 18, 19, 15], [6, 7, 8, 14, 19], [10, 11, 12, 21, 17, 13], [1, 20, 18, 13, 16, 21], [4, 5, 19, 14, 13, 17, 20, 22], [5, 6, 15, 14, 18], [1, 2, 22, 18, 17], [0, 1, 17, 16, 12], [2, 3, 4, 18, 20]]
theorem checkedRing1973_2956 : ReverseStar.ringCheck adjRow1973 orders1973_2956 = true := by decide +kernel
noncomputable def orders1975_2957 : Rules.Star.Rows := [[6, 7, 8, 17, 14], [5, 6, 13, 17, 16, 15, 21], [1, 2, 19, 21, 14, 16, 18, 22], [10, 11, 18, 15, 14, 17], [8, 9, 10, 16, 14, 13], [11, 12, 22, 15, 16], [2, 3, 20, 21, 15], [3, 4, 5, 21, 19], [5, 14, 15, 19, 20], [0, 1, 15, 18, 12]]
theorem checkedRing1975_2957 : ReverseStar.ringCheck adjRow1975 orders1975_2957 = true := by decide +kernel
noncomputable def orders1976_2958 : Rules.Star.Rows := [[4, 5, 6, 20, 18, 14], [3, 4, 13, 18, 15], [1, 2, 3, 14, 18], [1, 18, 17, 19, 22], [7, 8, 9, 21, 19, 16, 18, 20], [1, 15, 14, 13, 20, 17, 16], [11, 12, 22, 16, 17, 21], [6, 7, 17, 18, 13], [9, 10, 11, 19, 17], [0, 1, 16, 19, 12]]
theorem checkedRing1976_2958 : ReverseStar.ringCheck adjRow1976 orders1976_2958 = true := by decide +kernel
noncomputable def orders1977_2959 : Rules.Star.Rows := [[3, 4, 5, 19, 18, 17, 16, 15], [1, 2, 3, 15, 20], [3, 13, 16, 20, 14], [10, 11, 12, 20, 15, 13, 17], [9, 10, 16, 13, 18], [8, 9, 17, 13, 19, 21], [5, 22, 21, 18, 13], [0, 1, 14, 15, 16, 12], [7, 8, 18, 19, 22], [5, 6, 7, 21, 19]]
theorem checkedRing1977_2959 : ReverseStar.ringCheck adjRow1977 orders1977_2959 = true := by decide +kernel
noncomputable def orders1978_2960 : Rules.Star.Rows := [[0, 1, 15, 22, 12], [7, 8, 21, 19, 20], [1, 18, 16, 22, 13], [10, 11, 22, 15, 18, 17], [8, 9, 10, 16, 18, 21], [1, 2, 3, 19, 21, 17, 16, 15], [3, 4, 5, 20, 14, 21, 18], [5, 6, 7, 14, 19], [8, 17, 18, 19, 14], [11, 12, 13, 15, 16]]
theorem checkedRing1978_2960 : ReverseStar.ringCheck adjRow1978 orders1978_2960 = true := by decide +kernel
noncomputable def orders1979_2961 : Rules.Star.Rows := [[7, 8, 14, 18, 15], [8, 9, 10, 20, 21, 18, 13], [6, 7, 13, 18, 16], [5, 6, 15, 18, 17, 22], [2, 3, 22, 16, 18], [1, 2, 17, 16, 15, 13, 14, 21], [0, 1, 21, 20, 12], [10, 11, 12, 19, 21, 14], [1, 18, 14, 20, 19], [3, 4, 5, 16, 17]]
theorem checkedRing1979_2961 : ReverseStar.ringCheck adjRow1979 orders1979_2961 = true := by decide +kernel
noncomputable def orders1980_2962 : Rules.Star.Rows := [[7, 8, 9, 15, 14], [6, 7, 13, 15, 16, 17], [9, 10, 16, 14, 13], [10, 11, 19, 20, 18, 17, 14, 15], [5, 6, 14, 16, 18], [4, 5, 17, 16, 20], [11, 12, 22, 21, 20, 16], [2, 3, 4, 18, 16, 19, 21], [1, 2, 20, 19, 22], [0, 1, 21, 19, 12]]
theorem checkedRing1980_2962 : ReverseStar.ringCheck adjRow1980 orders1980_2962 = true := by decide +kernel
noncomputable def orders1981_2963 : Rules.Star.Rows := [[5, 6, 7, 21, 18, 20, 19], [10, 11, 16, 18, 15], [8, 9, 10, 14, 18, 21], [11, 12, 17, 18, 14], [0, 1, 18, 16, 12], [1, 20, 13, 21, 15, 14, 16, 17], [4, 5, 13, 20, 22], [1, 2, 22, 19, 13, 18], [7, 8, 15, 18, 13], [2, 3, 4, 19, 20]]
theorem checkedRing1981_2963 : ReverseStar.ringCheck adjRow1981 orders1981_2963 = true := by decide +kernel
noncomputable def orders1982_2964 : Rules.Star.Rows := [[7, 8, 9, 16, 15, 17, 18, 14], [6, 7, 13, 18, 21], [11, 12, 17, 13, 16], [9, 10, 11, 15, 13], [12, 22, 19, 20, 18, 13, 15], [4, 21, 14, 13, 17, 20], [1, 2, 20, 17, 22], [2, 3, 4, 18, 17, 19], [4, 5, 6, 14, 18], [0, 1, 19, 17, 12]]
theorem checkedRing1982_2964 : ReverseStar.ringCheck adjRow1982 orders1982_2964 = true := by decide +kernel
noncomputable def orders1983_2965 : Rules.Star.Rows := [[5, 6, 22, 16, 15, 14], [4, 5, 13, 15, 18], [9, 10, 11, 17, 18, 14, 13, 16], [8, 9, 15, 13, 22], [11, 12, 21, 19, 20, 18, 15], [4, 14, 15, 17, 20], [1, 2, 20, 17, 21], [2, 3, 4, 18, 17, 19], [0, 1, 19, 17, 12], [6, 7, 8, 16, 13]]
theorem checkedRing1983_2965 : ReverseStar.ringCheck adjRow1983 orders1983_2965 = true := by decide +kernel
end DFlat.Cartwheel.Cover
