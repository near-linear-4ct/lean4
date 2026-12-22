import FastIndex
namespace DFlat.Cartwheel.Cover
open Plane Structure AllD
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem size_part0 : part0.length = 32 := rfl
noncomputable def idx_part0 := FastIndex.chunk part0
theorem size_part32 : part32.length = 32 := rfl
noncomputable def idx_part32 := FastIndex.chunk part32
noncomputable def patches_0_64 : List Trace.Patch := part0 ++ part32
theorem size_patches_0_64 : patches_0_64.length = 64 := by simp only [patches_0_64, List.length_append, size_part0, size_part32]
noncomputable def idx_patches_0_64 := FastIndex.append idx_part0 idx_part32 32 size_part0
theorem size_part64 : part64.length = 32 := rfl
noncomputable def idx_part64 := FastIndex.chunk part64
theorem size_part96 : part96.length = 32 := rfl
noncomputable def idx_part96 := FastIndex.chunk part96
noncomputable def patches_64_64 : List Trace.Patch := part64 ++ part96
theorem size_patches_64_64 : patches_64_64.length = 64 := by simp only [patches_64_64, List.length_append, size_part64, size_part96]
noncomputable def idx_patches_64_64 := FastIndex.append idx_part64 idx_part96 32 size_part64
noncomputable def patches_0_128 : List Trace.Patch := patches_0_64 ++ patches_64_64
theorem size_patches_0_128 : patches_0_128.length = 128 := by simp only [patches_0_128, List.length_append, size_patches_0_64, size_patches_64_64]
noncomputable def idx_patches_0_128 := FastIndex.append idx_patches_0_64 idx_patches_64_64 64 size_patches_0_64
theorem size_part128 : part128.length = 32 := rfl
noncomputable def idx_part128 := FastIndex.chunk part128
theorem size_part160 : part160.length = 32 := rfl
noncomputable def idx_part160 := FastIndex.chunk part160
noncomputable def patches_128_64 : List Trace.Patch := part128 ++ part160
theorem size_patches_128_64 : patches_128_64.length = 64 := by simp only [patches_128_64, List.length_append, size_part128, size_part160]
noncomputable def idx_patches_128_64 := FastIndex.append idx_part128 idx_part160 32 size_part128
theorem size_part192 : part192.length = 32 := rfl
noncomputable def idx_part192 := FastIndex.chunk part192
theorem size_part224 : part224.length = 32 := rfl
noncomputable def idx_part224 := FastIndex.chunk part224
noncomputable def patches_192_64 : List Trace.Patch := part192 ++ part224
theorem size_patches_192_64 : patches_192_64.length = 64 := by simp only [patches_192_64, List.length_append, size_part192, size_part224]
noncomputable def idx_patches_192_64 := FastIndex.append idx_part192 idx_part224 32 size_part192
noncomputable def patches_128_128 : List Trace.Patch := patches_128_64 ++ patches_192_64
theorem size_patches_128_128 : patches_128_128.length = 128 := by simp only [patches_128_128, List.length_append, size_patches_128_64, size_patches_192_64]
noncomputable def idx_patches_128_128 := FastIndex.append idx_patches_128_64 idx_patches_192_64 64 size_patches_128_64
noncomputable def patches_0_256 : List Trace.Patch := patches_0_128 ++ patches_128_128
theorem size_patches_0_256 : patches_0_256.length = 256 := by simp only [patches_0_256, List.length_append, size_patches_0_128, size_patches_128_128]
noncomputable def idx_patches_0_256 := FastIndex.append idx_patches_0_128 idx_patches_128_128 128 size_patches_0_128
theorem size_part256 : part256.length = 32 := rfl
noncomputable def idx_part256 := FastIndex.chunk part256
theorem size_part288 : part288.length = 32 := rfl
noncomputable def idx_part288 := FastIndex.chunk part288
noncomputable def patches_256_64 : List Trace.Patch := part256 ++ part288
theorem size_patches_256_64 : patches_256_64.length = 64 := by simp only [patches_256_64, List.length_append, size_part256, size_part288]
noncomputable def idx_patches_256_64 := FastIndex.append idx_part256 idx_part288 32 size_part256
theorem size_part320 : part320.length = 32 := rfl
noncomputable def idx_part320 := FastIndex.chunk part320
theorem size_part352 : part352.length = 32 := rfl
noncomputable def idx_part352 := FastIndex.chunk part352
noncomputable def patches_320_64 : List Trace.Patch := part320 ++ part352
theorem size_patches_320_64 : patches_320_64.length = 64 := by simp only [patches_320_64, List.length_append, size_part320, size_part352]
noncomputable def idx_patches_320_64 := FastIndex.append idx_part320 idx_part352 32 size_part320
noncomputable def patches_256_128 : List Trace.Patch := patches_256_64 ++ patches_320_64
theorem size_patches_256_128 : patches_256_128.length = 128 := by simp only [patches_256_128, List.length_append, size_patches_256_64, size_patches_320_64]
noncomputable def idx_patches_256_128 := FastIndex.append idx_patches_256_64 idx_patches_320_64 64 size_patches_256_64
theorem size_part384 : part384.length = 32 := rfl
noncomputable def idx_part384 := FastIndex.chunk part384
theorem size_part416 : part416.length = 32 := rfl
noncomputable def idx_part416 := FastIndex.chunk part416
noncomputable def patches_384_64 : List Trace.Patch := part384 ++ part416
theorem size_patches_384_64 : patches_384_64.length = 64 := by simp only [patches_384_64, List.length_append, size_part384, size_part416]
noncomputable def idx_patches_384_64 := FastIndex.append idx_part384 idx_part416 32 size_part384
theorem size_part448 : part448.length = 32 := rfl
noncomputable def idx_part448 := FastIndex.chunk part448
theorem size_part480 : part480.length = 32 := rfl
noncomputable def idx_part480 := FastIndex.chunk part480
noncomputable def patches_448_64 : List Trace.Patch := part448 ++ part480
theorem size_patches_448_64 : patches_448_64.length = 64 := by simp only [patches_448_64, List.length_append, size_part448, size_part480]
noncomputable def idx_patches_448_64 := FastIndex.append idx_part448 idx_part480 32 size_part448
noncomputable def patches_384_128 : List Trace.Patch := patches_384_64 ++ patches_448_64
theorem size_patches_384_128 : patches_384_128.length = 128 := by simp only [patches_384_128, List.length_append, size_patches_384_64, size_patches_448_64]
noncomputable def idx_patches_384_128 := FastIndex.append idx_patches_384_64 idx_patches_448_64 64 size_patches_384_64
noncomputable def patches_256_256 : List Trace.Patch := patches_256_128 ++ patches_384_128
theorem size_patches_256_256 : patches_256_256.length = 256 := by simp only [patches_256_256, List.length_append, size_patches_256_128, size_patches_384_128]
noncomputable def idx_patches_256_256 := FastIndex.append idx_patches_256_128 idx_patches_384_128 128 size_patches_256_128
noncomputable def patches_0_512 : List Trace.Patch := patches_0_256 ++ patches_256_256
theorem size_patches_0_512 : patches_0_512.length = 512 := by simp only [patches_0_512, List.length_append, size_patches_0_256, size_patches_256_256]
noncomputable def idx_patches_0_512 := FastIndex.append idx_patches_0_256 idx_patches_256_256 256 size_patches_0_256
theorem size_part512 : part512.length = 32 := rfl
noncomputable def idx_part512 := FastIndex.chunk part512
theorem size_part544 : part544.length = 32 := rfl
noncomputable def idx_part544 := FastIndex.chunk part544
noncomputable def patches_512_64 : List Trace.Patch := part512 ++ part544
theorem size_patches_512_64 : patches_512_64.length = 64 := by simp only [patches_512_64, List.length_append, size_part512, size_part544]
noncomputable def idx_patches_512_64 := FastIndex.append idx_part512 idx_part544 32 size_part512
theorem size_part576 : part576.length = 32 := rfl
noncomputable def idx_part576 := FastIndex.chunk part576
theorem size_part608 : part608.length = 32 := rfl
noncomputable def idx_part608 := FastIndex.chunk part608
noncomputable def patches_576_64 : List Trace.Patch := part576 ++ part608
theorem size_patches_576_64 : patches_576_64.length = 64 := by simp only [patches_576_64, List.length_append, size_part576, size_part608]
noncomputable def idx_patches_576_64 := FastIndex.append idx_part576 idx_part608 32 size_part576
noncomputable def patches_512_128 : List Trace.Patch := patches_512_64 ++ patches_576_64
theorem size_patches_512_128 : patches_512_128.length = 128 := by simp only [patches_512_128, List.length_append, size_patches_512_64, size_patches_576_64]
noncomputable def idx_patches_512_128 := FastIndex.append idx_patches_512_64 idx_patches_576_64 64 size_patches_512_64
theorem size_part640 : part640.length = 32 := rfl
noncomputable def idx_part640 := FastIndex.chunk part640
theorem size_part672 : part672.length = 32 := rfl
noncomputable def idx_part672 := FastIndex.chunk part672
noncomputable def patches_640_64 : List Trace.Patch := part640 ++ part672
theorem size_patches_640_64 : patches_640_64.length = 64 := by simp only [patches_640_64, List.length_append, size_part640, size_part672]
noncomputable def idx_patches_640_64 := FastIndex.append idx_part640 idx_part672 32 size_part640
theorem size_part704 : part704.length = 32 := rfl
noncomputable def idx_part704 := FastIndex.chunk part704
theorem size_part736 : part736.length = 32 := rfl
noncomputable def idx_part736 := FastIndex.chunk part736
noncomputable def patches_704_64 : List Trace.Patch := part704 ++ part736
theorem size_patches_704_64 : patches_704_64.length = 64 := by simp only [patches_704_64, List.length_append, size_part704, size_part736]
noncomputable def idx_patches_704_64 := FastIndex.append idx_part704 idx_part736 32 size_part704
noncomputable def patches_640_128 : List Trace.Patch := patches_640_64 ++ patches_704_64
theorem size_patches_640_128 : patches_640_128.length = 128 := by simp only [patches_640_128, List.length_append, size_patches_640_64, size_patches_704_64]
noncomputable def idx_patches_640_128 := FastIndex.append idx_patches_640_64 idx_patches_704_64 64 size_patches_640_64
noncomputable def patches_512_256 : List Trace.Patch := patches_512_128 ++ patches_640_128
theorem size_patches_512_256 : patches_512_256.length = 256 := by simp only [patches_512_256, List.length_append, size_patches_512_128, size_patches_640_128]
noncomputable def idx_patches_512_256 := FastIndex.append idx_patches_512_128 idx_patches_640_128 128 size_patches_512_128
theorem size_part768 : part768.length = 32 := rfl
noncomputable def idx_part768 := FastIndex.chunk part768
theorem size_part800 : part800.length = 32 := rfl
noncomputable def idx_part800 := FastIndex.chunk part800
noncomputable def patches_768_64 : List Trace.Patch := part768 ++ part800
theorem size_patches_768_64 : patches_768_64.length = 64 := by simp only [patches_768_64, List.length_append, size_part768, size_part800]
noncomputable def idx_patches_768_64 := FastIndex.append idx_part768 idx_part800 32 size_part768
theorem size_part832 : part832.length = 32 := rfl
noncomputable def idx_part832 := FastIndex.chunk part832
theorem size_part864 : part864.length = 32 := rfl
noncomputable def idx_part864 := FastIndex.chunk part864
noncomputable def patches_832_64 : List Trace.Patch := part832 ++ part864
theorem size_patches_832_64 : patches_832_64.length = 64 := by simp only [patches_832_64, List.length_append, size_part832, size_part864]
noncomputable def idx_patches_832_64 := FastIndex.append idx_part832 idx_part864 32 size_part832
noncomputable def patches_768_128 : List Trace.Patch := patches_768_64 ++ patches_832_64
theorem size_patches_768_128 : patches_768_128.length = 128 := by simp only [patches_768_128, List.length_append, size_patches_768_64, size_patches_832_64]
noncomputable def idx_patches_768_128 := FastIndex.append idx_patches_768_64 idx_patches_832_64 64 size_patches_768_64
theorem size_part896 : part896.length = 32 := rfl
noncomputable def idx_part896 := FastIndex.chunk part896
theorem size_part928 : part928.length = 32 := rfl
noncomputable def idx_part928 := FastIndex.chunk part928
noncomputable def patches_896_64 : List Trace.Patch := part896 ++ part928
theorem size_patches_896_64 : patches_896_64.length = 64 := by simp only [patches_896_64, List.length_append, size_part896, size_part928]
noncomputable def idx_patches_896_64 := FastIndex.append idx_part896 idx_part928 32 size_part896
theorem size_part960 : part960.length = 32 := rfl
noncomputable def idx_part960 := FastIndex.chunk part960
theorem size_part992 : part992.length = 32 := rfl
noncomputable def idx_part992 := FastIndex.chunk part992
noncomputable def patches_960_64 : List Trace.Patch := part960 ++ part992
theorem size_patches_960_64 : patches_960_64.length = 64 := by simp only [patches_960_64, List.length_append, size_part960, size_part992]
noncomputable def idx_patches_960_64 := FastIndex.append idx_part960 idx_part992 32 size_part960
noncomputable def patches_896_128 : List Trace.Patch := patches_896_64 ++ patches_960_64
theorem size_patches_896_128 : patches_896_128.length = 128 := by simp only [patches_896_128, List.length_append, size_patches_896_64, size_patches_960_64]
noncomputable def idx_patches_896_128 := FastIndex.append idx_patches_896_64 idx_patches_960_64 64 size_patches_896_64
noncomputable def patches_768_256 : List Trace.Patch := patches_768_128 ++ patches_896_128
theorem size_patches_768_256 : patches_768_256.length = 256 := by simp only [patches_768_256, List.length_append, size_patches_768_128, size_patches_896_128]
noncomputable def idx_patches_768_256 := FastIndex.append idx_patches_768_128 idx_patches_896_128 128 size_patches_768_128
noncomputable def patches_512_512 : List Trace.Patch := patches_512_256 ++ patches_768_256
theorem size_patches_512_512 : patches_512_512.length = 512 := by simp only [patches_512_512, List.length_append, size_patches_512_256, size_patches_768_256]
noncomputable def idx_patches_512_512 := FastIndex.append idx_patches_512_256 idx_patches_768_256 256 size_patches_512_256
noncomputable def patches_0_1024 : List Trace.Patch := patches_0_512 ++ patches_512_512
theorem size_patches_0_1024 : patches_0_1024.length = 1024 := by simp only [patches_0_1024, List.length_append, size_patches_0_512, size_patches_512_512]
noncomputable def idx_patches_0_1024 := FastIndex.append idx_patches_0_512 idx_patches_512_512 512 size_patches_0_512
theorem size_part1024 : part1024.length = 32 := rfl
noncomputable def idx_part1024 := FastIndex.chunk part1024
theorem size_part1056 : part1056.length = 32 := rfl
noncomputable def idx_part1056 := FastIndex.chunk part1056
noncomputable def patches_1024_64 : List Trace.Patch := part1024 ++ part1056
theorem size_patches_1024_64 : patches_1024_64.length = 64 := by simp only [patches_1024_64, List.length_append, size_part1024, size_part1056]
noncomputable def idx_patches_1024_64 := FastIndex.append idx_part1024 idx_part1056 32 size_part1024
theorem size_part1088 : part1088.length = 32 := rfl
noncomputable def idx_part1088 := FastIndex.chunk part1088
theorem size_part1120 : part1120.length = 32 := rfl
noncomputable def idx_part1120 := FastIndex.chunk part1120
noncomputable def patches_1088_64 : List Trace.Patch := part1088 ++ part1120
theorem size_patches_1088_64 : patches_1088_64.length = 64 := by simp only [patches_1088_64, List.length_append, size_part1088, size_part1120]
noncomputable def idx_patches_1088_64 := FastIndex.append idx_part1088 idx_part1120 32 size_part1088
noncomputable def patches_1024_128 : List Trace.Patch := patches_1024_64 ++ patches_1088_64
theorem size_patches_1024_128 : patches_1024_128.length = 128 := by simp only [patches_1024_128, List.length_append, size_patches_1024_64, size_patches_1088_64]
noncomputable def idx_patches_1024_128 := FastIndex.append idx_patches_1024_64 idx_patches_1088_64 64 size_patches_1024_64
theorem size_part1152 : part1152.length = 32 := rfl
noncomputable def idx_part1152 := FastIndex.chunk part1152
theorem size_part1184 : part1184.length = 32 := rfl
noncomputable def idx_part1184 := FastIndex.chunk part1184
noncomputable def patches_1152_64 : List Trace.Patch := part1152 ++ part1184
theorem size_patches_1152_64 : patches_1152_64.length = 64 := by simp only [patches_1152_64, List.length_append, size_part1152, size_part1184]
noncomputable def idx_patches_1152_64 := FastIndex.append idx_part1152 idx_part1184 32 size_part1152
theorem size_part1216 : part1216.length = 32 := rfl
noncomputable def idx_part1216 := FastIndex.chunk part1216
theorem size_part1248 : part1248.length = 32 := rfl
noncomputable def idx_part1248 := FastIndex.chunk part1248
noncomputable def patches_1216_64 : List Trace.Patch := part1216 ++ part1248
theorem size_patches_1216_64 : patches_1216_64.length = 64 := by simp only [patches_1216_64, List.length_append, size_part1216, size_part1248]
noncomputable def idx_patches_1216_64 := FastIndex.append idx_part1216 idx_part1248 32 size_part1216
noncomputable def patches_1152_128 : List Trace.Patch := patches_1152_64 ++ patches_1216_64
theorem size_patches_1152_128 : patches_1152_128.length = 128 := by simp only [patches_1152_128, List.length_append, size_patches_1152_64, size_patches_1216_64]
noncomputable def idx_patches_1152_128 := FastIndex.append idx_patches_1152_64 idx_patches_1216_64 64 size_patches_1152_64
noncomputable def patches_1024_256 : List Trace.Patch := patches_1024_128 ++ patches_1152_128
theorem size_patches_1024_256 : patches_1024_256.length = 256 := by simp only [patches_1024_256, List.length_append, size_patches_1024_128, size_patches_1152_128]
noncomputable def idx_patches_1024_256 := FastIndex.append idx_patches_1024_128 idx_patches_1152_128 128 size_patches_1024_128
theorem size_part1280 : part1280.length = 32 := rfl
noncomputable def idx_part1280 := FastIndex.chunk part1280
theorem size_part1312 : part1312.length = 32 := rfl
noncomputable def idx_part1312 := FastIndex.chunk part1312
noncomputable def patches_1280_64 : List Trace.Patch := part1280 ++ part1312
theorem size_patches_1280_64 : patches_1280_64.length = 64 := by simp only [patches_1280_64, List.length_append, size_part1280, size_part1312]
noncomputable def idx_patches_1280_64 := FastIndex.append idx_part1280 idx_part1312 32 size_part1280
theorem size_part1344 : part1344.length = 32 := rfl
noncomputable def idx_part1344 := FastIndex.chunk part1344
theorem size_part1376 : part1376.length = 32 := rfl
noncomputable def idx_part1376 := FastIndex.chunk part1376
noncomputable def patches_1344_64 : List Trace.Patch := part1344 ++ part1376
theorem size_patches_1344_64 : patches_1344_64.length = 64 := by simp only [patches_1344_64, List.length_append, size_part1344, size_part1376]
noncomputable def idx_patches_1344_64 := FastIndex.append idx_part1344 idx_part1376 32 size_part1344
noncomputable def patches_1280_128 : List Trace.Patch := patches_1280_64 ++ patches_1344_64
theorem size_patches_1280_128 : patches_1280_128.length = 128 := by simp only [patches_1280_128, List.length_append, size_patches_1280_64, size_patches_1344_64]
noncomputable def idx_patches_1280_128 := FastIndex.append idx_patches_1280_64 idx_patches_1344_64 64 size_patches_1280_64
theorem size_part1408 : part1408.length = 32 := rfl
noncomputable def idx_part1408 := FastIndex.chunk part1408
theorem size_part1440 : part1440.length = 32 := rfl
noncomputable def idx_part1440 := FastIndex.chunk part1440
noncomputable def patches_1408_64 : List Trace.Patch := part1408 ++ part1440
theorem size_patches_1408_64 : patches_1408_64.length = 64 := by simp only [patches_1408_64, List.length_append, size_part1408, size_part1440]
noncomputable def idx_patches_1408_64 := FastIndex.append idx_part1408 idx_part1440 32 size_part1408
theorem size_part1472 : part1472.length = 32 := rfl
noncomputable def idx_part1472 := FastIndex.chunk part1472
theorem size_part1504 : part1504.length = 32 := rfl
noncomputable def idx_part1504 := FastIndex.chunk part1504
noncomputable def patches_1472_64 : List Trace.Patch := part1472 ++ part1504
theorem size_patches_1472_64 : patches_1472_64.length = 64 := by simp only [patches_1472_64, List.length_append, size_part1472, size_part1504]
noncomputable def idx_patches_1472_64 := FastIndex.append idx_part1472 idx_part1504 32 size_part1472
noncomputable def patches_1408_128 : List Trace.Patch := patches_1408_64 ++ patches_1472_64
theorem size_patches_1408_128 : patches_1408_128.length = 128 := by simp only [patches_1408_128, List.length_append, size_patches_1408_64, size_patches_1472_64]
noncomputable def idx_patches_1408_128 := FastIndex.append idx_patches_1408_64 idx_patches_1472_64 64 size_patches_1408_64
noncomputable def patches_1280_256 : List Trace.Patch := patches_1280_128 ++ patches_1408_128
theorem size_patches_1280_256 : patches_1280_256.length = 256 := by simp only [patches_1280_256, List.length_append, size_patches_1280_128, size_patches_1408_128]
noncomputable def idx_patches_1280_256 := FastIndex.append idx_patches_1280_128 idx_patches_1408_128 128 size_patches_1280_128
noncomputable def patches_1024_512 : List Trace.Patch := patches_1024_256 ++ patches_1280_256
theorem size_patches_1024_512 : patches_1024_512.length = 512 := by simp only [patches_1024_512, List.length_append, size_patches_1024_256, size_patches_1280_256]
noncomputable def idx_patches_1024_512 := FastIndex.append idx_patches_1024_256 idx_patches_1280_256 256 size_patches_1024_256
theorem size_part1536 : part1536.length = 32 := rfl
noncomputable def idx_part1536 := FastIndex.chunk part1536
theorem size_part1568 : part1568.length = 32 := rfl
noncomputable def idx_part1568 := FastIndex.chunk part1568
noncomputable def patches_1536_64 : List Trace.Patch := part1536 ++ part1568
theorem size_patches_1536_64 : patches_1536_64.length = 64 := by simp only [patches_1536_64, List.length_append, size_part1536, size_part1568]
noncomputable def idx_patches_1536_64 := FastIndex.append idx_part1536 idx_part1568 32 size_part1536
theorem size_part1600 : part1600.length = 32 := rfl
noncomputable def idx_part1600 := FastIndex.chunk part1600
theorem size_part1632 : part1632.length = 32 := rfl
noncomputable def idx_part1632 := FastIndex.chunk part1632
noncomputable def patches_1600_64 : List Trace.Patch := part1600 ++ part1632
theorem size_patches_1600_64 : patches_1600_64.length = 64 := by simp only [patches_1600_64, List.length_append, size_part1600, size_part1632]
noncomputable def idx_patches_1600_64 := FastIndex.append idx_part1600 idx_part1632 32 size_part1600
noncomputable def patches_1536_128 : List Trace.Patch := patches_1536_64 ++ patches_1600_64
theorem size_patches_1536_128 : patches_1536_128.length = 128 := by simp only [patches_1536_128, List.length_append, size_patches_1536_64, size_patches_1600_64]
noncomputable def idx_patches_1536_128 := FastIndex.append idx_patches_1536_64 idx_patches_1600_64 64 size_patches_1536_64
theorem size_part1664 : part1664.length = 32 := rfl
noncomputable def idx_part1664 := FastIndex.chunk part1664
theorem size_part1696 : part1696.length = 32 := rfl
noncomputable def idx_part1696 := FastIndex.chunk part1696
noncomputable def patches_1664_64 : List Trace.Patch := part1664 ++ part1696
theorem size_patches_1664_64 : patches_1664_64.length = 64 := by simp only [patches_1664_64, List.length_append, size_part1664, size_part1696]
noncomputable def idx_patches_1664_64 := FastIndex.append idx_part1664 idx_part1696 32 size_part1664
theorem size_part1728 : part1728.length = 32 := rfl
noncomputable def idx_part1728 := FastIndex.chunk part1728
theorem size_part1760 : part1760.length = 32 := rfl
noncomputable def idx_part1760 := FastIndex.chunk part1760
noncomputable def patches_1728_64 : List Trace.Patch := part1728 ++ part1760
theorem size_patches_1728_64 : patches_1728_64.length = 64 := by simp only [patches_1728_64, List.length_append, size_part1728, size_part1760]
noncomputable def idx_patches_1728_64 := FastIndex.append idx_part1728 idx_part1760 32 size_part1728
noncomputable def patches_1664_128 : List Trace.Patch := patches_1664_64 ++ patches_1728_64
theorem size_patches_1664_128 : patches_1664_128.length = 128 := by simp only [patches_1664_128, List.length_append, size_patches_1664_64, size_patches_1728_64]
noncomputable def idx_patches_1664_128 := FastIndex.append idx_patches_1664_64 idx_patches_1728_64 64 size_patches_1664_64
noncomputable def patches_1536_256 : List Trace.Patch := patches_1536_128 ++ patches_1664_128
theorem size_patches_1536_256 : patches_1536_256.length = 256 := by simp only [patches_1536_256, List.length_append, size_patches_1536_128, size_patches_1664_128]
noncomputable def idx_patches_1536_256 := FastIndex.append idx_patches_1536_128 idx_patches_1664_128 128 size_patches_1536_128
theorem size_part1792 : part1792.length = 32 := rfl
noncomputable def idx_part1792 := FastIndex.chunk part1792
theorem size_part1824 : part1824.length = 32 := rfl
noncomputable def idx_part1824 := FastIndex.chunk part1824
noncomputable def patches_1792_64 : List Trace.Patch := part1792 ++ part1824
theorem size_patches_1792_64 : patches_1792_64.length = 64 := by simp only [patches_1792_64, List.length_append, size_part1792, size_part1824]
noncomputable def idx_patches_1792_64 := FastIndex.append idx_part1792 idx_part1824 32 size_part1792
theorem size_part1856 : part1856.length = 32 := rfl
noncomputable def idx_part1856 := FastIndex.chunk part1856
theorem size_part1888 : part1888.length = 32 := rfl
noncomputable def idx_part1888 := FastIndex.chunk part1888
noncomputable def patches_1856_64 : List Trace.Patch := part1856 ++ part1888
theorem size_patches_1856_64 : patches_1856_64.length = 64 := by simp only [patches_1856_64, List.length_append, size_part1856, size_part1888]
noncomputable def idx_patches_1856_64 := FastIndex.append idx_part1856 idx_part1888 32 size_part1856
noncomputable def patches_1792_128 : List Trace.Patch := patches_1792_64 ++ patches_1856_64
theorem size_patches_1792_128 : patches_1792_128.length = 128 := by simp only [patches_1792_128, List.length_append, size_patches_1792_64, size_patches_1856_64]
noncomputable def idx_patches_1792_128 := FastIndex.append idx_patches_1792_64 idx_patches_1856_64 64 size_patches_1792_64
theorem size_part1920 : part1920.length = 32 := rfl
noncomputable def idx_part1920 := FastIndex.chunk part1920
theorem size_part1952 : part1952.length = 32 := rfl
noncomputable def idx_part1952 := FastIndex.chunk part1952
noncomputable def patches_1920_64 : List Trace.Patch := part1920 ++ part1952
theorem size_patches_1920_64 : patches_1920_64.length = 64 := by simp only [patches_1920_64, List.length_append, size_part1920, size_part1952]
noncomputable def idx_patches_1920_64 := FastIndex.append idx_part1920 idx_part1952 32 size_part1920
theorem size_part1984 : part1984.length = 32 := rfl
noncomputable def idx_part1984 := FastIndex.chunk part1984
theorem size_part2016 : part2016.length = 32 := rfl
noncomputable def idx_part2016 := FastIndex.chunk part2016
noncomputable def patches_1984_64 : List Trace.Patch := part1984 ++ part2016
theorem size_patches_1984_64 : patches_1984_64.length = 64 := by simp only [patches_1984_64, List.length_append, size_part1984, size_part2016]
noncomputable def idx_patches_1984_64 := FastIndex.append idx_part1984 idx_part2016 32 size_part1984
noncomputable def patches_1920_128 : List Trace.Patch := patches_1920_64 ++ patches_1984_64
theorem size_patches_1920_128 : patches_1920_128.length = 128 := by simp only [patches_1920_128, List.length_append, size_patches_1920_64, size_patches_1984_64]
noncomputable def idx_patches_1920_128 := FastIndex.append idx_patches_1920_64 idx_patches_1984_64 64 size_patches_1920_64
noncomputable def patches_1792_256 : List Trace.Patch := patches_1792_128 ++ patches_1920_128
theorem size_patches_1792_256 : patches_1792_256.length = 256 := by simp only [patches_1792_256, List.length_append, size_patches_1792_128, size_patches_1920_128]
noncomputable def idx_patches_1792_256 := FastIndex.append idx_patches_1792_128 idx_patches_1920_128 128 size_patches_1792_128
noncomputable def patches_1536_512 : List Trace.Patch := patches_1536_256 ++ patches_1792_256
theorem size_patches_1536_512 : patches_1536_512.length = 512 := by simp only [patches_1536_512, List.length_append, size_patches_1536_256, size_patches_1792_256]
noncomputable def idx_patches_1536_512 := FastIndex.append idx_patches_1536_256 idx_patches_1792_256 256 size_patches_1536_256
noncomputable def patches_1024_1024 : List Trace.Patch := patches_1024_512 ++ patches_1536_512
theorem size_patches_1024_1024 : patches_1024_1024.length = 1024 := by simp only [patches_1024_1024, List.length_append, size_patches_1024_512, size_patches_1536_512]
noncomputable def idx_patches_1024_1024 := FastIndex.append idx_patches_1024_512 idx_patches_1536_512 512 size_patches_1024_512
noncomputable def patches_0_2048 : List Trace.Patch := patches_0_1024 ++ patches_1024_1024
theorem size_patches_0_2048 : patches_0_2048.length = 2048 := by simp only [patches_0_2048, List.length_append, size_patches_0_1024, size_patches_1024_1024]
noncomputable def idx_patches_0_2048 := FastIndex.append idx_patches_0_1024 idx_patches_1024_1024 1024 size_patches_0_1024
theorem size_part2048 : part2048.length = 32 := rfl
noncomputable def idx_part2048 := FastIndex.chunk part2048
theorem size_part2080 : part2080.length = 32 := rfl
noncomputable def idx_part2080 := FastIndex.chunk part2080
noncomputable def patches_2048_64 : List Trace.Patch := part2048 ++ part2080
theorem size_patches_2048_64 : patches_2048_64.length = 64 := by simp only [patches_2048_64, List.length_append, size_part2048, size_part2080]
noncomputable def idx_patches_2048_64 := FastIndex.append idx_part2048 idx_part2080 32 size_part2048
theorem size_part2112 : part2112.length = 32 := rfl
noncomputable def idx_part2112 := FastIndex.chunk part2112
theorem size_part2144 : part2144.length = 32 := rfl
noncomputable def idx_part2144 := FastIndex.chunk part2144
noncomputable def patches_2112_64 : List Trace.Patch := part2112 ++ part2144
theorem size_patches_2112_64 : patches_2112_64.length = 64 := by simp only [patches_2112_64, List.length_append, size_part2112, size_part2144]
noncomputable def idx_patches_2112_64 := FastIndex.append idx_part2112 idx_part2144 32 size_part2112
noncomputable def patches_2048_128 : List Trace.Patch := patches_2048_64 ++ patches_2112_64
theorem size_patches_2048_128 : patches_2048_128.length = 128 := by simp only [patches_2048_128, List.length_append, size_patches_2048_64, size_patches_2112_64]
noncomputable def idx_patches_2048_128 := FastIndex.append idx_patches_2048_64 idx_patches_2112_64 64 size_patches_2048_64
theorem size_part2176 : part2176.length = 32 := rfl
noncomputable def idx_part2176 := FastIndex.chunk part2176
theorem size_part2208 : part2208.length = 32 := rfl
noncomputable def idx_part2208 := FastIndex.chunk part2208
noncomputable def patches_2176_64 : List Trace.Patch := part2176 ++ part2208
theorem size_patches_2176_64 : patches_2176_64.length = 64 := by simp only [patches_2176_64, List.length_append, size_part2176, size_part2208]
noncomputable def idx_patches_2176_64 := FastIndex.append idx_part2176 idx_part2208 32 size_part2176
theorem size_part2240 : part2240.length = 32 := rfl
noncomputable def idx_part2240 := FastIndex.chunk part2240
theorem size_part2272 : part2272.length = 32 := rfl
noncomputable def idx_part2272 := FastIndex.chunk part2272
noncomputable def patches_2240_64 : List Trace.Patch := part2240 ++ part2272
theorem size_patches_2240_64 : patches_2240_64.length = 64 := by simp only [patches_2240_64, List.length_append, size_part2240, size_part2272]
noncomputable def idx_patches_2240_64 := FastIndex.append idx_part2240 idx_part2272 32 size_part2240
noncomputable def patches_2176_128 : List Trace.Patch := patches_2176_64 ++ patches_2240_64
theorem size_patches_2176_128 : patches_2176_128.length = 128 := by simp only [patches_2176_128, List.length_append, size_patches_2176_64, size_patches_2240_64]
noncomputable def idx_patches_2176_128 := FastIndex.append idx_patches_2176_64 idx_patches_2240_64 64 size_patches_2176_64
noncomputable def patches_2048_256 : List Trace.Patch := patches_2048_128 ++ patches_2176_128
theorem size_patches_2048_256 : patches_2048_256.length = 256 := by simp only [patches_2048_256, List.length_append, size_patches_2048_128, size_patches_2176_128]
noncomputable def idx_patches_2048_256 := FastIndex.append idx_patches_2048_128 idx_patches_2176_128 128 size_patches_2048_128
theorem size_part2304 : part2304.length = 32 := rfl
noncomputable def idx_part2304 := FastIndex.chunk part2304
theorem size_part2336 : part2336.length = 32 := rfl
noncomputable def idx_part2336 := FastIndex.chunk part2336
noncomputable def patches_2304_64 : List Trace.Patch := part2304 ++ part2336
theorem size_patches_2304_64 : patches_2304_64.length = 64 := by simp only [patches_2304_64, List.length_append, size_part2304, size_part2336]
noncomputable def idx_patches_2304_64 := FastIndex.append idx_part2304 idx_part2336 32 size_part2304
theorem size_part2368 : part2368.length = 32 := rfl
noncomputable def idx_part2368 := FastIndex.chunk part2368
theorem size_part2400 : part2400.length = 32 := rfl
noncomputable def idx_part2400 := FastIndex.chunk part2400
noncomputable def patches_2368_64 : List Trace.Patch := part2368 ++ part2400
theorem size_patches_2368_64 : patches_2368_64.length = 64 := by simp only [patches_2368_64, List.length_append, size_part2368, size_part2400]
noncomputable def idx_patches_2368_64 := FastIndex.append idx_part2368 idx_part2400 32 size_part2368
noncomputable def patches_2304_128 : List Trace.Patch := patches_2304_64 ++ patches_2368_64
theorem size_patches_2304_128 : patches_2304_128.length = 128 := by simp only [patches_2304_128, List.length_append, size_patches_2304_64, size_patches_2368_64]
noncomputable def idx_patches_2304_128 := FastIndex.append idx_patches_2304_64 idx_patches_2368_64 64 size_patches_2304_64
theorem size_part2432 : part2432.length = 32 := rfl
noncomputable def idx_part2432 := FastIndex.chunk part2432
theorem size_part2464 : part2464.length = 32 := rfl
noncomputable def idx_part2464 := FastIndex.chunk part2464
noncomputable def patches_2432_64 : List Trace.Patch := part2432 ++ part2464
theorem size_patches_2432_64 : patches_2432_64.length = 64 := by simp only [patches_2432_64, List.length_append, size_part2432, size_part2464]
noncomputable def idx_patches_2432_64 := FastIndex.append idx_part2432 idx_part2464 32 size_part2432
theorem size_part2496 : part2496.length = 32 := rfl
noncomputable def idx_part2496 := FastIndex.chunk part2496
theorem size_part2528 : part2528.length = 32 := rfl
noncomputable def idx_part2528 := FastIndex.chunk part2528
noncomputable def patches_2496_64 : List Trace.Patch := part2496 ++ part2528
theorem size_patches_2496_64 : patches_2496_64.length = 64 := by simp only [patches_2496_64, List.length_append, size_part2496, size_part2528]
noncomputable def idx_patches_2496_64 := FastIndex.append idx_part2496 idx_part2528 32 size_part2496
noncomputable def patches_2432_128 : List Trace.Patch := patches_2432_64 ++ patches_2496_64
theorem size_patches_2432_128 : patches_2432_128.length = 128 := by simp only [patches_2432_128, List.length_append, size_patches_2432_64, size_patches_2496_64]
noncomputable def idx_patches_2432_128 := FastIndex.append idx_patches_2432_64 idx_patches_2496_64 64 size_patches_2432_64
noncomputable def patches_2304_256 : List Trace.Patch := patches_2304_128 ++ patches_2432_128
theorem size_patches_2304_256 : patches_2304_256.length = 256 := by simp only [patches_2304_256, List.length_append, size_patches_2304_128, size_patches_2432_128]
noncomputable def idx_patches_2304_256 := FastIndex.append idx_patches_2304_128 idx_patches_2432_128 128 size_patches_2304_128
noncomputable def patches_2048_512 : List Trace.Patch := patches_2048_256 ++ patches_2304_256
theorem size_patches_2048_512 : patches_2048_512.length = 512 := by simp only [patches_2048_512, List.length_append, size_patches_2048_256, size_patches_2304_256]
noncomputable def idx_patches_2048_512 := FastIndex.append idx_patches_2048_256 idx_patches_2304_256 256 size_patches_2048_256
theorem size_part2560 : part2560.length = 32 := rfl
noncomputable def idx_part2560 := FastIndex.chunk part2560
theorem size_part2592 : part2592.length = 32 := rfl
noncomputable def idx_part2592 := FastIndex.chunk part2592
noncomputable def patches_2560_64 : List Trace.Patch := part2560 ++ part2592
theorem size_patches_2560_64 : patches_2560_64.length = 64 := by simp only [patches_2560_64, List.length_append, size_part2560, size_part2592]
noncomputable def idx_patches_2560_64 := FastIndex.append idx_part2560 idx_part2592 32 size_part2560
theorem size_part2624 : part2624.length = 32 := rfl
noncomputable def idx_part2624 := FastIndex.chunk part2624
theorem size_part2656 : part2656.length = 32 := rfl
noncomputable def idx_part2656 := FastIndex.chunk part2656
noncomputable def patches_2624_64 : List Trace.Patch := part2624 ++ part2656
theorem size_patches_2624_64 : patches_2624_64.length = 64 := by simp only [patches_2624_64, List.length_append, size_part2624, size_part2656]
noncomputable def idx_patches_2624_64 := FastIndex.append idx_part2624 idx_part2656 32 size_part2624
noncomputable def patches_2560_128 : List Trace.Patch := patches_2560_64 ++ patches_2624_64
theorem size_patches_2560_128 : patches_2560_128.length = 128 := by simp only [patches_2560_128, List.length_append, size_patches_2560_64, size_patches_2624_64]
noncomputable def idx_patches_2560_128 := FastIndex.append idx_patches_2560_64 idx_patches_2624_64 64 size_patches_2560_64
theorem size_part2688 : part2688.length = 32 := rfl
noncomputable def idx_part2688 := FastIndex.chunk part2688
theorem size_part2720 : part2720.length = 32 := rfl
noncomputable def idx_part2720 := FastIndex.chunk part2720
noncomputable def patches_2688_64 : List Trace.Patch := part2688 ++ part2720
theorem size_patches_2688_64 : patches_2688_64.length = 64 := by simp only [patches_2688_64, List.length_append, size_part2688, size_part2720]
noncomputable def idx_patches_2688_64 := FastIndex.append idx_part2688 idx_part2720 32 size_part2688
theorem size_part2752 : part2752.length = 32 := rfl
noncomputable def idx_part2752 := FastIndex.chunk part2752
theorem size_part2784 : part2784.length = 32 := rfl
noncomputable def idx_part2784 := FastIndex.chunk part2784
noncomputable def patches_2752_64 : List Trace.Patch := part2752 ++ part2784
theorem size_patches_2752_64 : patches_2752_64.length = 64 := by simp only [patches_2752_64, List.length_append, size_part2752, size_part2784]
noncomputable def idx_patches_2752_64 := FastIndex.append idx_part2752 idx_part2784 32 size_part2752
noncomputable def patches_2688_128 : List Trace.Patch := patches_2688_64 ++ patches_2752_64
theorem size_patches_2688_128 : patches_2688_128.length = 128 := by simp only [patches_2688_128, List.length_append, size_patches_2688_64, size_patches_2752_64]
noncomputable def idx_patches_2688_128 := FastIndex.append idx_patches_2688_64 idx_patches_2752_64 64 size_patches_2688_64
noncomputable def patches_2560_256 : List Trace.Patch := patches_2560_128 ++ patches_2688_128
theorem size_patches_2560_256 : patches_2560_256.length = 256 := by simp only [patches_2560_256, List.length_append, size_patches_2560_128, size_patches_2688_128]
noncomputable def idx_patches_2560_256 := FastIndex.append idx_patches_2560_128 idx_patches_2688_128 128 size_patches_2560_128
theorem size_part2816 : part2816.length = 32 := rfl
noncomputable def idx_part2816 := FastIndex.chunk part2816
theorem size_part2848 : part2848.length = 32 := rfl
noncomputable def idx_part2848 := FastIndex.chunk part2848
noncomputable def patches_2816_64 : List Trace.Patch := part2816 ++ part2848
theorem size_patches_2816_64 : patches_2816_64.length = 64 := by simp only [patches_2816_64, List.length_append, size_part2816, size_part2848]
noncomputable def idx_patches_2816_64 := FastIndex.append idx_part2816 idx_part2848 32 size_part2816
theorem size_part2880 : part2880.length = 32 := rfl
noncomputable def idx_part2880 := FastIndex.chunk part2880
theorem size_part2912 : part2912.length = 32 := rfl
noncomputable def idx_part2912 := FastIndex.chunk part2912
noncomputable def patches_2880_64 : List Trace.Patch := part2880 ++ part2912
theorem size_patches_2880_64 : patches_2880_64.length = 64 := by simp only [patches_2880_64, List.length_append, size_part2880, size_part2912]
noncomputable def idx_patches_2880_64 := FastIndex.append idx_part2880 idx_part2912 32 size_part2880
noncomputable def patches_2816_128 : List Trace.Patch := patches_2816_64 ++ patches_2880_64
theorem size_patches_2816_128 : patches_2816_128.length = 128 := by simp only [patches_2816_128, List.length_append, size_patches_2816_64, size_patches_2880_64]
noncomputable def idx_patches_2816_128 := FastIndex.append idx_patches_2816_64 idx_patches_2880_64 64 size_patches_2816_64
theorem size_part2944 : part2944.length = 32 := rfl
noncomputable def idx_part2944 := FastIndex.chunk part2944
theorem size_part2976 : part2976.length = 32 := rfl
noncomputable def idx_part2976 := FastIndex.chunk part2976
noncomputable def patches_2944_64 : List Trace.Patch := part2944 ++ part2976
theorem size_patches_2944_64 : patches_2944_64.length = 64 := by simp only [patches_2944_64, List.length_append, size_part2944, size_part2976]
noncomputable def idx_patches_2944_64 := FastIndex.append idx_part2944 idx_part2976 32 size_part2944
theorem size_part3008 : part3008.length = 32 := rfl
noncomputable def idx_part3008 := FastIndex.chunk part3008
theorem size_part3040 : part3040.length = 32 := rfl
noncomputable def idx_part3040 := FastIndex.chunk part3040
noncomputable def patches_3008_64 : List Trace.Patch := part3008 ++ part3040
theorem size_patches_3008_64 : patches_3008_64.length = 64 := by simp only [patches_3008_64, List.length_append, size_part3008, size_part3040]
noncomputable def idx_patches_3008_64 := FastIndex.append idx_part3008 idx_part3040 32 size_part3008
noncomputable def patches_2944_128 : List Trace.Patch := patches_2944_64 ++ patches_3008_64
theorem size_patches_2944_128 : patches_2944_128.length = 128 := by simp only [patches_2944_128, List.length_append, size_patches_2944_64, size_patches_3008_64]
noncomputable def idx_patches_2944_128 := FastIndex.append idx_patches_2944_64 idx_patches_3008_64 64 size_patches_2944_64
noncomputable def patches_2816_256 : List Trace.Patch := patches_2816_128 ++ patches_2944_128
theorem size_patches_2816_256 : patches_2816_256.length = 256 := by simp only [patches_2816_256, List.length_append, size_patches_2816_128, size_patches_2944_128]
noncomputable def idx_patches_2816_256 := FastIndex.append idx_patches_2816_128 idx_patches_2944_128 128 size_patches_2816_128
noncomputable def patches_2560_512 : List Trace.Patch := patches_2560_256 ++ patches_2816_256
theorem size_patches_2560_512 : patches_2560_512.length = 512 := by simp only [patches_2560_512, List.length_append, size_patches_2560_256, size_patches_2816_256]
noncomputable def idx_patches_2560_512 := FastIndex.append idx_patches_2560_256 idx_patches_2816_256 256 size_patches_2560_256
noncomputable def patches_2048_1024 : List Trace.Patch := patches_2048_512 ++ patches_2560_512
theorem size_patches_2048_1024 : patches_2048_1024.length = 1024 := by simp only [patches_2048_1024, List.length_append, size_patches_2048_512, size_patches_2560_512]
noncomputable def idx_patches_2048_1024 := FastIndex.append idx_patches_2048_512 idx_patches_2560_512 512 size_patches_2048_512
theorem size_part3072 : part3072.length = 32 := rfl
noncomputable def idx_part3072 := FastIndex.chunk part3072
theorem size_part3104 : part3104.length = 32 := rfl
noncomputable def idx_part3104 := FastIndex.chunk part3104
noncomputable def patches_3072_64 : List Trace.Patch := part3072 ++ part3104
theorem size_patches_3072_64 : patches_3072_64.length = 64 := by simp only [patches_3072_64, List.length_append, size_part3072, size_part3104]
noncomputable def idx_patches_3072_64 := FastIndex.append idx_part3072 idx_part3104 32 size_part3072
theorem size_part3136 : part3136.length = 32 := rfl
noncomputable def idx_part3136 := FastIndex.chunk part3136
theorem size_part3168 : part3168.length = 32 := rfl
noncomputable def idx_part3168 := FastIndex.chunk part3168
noncomputable def patches_3136_64 : List Trace.Patch := part3136 ++ part3168
theorem size_patches_3136_64 : patches_3136_64.length = 64 := by simp only [patches_3136_64, List.length_append, size_part3136, size_part3168]
noncomputable def idx_patches_3136_64 := FastIndex.append idx_part3136 idx_part3168 32 size_part3136
noncomputable def patches_3072_128 : List Trace.Patch := patches_3072_64 ++ patches_3136_64
theorem size_patches_3072_128 : patches_3072_128.length = 128 := by simp only [patches_3072_128, List.length_append, size_patches_3072_64, size_patches_3136_64]
noncomputable def idx_patches_3072_128 := FastIndex.append idx_patches_3072_64 idx_patches_3136_64 64 size_patches_3072_64
theorem size_part3200 : part3200.length = 32 := rfl
noncomputable def idx_part3200 := FastIndex.chunk part3200
theorem size_part3232 : part3232.length = 32 := rfl
noncomputable def idx_part3232 := FastIndex.chunk part3232
noncomputable def patches_3200_64 : List Trace.Patch := part3200 ++ part3232
theorem size_patches_3200_64 : patches_3200_64.length = 64 := by simp only [patches_3200_64, List.length_append, size_part3200, size_part3232]
noncomputable def idx_patches_3200_64 := FastIndex.append idx_part3200 idx_part3232 32 size_part3200
theorem size_part3264 : part3264.length = 32 := rfl
noncomputable def idx_part3264 := FastIndex.chunk part3264
theorem size_part3296 : part3296.length = 32 := rfl
noncomputable def idx_part3296 := FastIndex.chunk part3296
noncomputable def patches_3264_64 : List Trace.Patch := part3264 ++ part3296
theorem size_patches_3264_64 : patches_3264_64.length = 64 := by simp only [patches_3264_64, List.length_append, size_part3264, size_part3296]
noncomputable def idx_patches_3264_64 := FastIndex.append idx_part3264 idx_part3296 32 size_part3264
noncomputable def patches_3200_128 : List Trace.Patch := patches_3200_64 ++ patches_3264_64
theorem size_patches_3200_128 : patches_3200_128.length = 128 := by simp only [patches_3200_128, List.length_append, size_patches_3200_64, size_patches_3264_64]
noncomputable def idx_patches_3200_128 := FastIndex.append idx_patches_3200_64 idx_patches_3264_64 64 size_patches_3200_64
noncomputable def patches_3072_256 : List Trace.Patch := patches_3072_128 ++ patches_3200_128
theorem size_patches_3072_256 : patches_3072_256.length = 256 := by simp only [patches_3072_256, List.length_append, size_patches_3072_128, size_patches_3200_128]
noncomputable def idx_patches_3072_256 := FastIndex.append idx_patches_3072_128 idx_patches_3200_128 128 size_patches_3072_128
theorem size_part3328 : part3328.length = 32 := rfl
noncomputable def idx_part3328 := FastIndex.chunk part3328
theorem size_part3360 : part3360.length = 32 := rfl
noncomputable def idx_part3360 := FastIndex.chunk part3360
noncomputable def patches_3328_64 : List Trace.Patch := part3328 ++ part3360
theorem size_patches_3328_64 : patches_3328_64.length = 64 := by simp only [patches_3328_64, List.length_append, size_part3328, size_part3360]
noncomputable def idx_patches_3328_64 := FastIndex.append idx_part3328 idx_part3360 32 size_part3328
theorem size_part3392 : part3392.length = 32 := rfl
noncomputable def idx_part3392 := FastIndex.chunk part3392
theorem size_part3424 : part3424.length = 32 := rfl
noncomputable def idx_part3424 := FastIndex.chunk part3424
noncomputable def patches_3392_64 : List Trace.Patch := part3392 ++ part3424
theorem size_patches_3392_64 : patches_3392_64.length = 64 := by simp only [patches_3392_64, List.length_append, size_part3392, size_part3424]
noncomputable def idx_patches_3392_64 := FastIndex.append idx_part3392 idx_part3424 32 size_part3392
noncomputable def patches_3328_128 : List Trace.Patch := patches_3328_64 ++ patches_3392_64
theorem size_patches_3328_128 : patches_3328_128.length = 128 := by simp only [patches_3328_128, List.length_append, size_patches_3328_64, size_patches_3392_64]
noncomputable def idx_patches_3328_128 := FastIndex.append idx_patches_3328_64 idx_patches_3392_64 64 size_patches_3328_64
theorem size_part3456 : part3456.length = 32 := rfl
noncomputable def idx_part3456 := FastIndex.chunk part3456
theorem size_part3488 : part3488.length = 32 := rfl
noncomputable def idx_part3488 := FastIndex.chunk part3488
noncomputable def patches_3456_64 : List Trace.Patch := part3456 ++ part3488
theorem size_patches_3456_64 : patches_3456_64.length = 64 := by simp only [patches_3456_64, List.length_append, size_part3456, size_part3488]
noncomputable def idx_patches_3456_64 := FastIndex.append idx_part3456 idx_part3488 32 size_part3456
theorem size_part3520 : part3520.length = 32 := rfl
noncomputable def idx_part3520 := FastIndex.chunk part3520
theorem size_part3552 : part3552.length = 32 := rfl
noncomputable def idx_part3552 := FastIndex.chunk part3552
noncomputable def patches_3520_64 : List Trace.Patch := part3520 ++ part3552
theorem size_patches_3520_64 : patches_3520_64.length = 64 := by simp only [patches_3520_64, List.length_append, size_part3520, size_part3552]
noncomputable def idx_patches_3520_64 := FastIndex.append idx_part3520 idx_part3552 32 size_part3520
noncomputable def patches_3456_128 : List Trace.Patch := patches_3456_64 ++ patches_3520_64
theorem size_patches_3456_128 : patches_3456_128.length = 128 := by simp only [patches_3456_128, List.length_append, size_patches_3456_64, size_patches_3520_64]
noncomputable def idx_patches_3456_128 := FastIndex.append idx_patches_3456_64 idx_patches_3520_64 64 size_patches_3456_64
noncomputable def patches_3328_256 : List Trace.Patch := patches_3328_128 ++ patches_3456_128
theorem size_patches_3328_256 : patches_3328_256.length = 256 := by simp only [patches_3328_256, List.length_append, size_patches_3328_128, size_patches_3456_128]
noncomputable def idx_patches_3328_256 := FastIndex.append idx_patches_3328_128 idx_patches_3456_128 128 size_patches_3328_128
noncomputable def patches_3072_512 : List Trace.Patch := patches_3072_256 ++ patches_3328_256
theorem size_patches_3072_512 : patches_3072_512.length = 512 := by simp only [patches_3072_512, List.length_append, size_patches_3072_256, size_patches_3328_256]
noncomputable def idx_patches_3072_512 := FastIndex.append idx_patches_3072_256 idx_patches_3328_256 256 size_patches_3072_256
theorem size_part3584 : part3584.length = 32 := rfl
noncomputable def idx_part3584 := FastIndex.chunk part3584
theorem size_part3616 : part3616.length = 32 := rfl
noncomputable def idx_part3616 := FastIndex.chunk part3616
noncomputable def patches_3584_64 : List Trace.Patch := part3584 ++ part3616
theorem size_patches_3584_64 : patches_3584_64.length = 64 := by simp only [patches_3584_64, List.length_append, size_part3584, size_part3616]
noncomputable def idx_patches_3584_64 := FastIndex.append idx_part3584 idx_part3616 32 size_part3584
theorem size_part3648 : part3648.length = 32 := rfl
noncomputable def idx_part3648 := FastIndex.chunk part3648
theorem size_part3680 : part3680.length = 32 := rfl
noncomputable def idx_part3680 := FastIndex.chunk part3680
noncomputable def patches_3648_64 : List Trace.Patch := part3648 ++ part3680
theorem size_patches_3648_64 : patches_3648_64.length = 64 := by simp only [patches_3648_64, List.length_append, size_part3648, size_part3680]
noncomputable def idx_patches_3648_64 := FastIndex.append idx_part3648 idx_part3680 32 size_part3648
noncomputable def patches_3584_128 : List Trace.Patch := patches_3584_64 ++ patches_3648_64
theorem size_patches_3584_128 : patches_3584_128.length = 128 := by simp only [patches_3584_128, List.length_append, size_patches_3584_64, size_patches_3648_64]
noncomputable def idx_patches_3584_128 := FastIndex.append idx_patches_3584_64 idx_patches_3648_64 64 size_patches_3584_64
theorem size_part3712 : part3712.length = 32 := rfl
noncomputable def idx_part3712 := FastIndex.chunk part3712
theorem size_part3744 : part3744.length = 32 := rfl
noncomputable def idx_part3744 := FastIndex.chunk part3744
noncomputable def patches_3712_64 : List Trace.Patch := part3712 ++ part3744
theorem size_patches_3712_64 : patches_3712_64.length = 64 := by simp only [patches_3712_64, List.length_append, size_part3712, size_part3744]
noncomputable def idx_patches_3712_64 := FastIndex.append idx_part3712 idx_part3744 32 size_part3712
theorem size_part3776 : part3776.length = 32 := rfl
noncomputable def idx_part3776 := FastIndex.chunk part3776
theorem size_part3808 : part3808.length = 32 := rfl
noncomputable def idx_part3808 := FastIndex.chunk part3808
noncomputable def patches_3776_64 : List Trace.Patch := part3776 ++ part3808
theorem size_patches_3776_64 : patches_3776_64.length = 64 := by simp only [patches_3776_64, List.length_append, size_part3776, size_part3808]
noncomputable def idx_patches_3776_64 := FastIndex.append idx_part3776 idx_part3808 32 size_part3776
noncomputable def patches_3712_128 : List Trace.Patch := patches_3712_64 ++ patches_3776_64
theorem size_patches_3712_128 : patches_3712_128.length = 128 := by simp only [patches_3712_128, List.length_append, size_patches_3712_64, size_patches_3776_64]
noncomputable def idx_patches_3712_128 := FastIndex.append idx_patches_3712_64 idx_patches_3776_64 64 size_patches_3712_64
noncomputable def patches_3584_256 : List Trace.Patch := patches_3584_128 ++ patches_3712_128
theorem size_patches_3584_256 : patches_3584_256.length = 256 := by simp only [patches_3584_256, List.length_append, size_patches_3584_128, size_patches_3712_128]
noncomputable def idx_patches_3584_256 := FastIndex.append idx_patches_3584_128 idx_patches_3712_128 128 size_patches_3584_128
theorem size_part3840 : part3840.length = 32 := rfl
noncomputable def idx_part3840 := FastIndex.chunk part3840
theorem size_part3872 : part3872.length = 32 := rfl
noncomputable def idx_part3872 := FastIndex.chunk part3872
noncomputable def patches_3840_64 : List Trace.Patch := part3840 ++ part3872
theorem size_patches_3840_64 : patches_3840_64.length = 64 := by simp only [patches_3840_64, List.length_append, size_part3840, size_part3872]
noncomputable def idx_patches_3840_64 := FastIndex.append idx_part3840 idx_part3872 32 size_part3840
theorem size_part3904 : part3904.length = 32 := rfl
noncomputable def idx_part3904 := FastIndex.chunk part3904
theorem size_part3936 : part3936.length = 32 := rfl
noncomputable def idx_part3936 := FastIndex.chunk part3936
noncomputable def patches_3904_64 : List Trace.Patch := part3904 ++ part3936
theorem size_patches_3904_64 : patches_3904_64.length = 64 := by simp only [patches_3904_64, List.length_append, size_part3904, size_part3936]
noncomputable def idx_patches_3904_64 := FastIndex.append idx_part3904 idx_part3936 32 size_part3904
noncomputable def patches_3840_128 : List Trace.Patch := patches_3840_64 ++ patches_3904_64
theorem size_patches_3840_128 : patches_3840_128.length = 128 := by simp only [patches_3840_128, List.length_append, size_patches_3840_64, size_patches_3904_64]
noncomputable def idx_patches_3840_128 := FastIndex.append idx_patches_3840_64 idx_patches_3904_64 64 size_patches_3840_64
theorem size_part3968 : part3968.length = 32 := rfl
noncomputable def idx_part3968 := FastIndex.chunk part3968
theorem size_part4000 : part4000.length = 32 := rfl
noncomputable def idx_part4000 := FastIndex.chunk part4000
noncomputable def patches_3968_64 : List Trace.Patch := part3968 ++ part4000
theorem size_patches_3968_64 : patches_3968_64.length = 64 := by simp only [patches_3968_64, List.length_append, size_part3968, size_part4000]
noncomputable def idx_patches_3968_64 := FastIndex.append idx_part3968 idx_part4000 32 size_part3968
theorem size_part4032 : part4032.length = 32 := rfl
noncomputable def idx_part4032 := FastIndex.chunk part4032
theorem size_part4064 : part4064.length = 32 := rfl
noncomputable def idx_part4064 := FastIndex.chunk part4064
noncomputable def patches_4032_64 : List Trace.Patch := part4032 ++ part4064
theorem size_patches_4032_64 : patches_4032_64.length = 64 := by simp only [patches_4032_64, List.length_append, size_part4032, size_part4064]
noncomputable def idx_patches_4032_64 := FastIndex.append idx_part4032 idx_part4064 32 size_part4032
noncomputable def patches_3968_128 : List Trace.Patch := patches_3968_64 ++ patches_4032_64
theorem size_patches_3968_128 : patches_3968_128.length = 128 := by simp only [patches_3968_128, List.length_append, size_patches_3968_64, size_patches_4032_64]
noncomputable def idx_patches_3968_128 := FastIndex.append idx_patches_3968_64 idx_patches_4032_64 64 size_patches_3968_64
noncomputable def patches_3840_256 : List Trace.Patch := patches_3840_128 ++ patches_3968_128
theorem size_patches_3840_256 : patches_3840_256.length = 256 := by simp only [patches_3840_256, List.length_append, size_patches_3840_128, size_patches_3968_128]
noncomputable def idx_patches_3840_256 := FastIndex.append idx_patches_3840_128 idx_patches_3968_128 128 size_patches_3840_128
noncomputable def patches_3584_512 : List Trace.Patch := patches_3584_256 ++ patches_3840_256
theorem size_patches_3584_512 : patches_3584_512.length = 512 := by simp only [patches_3584_512, List.length_append, size_patches_3584_256, size_patches_3840_256]
noncomputable def idx_patches_3584_512 := FastIndex.append idx_patches_3584_256 idx_patches_3840_256 256 size_patches_3584_256
noncomputable def patches_3072_1024 : List Trace.Patch := patches_3072_512 ++ patches_3584_512
theorem size_patches_3072_1024 : patches_3072_1024.length = 1024 := by simp only [patches_3072_1024, List.length_append, size_patches_3072_512, size_patches_3584_512]
noncomputable def idx_patches_3072_1024 := FastIndex.append idx_patches_3072_512 idx_patches_3584_512 512 size_patches_3072_512
noncomputable def patches_2048_2048 : List Trace.Patch := patches_2048_1024 ++ patches_3072_1024
theorem size_patches_2048_2048 : patches_2048_2048.length = 2048 := by simp only [patches_2048_2048, List.length_append, size_patches_2048_1024, size_patches_3072_1024]
noncomputable def idx_patches_2048_2048 := FastIndex.append idx_patches_2048_1024 idx_patches_3072_1024 1024 size_patches_2048_1024
noncomputable def patches_0_4096 : List Trace.Patch := patches_0_2048 ++ patches_2048_2048
theorem size_patches_0_4096 : patches_0_4096.length = 4096 := by simp only [patches_0_4096, List.length_append, size_patches_0_2048, size_patches_2048_2048]
noncomputable def idx_patches_0_4096 := FastIndex.append idx_patches_0_2048 idx_patches_2048_2048 2048 size_patches_0_2048
theorem size_part4096 : part4096.length = 32 := rfl
noncomputable def idx_part4096 := FastIndex.chunk part4096
theorem size_part4128 : part4128.length = 32 := rfl
noncomputable def idx_part4128 := FastIndex.chunk part4128
noncomputable def patches_4096_64 : List Trace.Patch := part4096 ++ part4128
theorem size_patches_4096_64 : patches_4096_64.length = 64 := by simp only [patches_4096_64, List.length_append, size_part4096, size_part4128]
noncomputable def idx_patches_4096_64 := FastIndex.append idx_part4096 idx_part4128 32 size_part4096
theorem size_part4160 : part4160.length = 32 := rfl
noncomputable def idx_part4160 := FastIndex.chunk part4160
theorem size_part4192 : part4192.length = 32 := rfl
noncomputable def idx_part4192 := FastIndex.chunk part4192
noncomputable def patches_4160_64 : List Trace.Patch := part4160 ++ part4192
theorem size_patches_4160_64 : patches_4160_64.length = 64 := by simp only [patches_4160_64, List.length_append, size_part4160, size_part4192]
noncomputable def idx_patches_4160_64 := FastIndex.append idx_part4160 idx_part4192 32 size_part4160
noncomputable def patches_4096_128 : List Trace.Patch := patches_4096_64 ++ patches_4160_64
theorem size_patches_4096_128 : patches_4096_128.length = 128 := by simp only [patches_4096_128, List.length_append, size_patches_4096_64, size_patches_4160_64]
noncomputable def idx_patches_4096_128 := FastIndex.append idx_patches_4096_64 idx_patches_4160_64 64 size_patches_4096_64
theorem size_part4224 : part4224.length = 32 := rfl
noncomputable def idx_part4224 := FastIndex.chunk part4224
theorem size_part4256 : part4256.length = 32 := rfl
noncomputable def idx_part4256 := FastIndex.chunk part4256
noncomputable def patches_4224_64 : List Trace.Patch := part4224 ++ part4256
theorem size_patches_4224_64 : patches_4224_64.length = 64 := by simp only [patches_4224_64, List.length_append, size_part4224, size_part4256]
noncomputable def idx_patches_4224_64 := FastIndex.append idx_part4224 idx_part4256 32 size_part4224
theorem size_part4288 : part4288.length = 32 := rfl
noncomputable def idx_part4288 := FastIndex.chunk part4288
theorem size_part4320 : part4320.length = 32 := rfl
noncomputable def idx_part4320 := FastIndex.chunk part4320
noncomputable def patches_4288_64 : List Trace.Patch := part4288 ++ part4320
theorem size_patches_4288_64 : patches_4288_64.length = 64 := by simp only [patches_4288_64, List.length_append, size_part4288, size_part4320]
noncomputable def idx_patches_4288_64 := FastIndex.append idx_part4288 idx_part4320 32 size_part4288
noncomputable def patches_4224_128 : List Trace.Patch := patches_4224_64 ++ patches_4288_64
theorem size_patches_4224_128 : patches_4224_128.length = 128 := by simp only [patches_4224_128, List.length_append, size_patches_4224_64, size_patches_4288_64]
noncomputable def idx_patches_4224_128 := FastIndex.append idx_patches_4224_64 idx_patches_4288_64 64 size_patches_4224_64
noncomputable def patches_4096_256 : List Trace.Patch := patches_4096_128 ++ patches_4224_128
theorem size_patches_4096_256 : patches_4096_256.length = 256 := by simp only [patches_4096_256, List.length_append, size_patches_4096_128, size_patches_4224_128]
noncomputable def idx_patches_4096_256 := FastIndex.append idx_patches_4096_128 idx_patches_4224_128 128 size_patches_4096_128
theorem size_part4352 : part4352.length = 32 := rfl
noncomputable def idx_part4352 := FastIndex.chunk part4352
theorem size_part4384 : part4384.length = 32 := rfl
noncomputable def idx_part4384 := FastIndex.chunk part4384
noncomputable def patches_4352_64 : List Trace.Patch := part4352 ++ part4384
theorem size_patches_4352_64 : patches_4352_64.length = 64 := by simp only [patches_4352_64, List.length_append, size_part4352, size_part4384]
noncomputable def idx_patches_4352_64 := FastIndex.append idx_part4352 idx_part4384 32 size_part4352
theorem size_part4416 : part4416.length = 32 := rfl
noncomputable def idx_part4416 := FastIndex.chunk part4416
theorem size_part4448 : part4448.length = 32 := rfl
noncomputable def idx_part4448 := FastIndex.chunk part4448
noncomputable def patches_4416_64 : List Trace.Patch := part4416 ++ part4448
theorem size_patches_4416_64 : patches_4416_64.length = 64 := by simp only [patches_4416_64, List.length_append, size_part4416, size_part4448]
noncomputable def idx_patches_4416_64 := FastIndex.append idx_part4416 idx_part4448 32 size_part4416
noncomputable def patches_4352_128 : List Trace.Patch := patches_4352_64 ++ patches_4416_64
theorem size_patches_4352_128 : patches_4352_128.length = 128 := by simp only [patches_4352_128, List.length_append, size_patches_4352_64, size_patches_4416_64]
noncomputable def idx_patches_4352_128 := FastIndex.append idx_patches_4352_64 idx_patches_4416_64 64 size_patches_4352_64
theorem size_part4480 : part4480.length = 32 := rfl
noncomputable def idx_part4480 := FastIndex.chunk part4480
theorem size_part4512 : part4512.length = 32 := rfl
noncomputable def idx_part4512 := FastIndex.chunk part4512
noncomputable def patches_4480_64 : List Trace.Patch := part4480 ++ part4512
theorem size_patches_4480_64 : patches_4480_64.length = 64 := by simp only [patches_4480_64, List.length_append, size_part4480, size_part4512]
noncomputable def idx_patches_4480_64 := FastIndex.append idx_part4480 idx_part4512 32 size_part4480
theorem size_part4544 : part4544.length = 32 := rfl
noncomputable def idx_part4544 := FastIndex.chunk part4544
theorem size_part4576 : part4576.length = 32 := rfl
noncomputable def idx_part4576 := FastIndex.chunk part4576
noncomputable def patches_4544_64 : List Trace.Patch := part4544 ++ part4576
theorem size_patches_4544_64 : patches_4544_64.length = 64 := by simp only [patches_4544_64, List.length_append, size_part4544, size_part4576]
noncomputable def idx_patches_4544_64 := FastIndex.append idx_part4544 idx_part4576 32 size_part4544
noncomputable def patches_4480_128 : List Trace.Patch := patches_4480_64 ++ patches_4544_64
theorem size_patches_4480_128 : patches_4480_128.length = 128 := by simp only [patches_4480_128, List.length_append, size_patches_4480_64, size_patches_4544_64]
noncomputable def idx_patches_4480_128 := FastIndex.append idx_patches_4480_64 idx_patches_4544_64 64 size_patches_4480_64
noncomputable def patches_4352_256 : List Trace.Patch := patches_4352_128 ++ patches_4480_128
theorem size_patches_4352_256 : patches_4352_256.length = 256 := by simp only [patches_4352_256, List.length_append, size_patches_4352_128, size_patches_4480_128]
noncomputable def idx_patches_4352_256 := FastIndex.append idx_patches_4352_128 idx_patches_4480_128 128 size_patches_4352_128
noncomputable def patches_4096_512 : List Trace.Patch := patches_4096_256 ++ patches_4352_256
theorem size_patches_4096_512 : patches_4096_512.length = 512 := by simp only [patches_4096_512, List.length_append, size_patches_4096_256, size_patches_4352_256]
noncomputable def idx_patches_4096_512 := FastIndex.append idx_patches_4096_256 idx_patches_4352_256 256 size_patches_4096_256
theorem size_part4608 : part4608.length = 32 := rfl
noncomputable def idx_part4608 := FastIndex.chunk part4608
theorem size_part4640 : part4640.length = 32 := rfl
noncomputable def idx_part4640 := FastIndex.chunk part4640
noncomputable def patches_4608_64 : List Trace.Patch := part4608 ++ part4640
theorem size_patches_4608_64 : patches_4608_64.length = 64 := by simp only [patches_4608_64, List.length_append, size_part4608, size_part4640]
noncomputable def idx_patches_4608_64 := FastIndex.append idx_part4608 idx_part4640 32 size_part4608
theorem size_part4672 : part4672.length = 32 := rfl
noncomputable def idx_part4672 := FastIndex.chunk part4672
theorem size_part4704 : part4704.length = 32 := rfl
noncomputable def idx_part4704 := FastIndex.chunk part4704
noncomputable def patches_4672_64 : List Trace.Patch := part4672 ++ part4704
theorem size_patches_4672_64 : patches_4672_64.length = 64 := by simp only [patches_4672_64, List.length_append, size_part4672, size_part4704]
noncomputable def idx_patches_4672_64 := FastIndex.append idx_part4672 idx_part4704 32 size_part4672
noncomputable def patches_4608_128 : List Trace.Patch := patches_4608_64 ++ patches_4672_64
theorem size_patches_4608_128 : patches_4608_128.length = 128 := by simp only [patches_4608_128, List.length_append, size_patches_4608_64, size_patches_4672_64]
noncomputable def idx_patches_4608_128 := FastIndex.append idx_patches_4608_64 idx_patches_4672_64 64 size_patches_4608_64
theorem size_part4736 : part4736.length = 32 := rfl
noncomputable def idx_part4736 := FastIndex.chunk part4736
theorem size_part4768 : part4768.length = 32 := rfl
noncomputable def idx_part4768 := FastIndex.chunk part4768
noncomputable def patches_4736_64 : List Trace.Patch := part4736 ++ part4768
theorem size_patches_4736_64 : patches_4736_64.length = 64 := by simp only [patches_4736_64, List.length_append, size_part4736, size_part4768]
noncomputable def idx_patches_4736_64 := FastIndex.append idx_part4736 idx_part4768 32 size_part4736
theorem size_part4800 : part4800.length = 32 := rfl
noncomputable def idx_part4800 := FastIndex.chunk part4800
theorem size_part4832 : part4832.length = 32 := rfl
noncomputable def idx_part4832 := FastIndex.chunk part4832
noncomputable def patches_4800_64 : List Trace.Patch := part4800 ++ part4832
theorem size_patches_4800_64 : patches_4800_64.length = 64 := by simp only [patches_4800_64, List.length_append, size_part4800, size_part4832]
noncomputable def idx_patches_4800_64 := FastIndex.append idx_part4800 idx_part4832 32 size_part4800
noncomputable def patches_4736_128 : List Trace.Patch := patches_4736_64 ++ patches_4800_64
theorem size_patches_4736_128 : patches_4736_128.length = 128 := by simp only [patches_4736_128, List.length_append, size_patches_4736_64, size_patches_4800_64]
noncomputable def idx_patches_4736_128 := FastIndex.append idx_patches_4736_64 idx_patches_4800_64 64 size_patches_4736_64
noncomputable def patches_4608_256 : List Trace.Patch := patches_4608_128 ++ patches_4736_128
theorem size_patches_4608_256 : patches_4608_256.length = 256 := by simp only [patches_4608_256, List.length_append, size_patches_4608_128, size_patches_4736_128]
noncomputable def idx_patches_4608_256 := FastIndex.append idx_patches_4608_128 idx_patches_4736_128 128 size_patches_4608_128
theorem size_part4864 : part4864.length = 32 := rfl
noncomputable def idx_part4864 := FastIndex.chunk part4864
theorem size_part4896 : part4896.length = 32 := rfl
noncomputable def idx_part4896 := FastIndex.chunk part4896
noncomputable def patches_4864_64 : List Trace.Patch := part4864 ++ part4896
theorem size_patches_4864_64 : patches_4864_64.length = 64 := by simp only [patches_4864_64, List.length_append, size_part4864, size_part4896]
noncomputable def idx_patches_4864_64 := FastIndex.append idx_part4864 idx_part4896 32 size_part4864
theorem size_part4928 : part4928.length = 32 := rfl
noncomputable def idx_part4928 := FastIndex.chunk part4928
theorem size_part4960 : part4960.length = 32 := rfl
noncomputable def idx_part4960 := FastIndex.chunk part4960
noncomputable def patches_4928_64 : List Trace.Patch := part4928 ++ part4960
theorem size_patches_4928_64 : patches_4928_64.length = 64 := by simp only [patches_4928_64, List.length_append, size_part4928, size_part4960]
noncomputable def idx_patches_4928_64 := FastIndex.append idx_part4928 idx_part4960 32 size_part4928
noncomputable def patches_4864_128 : List Trace.Patch := patches_4864_64 ++ patches_4928_64
theorem size_patches_4864_128 : patches_4864_128.length = 128 := by simp only [patches_4864_128, List.length_append, size_patches_4864_64, size_patches_4928_64]
noncomputable def idx_patches_4864_128 := FastIndex.append idx_patches_4864_64 idx_patches_4928_64 64 size_patches_4864_64
theorem size_part4992 : part4992.length = 32 := rfl
noncomputable def idx_part4992 := FastIndex.chunk part4992
theorem size_part5024 : part5024.length = 32 := rfl
noncomputable def idx_part5024 := FastIndex.chunk part5024
noncomputable def patches_4992_64 : List Trace.Patch := part4992 ++ part5024
theorem size_patches_4992_64 : patches_4992_64.length = 64 := by simp only [patches_4992_64, List.length_append, size_part4992, size_part5024]
noncomputable def idx_patches_4992_64 := FastIndex.append idx_part4992 idx_part5024 32 size_part4992
theorem size_part5056 : part5056.length = 32 := rfl
noncomputable def idx_part5056 := FastIndex.chunk part5056
theorem size_part5088 : part5088.length = 32 := rfl
noncomputable def idx_part5088 := FastIndex.chunk part5088
noncomputable def patches_5056_64 : List Trace.Patch := part5056 ++ part5088
theorem size_patches_5056_64 : patches_5056_64.length = 64 := by simp only [patches_5056_64, List.length_append, size_part5056, size_part5088]
noncomputable def idx_patches_5056_64 := FastIndex.append idx_part5056 idx_part5088 32 size_part5056
noncomputable def patches_4992_128 : List Trace.Patch := patches_4992_64 ++ patches_5056_64
theorem size_patches_4992_128 : patches_4992_128.length = 128 := by simp only [patches_4992_128, List.length_append, size_patches_4992_64, size_patches_5056_64]
noncomputable def idx_patches_4992_128 := FastIndex.append idx_patches_4992_64 idx_patches_5056_64 64 size_patches_4992_64
noncomputable def patches_4864_256 : List Trace.Patch := patches_4864_128 ++ patches_4992_128
theorem size_patches_4864_256 : patches_4864_256.length = 256 := by simp only [patches_4864_256, List.length_append, size_patches_4864_128, size_patches_4992_128]
noncomputable def idx_patches_4864_256 := FastIndex.append idx_patches_4864_128 idx_patches_4992_128 128 size_patches_4864_128
noncomputable def patches_4608_512 : List Trace.Patch := patches_4608_256 ++ patches_4864_256
theorem size_patches_4608_512 : patches_4608_512.length = 512 := by simp only [patches_4608_512, List.length_append, size_patches_4608_256, size_patches_4864_256]
noncomputable def idx_patches_4608_512 := FastIndex.append idx_patches_4608_256 idx_patches_4864_256 256 size_patches_4608_256
noncomputable def patches_4096_1024 : List Trace.Patch := patches_4096_512 ++ patches_4608_512
theorem size_patches_4096_1024 : patches_4096_1024.length = 1024 := by simp only [patches_4096_1024, List.length_append, size_patches_4096_512, size_patches_4608_512]
noncomputable def idx_patches_4096_1024 := FastIndex.append idx_patches_4096_512 idx_patches_4608_512 512 size_patches_4096_512
theorem size_part5120 : part5120.length = 32 := rfl
noncomputable def idx_part5120 := FastIndex.chunk part5120
theorem size_part5152 : part5152.length = 32 := rfl
noncomputable def idx_part5152 := FastIndex.chunk part5152
noncomputable def patches_5120_64 : List Trace.Patch := part5120 ++ part5152
theorem size_patches_5120_64 : patches_5120_64.length = 64 := by simp only [patches_5120_64, List.length_append, size_part5120, size_part5152]
noncomputable def idx_patches_5120_64 := FastIndex.append idx_part5120 idx_part5152 32 size_part5120
theorem size_part5184 : part5184.length = 32 := rfl
noncomputable def idx_part5184 := FastIndex.chunk part5184
theorem size_part5216 : part5216.length = 32 := rfl
noncomputable def idx_part5216 := FastIndex.chunk part5216
noncomputable def patches_5184_64 : List Trace.Patch := part5184 ++ part5216
theorem size_patches_5184_64 : patches_5184_64.length = 64 := by simp only [patches_5184_64, List.length_append, size_part5184, size_part5216]
noncomputable def idx_patches_5184_64 := FastIndex.append idx_part5184 idx_part5216 32 size_part5184
noncomputable def patches_5120_128 : List Trace.Patch := patches_5120_64 ++ patches_5184_64
theorem size_patches_5120_128 : patches_5120_128.length = 128 := by simp only [patches_5120_128, List.length_append, size_patches_5120_64, size_patches_5184_64]
noncomputable def idx_patches_5120_128 := FastIndex.append idx_patches_5120_64 idx_patches_5184_64 64 size_patches_5120_64
theorem size_part5248 : part5248.length = 32 := rfl
noncomputable def idx_part5248 := FastIndex.chunk part5248
theorem size_part5280 : part5280.length = 32 := rfl
noncomputable def idx_part5280 := FastIndex.chunk part5280
noncomputable def patches_5248_64 : List Trace.Patch := part5248 ++ part5280
theorem size_patches_5248_64 : patches_5248_64.length = 64 := by simp only [patches_5248_64, List.length_append, size_part5248, size_part5280]
noncomputable def idx_patches_5248_64 := FastIndex.append idx_part5248 idx_part5280 32 size_part5248
theorem size_part5312 : part5312.length = 32 := rfl
noncomputable def idx_part5312 := FastIndex.chunk part5312
theorem size_part5344 : part5344.length = 32 := rfl
noncomputable def idx_part5344 := FastIndex.chunk part5344
noncomputable def patches_5312_64 : List Trace.Patch := part5312 ++ part5344
theorem size_patches_5312_64 : patches_5312_64.length = 64 := by simp only [patches_5312_64, List.length_append, size_part5312, size_part5344]
noncomputable def idx_patches_5312_64 := FastIndex.append idx_part5312 idx_part5344 32 size_part5312
noncomputable def patches_5248_128 : List Trace.Patch := patches_5248_64 ++ patches_5312_64
theorem size_patches_5248_128 : patches_5248_128.length = 128 := by simp only [patches_5248_128, List.length_append, size_patches_5248_64, size_patches_5312_64]
noncomputable def idx_patches_5248_128 := FastIndex.append idx_patches_5248_64 idx_patches_5312_64 64 size_patches_5248_64
noncomputable def patches_5120_256 : List Trace.Patch := patches_5120_128 ++ patches_5248_128
theorem size_patches_5120_256 : patches_5120_256.length = 256 := by simp only [patches_5120_256, List.length_append, size_patches_5120_128, size_patches_5248_128]
noncomputable def idx_patches_5120_256 := FastIndex.append idx_patches_5120_128 idx_patches_5248_128 128 size_patches_5120_128
theorem size_part5376 : part5376.length = 32 := rfl
noncomputable def idx_part5376 := FastIndex.chunk part5376
theorem size_part5408 : part5408.length = 32 := rfl
noncomputable def idx_part5408 := FastIndex.chunk part5408
noncomputable def patches_5376_64 : List Trace.Patch := part5376 ++ part5408
theorem size_patches_5376_64 : patches_5376_64.length = 64 := by simp only [patches_5376_64, List.length_append, size_part5376, size_part5408]
noncomputable def idx_patches_5376_64 := FastIndex.append idx_part5376 idx_part5408 32 size_part5376
theorem size_part5440 : part5440.length = 32 := rfl
noncomputable def idx_part5440 := FastIndex.chunk part5440
theorem size_part5472 : part5472.length = 32 := rfl
noncomputable def idx_part5472 := FastIndex.chunk part5472
noncomputable def patches_5440_64 : List Trace.Patch := part5440 ++ part5472
theorem size_patches_5440_64 : patches_5440_64.length = 64 := by simp only [patches_5440_64, List.length_append, size_part5440, size_part5472]
noncomputable def idx_patches_5440_64 := FastIndex.append idx_part5440 idx_part5472 32 size_part5440
noncomputable def patches_5376_128 : List Trace.Patch := patches_5376_64 ++ patches_5440_64
theorem size_patches_5376_128 : patches_5376_128.length = 128 := by simp only [patches_5376_128, List.length_append, size_patches_5376_64, size_patches_5440_64]
noncomputable def idx_patches_5376_128 := FastIndex.append idx_patches_5376_64 idx_patches_5440_64 64 size_patches_5376_64
theorem size_part5504 : part5504.length = 32 := rfl
noncomputable def idx_part5504 := FastIndex.chunk part5504
theorem size_part5536 : part5536.length = 32 := rfl
noncomputable def idx_part5536 := FastIndex.chunk part5536
noncomputable def patches_5504_64 : List Trace.Patch := part5504 ++ part5536
theorem size_patches_5504_64 : patches_5504_64.length = 64 := by simp only [patches_5504_64, List.length_append, size_part5504, size_part5536]
noncomputable def idx_patches_5504_64 := FastIndex.append idx_part5504 idx_part5536 32 size_part5504
theorem size_part5568 : part5568.length = 32 := rfl
noncomputable def idx_part5568 := FastIndex.chunk part5568
theorem size_part5600 : part5600.length = 32 := rfl
noncomputable def idx_part5600 := FastIndex.chunk part5600
noncomputable def patches_5568_64 : List Trace.Patch := part5568 ++ part5600
theorem size_patches_5568_64 : patches_5568_64.length = 64 := by simp only [patches_5568_64, List.length_append, size_part5568, size_part5600]
noncomputable def idx_patches_5568_64 := FastIndex.append idx_part5568 idx_part5600 32 size_part5568
noncomputable def patches_5504_128 : List Trace.Patch := patches_5504_64 ++ patches_5568_64
theorem size_patches_5504_128 : patches_5504_128.length = 128 := by simp only [patches_5504_128, List.length_append, size_patches_5504_64, size_patches_5568_64]
noncomputable def idx_patches_5504_128 := FastIndex.append idx_patches_5504_64 idx_patches_5568_64 64 size_patches_5504_64
noncomputable def patches_5376_256 : List Trace.Patch := patches_5376_128 ++ patches_5504_128
theorem size_patches_5376_256 : patches_5376_256.length = 256 := by simp only [patches_5376_256, List.length_append, size_patches_5376_128, size_patches_5504_128]
noncomputable def idx_patches_5376_256 := FastIndex.append idx_patches_5376_128 idx_patches_5504_128 128 size_patches_5376_128
noncomputable def patches_5120_512 : List Trace.Patch := patches_5120_256 ++ patches_5376_256
theorem size_patches_5120_512 : patches_5120_512.length = 512 := by simp only [patches_5120_512, List.length_append, size_patches_5120_256, size_patches_5376_256]
noncomputable def idx_patches_5120_512 := FastIndex.append idx_patches_5120_256 idx_patches_5376_256 256 size_patches_5120_256
theorem size_part5632 : part5632.length = 32 := rfl
noncomputable def idx_part5632 := FastIndex.chunk part5632
theorem size_part5664 : part5664.length = 32 := rfl
noncomputable def idx_part5664 := FastIndex.chunk part5664
noncomputable def patches_5632_64 : List Trace.Patch := part5632 ++ part5664
theorem size_patches_5632_64 : patches_5632_64.length = 64 := by simp only [patches_5632_64, List.length_append, size_part5632, size_part5664]
noncomputable def idx_patches_5632_64 := FastIndex.append idx_part5632 idx_part5664 32 size_part5632
theorem size_part5696 : part5696.length = 32 := rfl
noncomputable def idx_part5696 := FastIndex.chunk part5696
theorem size_part5728 : part5728.length = 32 := rfl
noncomputable def idx_part5728 := FastIndex.chunk part5728
noncomputable def patches_5696_64 : List Trace.Patch := part5696 ++ part5728
theorem size_patches_5696_64 : patches_5696_64.length = 64 := by simp only [patches_5696_64, List.length_append, size_part5696, size_part5728]
noncomputable def idx_patches_5696_64 := FastIndex.append idx_part5696 idx_part5728 32 size_part5696
noncomputable def patches_5632_128 : List Trace.Patch := patches_5632_64 ++ patches_5696_64
theorem size_patches_5632_128 : patches_5632_128.length = 128 := by simp only [patches_5632_128, List.length_append, size_patches_5632_64, size_patches_5696_64]
noncomputable def idx_patches_5632_128 := FastIndex.append idx_patches_5632_64 idx_patches_5696_64 64 size_patches_5632_64
theorem size_part5760 : part5760.length = 32 := rfl
noncomputable def idx_part5760 := FastIndex.chunk part5760
theorem size_part5792 : part5792.length = 32 := rfl
noncomputable def idx_part5792 := FastIndex.chunk part5792
noncomputable def patches_5760_64 : List Trace.Patch := part5760 ++ part5792
theorem size_patches_5760_64 : patches_5760_64.length = 64 := by simp only [patches_5760_64, List.length_append, size_part5760, size_part5792]
noncomputable def idx_patches_5760_64 := FastIndex.append idx_part5760 idx_part5792 32 size_part5760
theorem size_part5824 : part5824.length = 32 := rfl
noncomputable def idx_part5824 := FastIndex.chunk part5824
theorem size_part5856 : part5856.length = 32 := rfl
noncomputable def idx_part5856 := FastIndex.chunk part5856
noncomputable def patches_5824_64 : List Trace.Patch := part5824 ++ part5856
theorem size_patches_5824_64 : patches_5824_64.length = 64 := by simp only [patches_5824_64, List.length_append, size_part5824, size_part5856]
noncomputable def idx_patches_5824_64 := FastIndex.append idx_part5824 idx_part5856 32 size_part5824
noncomputable def patches_5760_128 : List Trace.Patch := patches_5760_64 ++ patches_5824_64
theorem size_patches_5760_128 : patches_5760_128.length = 128 := by simp only [patches_5760_128, List.length_append, size_patches_5760_64, size_patches_5824_64]
noncomputable def idx_patches_5760_128 := FastIndex.append idx_patches_5760_64 idx_patches_5824_64 64 size_patches_5760_64
noncomputable def patches_5632_256 : List Trace.Patch := patches_5632_128 ++ patches_5760_128
theorem size_patches_5632_256 : patches_5632_256.length = 256 := by simp only [patches_5632_256, List.length_append, size_patches_5632_128, size_patches_5760_128]
noncomputable def idx_patches_5632_256 := FastIndex.append idx_patches_5632_128 idx_patches_5760_128 128 size_patches_5632_128
theorem size_part5888 : part5888.length = 32 := rfl
noncomputable def idx_part5888 := FastIndex.chunk part5888
theorem size_part5920 : part5920.length = 32 := rfl
noncomputable def idx_part5920 := FastIndex.chunk part5920
noncomputable def patches_5888_64 : List Trace.Patch := part5888 ++ part5920
theorem size_patches_5888_64 : patches_5888_64.length = 64 := by simp only [patches_5888_64, List.length_append, size_part5888, size_part5920]
noncomputable def idx_patches_5888_64 := FastIndex.append idx_part5888 idx_part5920 32 size_part5888
theorem size_part5952 : part5952.length = 32 := rfl
noncomputable def idx_part5952 := FastIndex.chunk part5952
theorem size_part5984 : part5984.length = 32 := rfl
noncomputable def idx_part5984 := FastIndex.chunk part5984
noncomputable def patches_5952_64 : List Trace.Patch := part5952 ++ part5984
theorem size_patches_5952_64 : patches_5952_64.length = 64 := by simp only [patches_5952_64, List.length_append, size_part5952, size_part5984]
noncomputable def idx_patches_5952_64 := FastIndex.append idx_part5952 idx_part5984 32 size_part5952
noncomputable def patches_5888_128 : List Trace.Patch := patches_5888_64 ++ patches_5952_64
theorem size_patches_5888_128 : patches_5888_128.length = 128 := by simp only [patches_5888_128, List.length_append, size_patches_5888_64, size_patches_5952_64]
noncomputable def idx_patches_5888_128 := FastIndex.append idx_patches_5888_64 idx_patches_5952_64 64 size_patches_5888_64
theorem size_part6016 : part6016.length = 32 := rfl
noncomputable def idx_part6016 := FastIndex.chunk part6016
theorem size_part6048 : part6048.length = 32 := rfl
noncomputable def idx_part6048 := FastIndex.chunk part6048
noncomputable def patches_6016_64 : List Trace.Patch := part6016 ++ part6048
theorem size_patches_6016_64 : patches_6016_64.length = 64 := by simp only [patches_6016_64, List.length_append, size_part6016, size_part6048]
noncomputable def idx_patches_6016_64 := FastIndex.append idx_part6016 idx_part6048 32 size_part6016
theorem size_part6080 : part6080.length = 32 := rfl
noncomputable def idx_part6080 := FastIndex.chunk part6080
theorem size_part6112 : part6112.length = 32 := rfl
noncomputable def idx_part6112 := FastIndex.chunk part6112
noncomputable def patches_6080_64 : List Trace.Patch := part6080 ++ part6112
theorem size_patches_6080_64 : patches_6080_64.length = 64 := by simp only [patches_6080_64, List.length_append, size_part6080, size_part6112]
noncomputable def idx_patches_6080_64 := FastIndex.append idx_part6080 idx_part6112 32 size_part6080
noncomputable def patches_6016_128 : List Trace.Patch := patches_6016_64 ++ patches_6080_64
theorem size_patches_6016_128 : patches_6016_128.length = 128 := by simp only [patches_6016_128, List.length_append, size_patches_6016_64, size_patches_6080_64]
noncomputable def idx_patches_6016_128 := FastIndex.append idx_patches_6016_64 idx_patches_6080_64 64 size_patches_6016_64
noncomputable def patches_5888_256 : List Trace.Patch := patches_5888_128 ++ patches_6016_128
theorem size_patches_5888_256 : patches_5888_256.length = 256 := by simp only [patches_5888_256, List.length_append, size_patches_5888_128, size_patches_6016_128]
noncomputable def idx_patches_5888_256 := FastIndex.append idx_patches_5888_128 idx_patches_6016_128 128 size_patches_5888_128
noncomputable def patches_5632_512 : List Trace.Patch := patches_5632_256 ++ patches_5888_256
theorem size_patches_5632_512 : patches_5632_512.length = 512 := by simp only [patches_5632_512, List.length_append, size_patches_5632_256, size_patches_5888_256]
noncomputable def idx_patches_5632_512 := FastIndex.append idx_patches_5632_256 idx_patches_5888_256 256 size_patches_5632_256
noncomputable def patches_5120_1024 : List Trace.Patch := patches_5120_512 ++ patches_5632_512
theorem size_patches_5120_1024 : patches_5120_1024.length = 1024 := by simp only [patches_5120_1024, List.length_append, size_patches_5120_512, size_patches_5632_512]
noncomputable def idx_patches_5120_1024 := FastIndex.append idx_patches_5120_512 idx_patches_5632_512 512 size_patches_5120_512
noncomputable def patches_4096_2048 : List Trace.Patch := patches_4096_1024 ++ patches_5120_1024
theorem size_patches_4096_2048 : patches_4096_2048.length = 2048 := by simp only [patches_4096_2048, List.length_append, size_patches_4096_1024, size_patches_5120_1024]
noncomputable def idx_patches_4096_2048 := FastIndex.append idx_patches_4096_1024 idx_patches_5120_1024 1024 size_patches_4096_1024
theorem size_part6144 : part6144.length = 32 := rfl
noncomputable def idx_part6144 := FastIndex.chunk part6144
theorem size_part6176 : part6176.length = 32 := rfl
noncomputable def idx_part6176 := FastIndex.chunk part6176
noncomputable def patches_6144_64 : List Trace.Patch := part6144 ++ part6176
theorem size_patches_6144_64 : patches_6144_64.length = 64 := by simp only [patches_6144_64, List.length_append, size_part6144, size_part6176]
noncomputable def idx_patches_6144_64 := FastIndex.append idx_part6144 idx_part6176 32 size_part6144
theorem size_part6208 : part6208.length = 32 := rfl
noncomputable def idx_part6208 := FastIndex.chunk part6208
theorem size_part6240 : part6240.length = 32 := rfl
noncomputable def idx_part6240 := FastIndex.chunk part6240
noncomputable def patches_6208_64 : List Trace.Patch := part6208 ++ part6240
theorem size_patches_6208_64 : patches_6208_64.length = 64 := by simp only [patches_6208_64, List.length_append, size_part6208, size_part6240]
noncomputable def idx_patches_6208_64 := FastIndex.append idx_part6208 idx_part6240 32 size_part6208
noncomputable def patches_6144_128 : List Trace.Patch := patches_6144_64 ++ patches_6208_64
theorem size_patches_6144_128 : patches_6144_128.length = 128 := by simp only [patches_6144_128, List.length_append, size_patches_6144_64, size_patches_6208_64]
noncomputable def idx_patches_6144_128 := FastIndex.append idx_patches_6144_64 idx_patches_6208_64 64 size_patches_6144_64
theorem size_part6272 : part6272.length = 32 := rfl
noncomputable def idx_part6272 := FastIndex.chunk part6272
theorem size_part6304 : part6304.length = 32 := rfl
noncomputable def idx_part6304 := FastIndex.chunk part6304
noncomputable def patches_6272_64 : List Trace.Patch := part6272 ++ part6304
theorem size_patches_6272_64 : patches_6272_64.length = 64 := by simp only [patches_6272_64, List.length_append, size_part6272, size_part6304]
noncomputable def idx_patches_6272_64 := FastIndex.append idx_part6272 idx_part6304 32 size_part6272
theorem size_part6336 : part6336.length = 32 := rfl
noncomputable def idx_part6336 := FastIndex.chunk part6336
theorem size_part6368 : part6368.length = 32 := rfl
noncomputable def idx_part6368 := FastIndex.chunk part6368
noncomputable def patches_6336_64 : List Trace.Patch := part6336 ++ part6368
theorem size_patches_6336_64 : patches_6336_64.length = 64 := by simp only [patches_6336_64, List.length_append, size_part6336, size_part6368]
noncomputable def idx_patches_6336_64 := FastIndex.append idx_part6336 idx_part6368 32 size_part6336
noncomputable def patches_6272_128 : List Trace.Patch := patches_6272_64 ++ patches_6336_64
theorem size_patches_6272_128 : patches_6272_128.length = 128 := by simp only [patches_6272_128, List.length_append, size_patches_6272_64, size_patches_6336_64]
noncomputable def idx_patches_6272_128 := FastIndex.append idx_patches_6272_64 idx_patches_6336_64 64 size_patches_6272_64
noncomputable def patches_6144_256 : List Trace.Patch := patches_6144_128 ++ patches_6272_128
theorem size_patches_6144_256 : patches_6144_256.length = 256 := by simp only [patches_6144_256, List.length_append, size_patches_6144_128, size_patches_6272_128]
noncomputable def idx_patches_6144_256 := FastIndex.append idx_patches_6144_128 idx_patches_6272_128 128 size_patches_6144_128
theorem size_part6400 : part6400.length = 32 := rfl
noncomputable def idx_part6400 := FastIndex.chunk part6400
theorem size_part6432 : part6432.length = 32 := rfl
noncomputable def idx_part6432 := FastIndex.chunk part6432
noncomputable def patches_6400_64 : List Trace.Patch := part6400 ++ part6432
theorem size_patches_6400_64 : patches_6400_64.length = 64 := by simp only [patches_6400_64, List.length_append, size_part6400, size_part6432]
noncomputable def idx_patches_6400_64 := FastIndex.append idx_part6400 idx_part6432 32 size_part6400
theorem size_part6464 : part6464.length = 32 := rfl
noncomputable def idx_part6464 := FastIndex.chunk part6464
theorem size_part6496 : part6496.length = 32 := rfl
noncomputable def idx_part6496 := FastIndex.chunk part6496
noncomputable def patches_6464_64 : List Trace.Patch := part6464 ++ part6496
theorem size_patches_6464_64 : patches_6464_64.length = 64 := by simp only [patches_6464_64, List.length_append, size_part6464, size_part6496]
noncomputable def idx_patches_6464_64 := FastIndex.append idx_part6464 idx_part6496 32 size_part6464
noncomputable def patches_6400_128 : List Trace.Patch := patches_6400_64 ++ patches_6464_64
theorem size_patches_6400_128 : patches_6400_128.length = 128 := by simp only [patches_6400_128, List.length_append, size_patches_6400_64, size_patches_6464_64]
noncomputable def idx_patches_6400_128 := FastIndex.append idx_patches_6400_64 idx_patches_6464_64 64 size_patches_6400_64
theorem size_part6528 : part6528.length = 32 := rfl
noncomputable def idx_part6528 := FastIndex.chunk part6528
theorem size_part6560 : part6560.length = 32 := rfl
noncomputable def idx_part6560 := FastIndex.chunk part6560
noncomputable def patches_6528_64 : List Trace.Patch := part6528 ++ part6560
theorem size_patches_6528_64 : patches_6528_64.length = 64 := by simp only [patches_6528_64, List.length_append, size_part6528, size_part6560]
noncomputable def idx_patches_6528_64 := FastIndex.append idx_part6528 idx_part6560 32 size_part6528
theorem size_part6592 : part6592.length = 32 := rfl
noncomputable def idx_part6592 := FastIndex.chunk part6592
theorem size_part6624 : part6624.length = 32 := rfl
noncomputable def idx_part6624 := FastIndex.chunk part6624
noncomputable def patches_6592_64 : List Trace.Patch := part6592 ++ part6624
theorem size_patches_6592_64 : patches_6592_64.length = 64 := by simp only [patches_6592_64, List.length_append, size_part6592, size_part6624]
noncomputable def idx_patches_6592_64 := FastIndex.append idx_part6592 idx_part6624 32 size_part6592
noncomputable def patches_6528_128 : List Trace.Patch := patches_6528_64 ++ patches_6592_64
theorem size_patches_6528_128 : patches_6528_128.length = 128 := by simp only [patches_6528_128, List.length_append, size_patches_6528_64, size_patches_6592_64]
noncomputable def idx_patches_6528_128 := FastIndex.append idx_patches_6528_64 idx_patches_6592_64 64 size_patches_6528_64
noncomputable def patches_6400_256 : List Trace.Patch := patches_6400_128 ++ patches_6528_128
theorem size_patches_6400_256 : patches_6400_256.length = 256 := by simp only [patches_6400_256, List.length_append, size_patches_6400_128, size_patches_6528_128]
noncomputable def idx_patches_6400_256 := FastIndex.append idx_patches_6400_128 idx_patches_6528_128 128 size_patches_6400_128
noncomputable def patches_6144_512 : List Trace.Patch := patches_6144_256 ++ patches_6400_256
theorem size_patches_6144_512 : patches_6144_512.length = 512 := by simp only [patches_6144_512, List.length_append, size_patches_6144_256, size_patches_6400_256]
noncomputable def idx_patches_6144_512 := FastIndex.append idx_patches_6144_256 idx_patches_6400_256 256 size_patches_6144_256
theorem size_part6656 : part6656.length = 32 := rfl
noncomputable def idx_part6656 := FastIndex.chunk part6656
theorem size_part6688 : part6688.length = 32 := rfl
noncomputable def idx_part6688 := FastIndex.chunk part6688
noncomputable def patches_6656_64 : List Trace.Patch := part6656 ++ part6688
theorem size_patches_6656_64 : patches_6656_64.length = 64 := by simp only [patches_6656_64, List.length_append, size_part6656, size_part6688]
noncomputable def idx_patches_6656_64 := FastIndex.append idx_part6656 idx_part6688 32 size_part6656
theorem size_part6720 : part6720.length = 32 := rfl
noncomputable def idx_part6720 := FastIndex.chunk part6720
theorem size_part6752 : part6752.length = 32 := rfl
noncomputable def idx_part6752 := FastIndex.chunk part6752
noncomputable def patches_6720_64 : List Trace.Patch := part6720 ++ part6752
theorem size_patches_6720_64 : patches_6720_64.length = 64 := by simp only [patches_6720_64, List.length_append, size_part6720, size_part6752]
noncomputable def idx_patches_6720_64 := FastIndex.append idx_part6720 idx_part6752 32 size_part6720
noncomputable def patches_6656_128 : List Trace.Patch := patches_6656_64 ++ patches_6720_64
theorem size_patches_6656_128 : patches_6656_128.length = 128 := by simp only [patches_6656_128, List.length_append, size_patches_6656_64, size_patches_6720_64]
noncomputable def idx_patches_6656_128 := FastIndex.append idx_patches_6656_64 idx_patches_6720_64 64 size_patches_6656_64
theorem size_part6784 : part6784.length = 32 := rfl
noncomputable def idx_part6784 := FastIndex.chunk part6784
theorem size_part6816 : part6816.length = 32 := rfl
noncomputable def idx_part6816 := FastIndex.chunk part6816
noncomputable def patches_6784_64 : List Trace.Patch := part6784 ++ part6816
theorem size_patches_6784_64 : patches_6784_64.length = 64 := by simp only [patches_6784_64, List.length_append, size_part6784, size_part6816]
noncomputable def idx_patches_6784_64 := FastIndex.append idx_part6784 idx_part6816 32 size_part6784
theorem size_part6848 : part6848.length = 32 := rfl
noncomputable def idx_part6848 := FastIndex.chunk part6848
theorem size_part6880 : part6880.length = 32 := rfl
noncomputable def idx_part6880 := FastIndex.chunk part6880
noncomputable def patches_6848_64 : List Trace.Patch := part6848 ++ part6880
theorem size_patches_6848_64 : patches_6848_64.length = 64 := by simp only [patches_6848_64, List.length_append, size_part6848, size_part6880]
noncomputable def idx_patches_6848_64 := FastIndex.append idx_part6848 idx_part6880 32 size_part6848
noncomputable def patches_6784_128 : List Trace.Patch := patches_6784_64 ++ patches_6848_64
theorem size_patches_6784_128 : patches_6784_128.length = 128 := by simp only [patches_6784_128, List.length_append, size_patches_6784_64, size_patches_6848_64]
noncomputable def idx_patches_6784_128 := FastIndex.append idx_patches_6784_64 idx_patches_6848_64 64 size_patches_6784_64
noncomputable def patches_6656_256 : List Trace.Patch := patches_6656_128 ++ patches_6784_128
theorem size_patches_6656_256 : patches_6656_256.length = 256 := by simp only [patches_6656_256, List.length_append, size_patches_6656_128, size_patches_6784_128]
noncomputable def idx_patches_6656_256 := FastIndex.append idx_patches_6656_128 idx_patches_6784_128 128 size_patches_6656_128
theorem size_part6912 : part6912.length = 32 := rfl
noncomputable def idx_part6912 := FastIndex.chunk part6912
theorem size_part6944 : part6944.length = 32 := rfl
noncomputable def idx_part6944 := FastIndex.chunk part6944
noncomputable def patches_6912_64 : List Trace.Patch := part6912 ++ part6944
theorem size_patches_6912_64 : patches_6912_64.length = 64 := by simp only [patches_6912_64, List.length_append, size_part6912, size_part6944]
noncomputable def idx_patches_6912_64 := FastIndex.append idx_part6912 idx_part6944 32 size_part6912
theorem size_part6976 : part6976.length = 32 := rfl
noncomputable def idx_part6976 := FastIndex.chunk part6976
theorem size_part7008 : part7008.length = 32 := rfl
noncomputable def idx_part7008 := FastIndex.chunk part7008
noncomputable def patches_6976_64 : List Trace.Patch := part6976 ++ part7008
theorem size_patches_6976_64 : patches_6976_64.length = 64 := by simp only [patches_6976_64, List.length_append, size_part6976, size_part7008]
noncomputable def idx_patches_6976_64 := FastIndex.append idx_part6976 idx_part7008 32 size_part6976
noncomputable def patches_6912_128 : List Trace.Patch := patches_6912_64 ++ patches_6976_64
theorem size_patches_6912_128 : patches_6912_128.length = 128 := by simp only [patches_6912_128, List.length_append, size_patches_6912_64, size_patches_6976_64]
noncomputable def idx_patches_6912_128 := FastIndex.append idx_patches_6912_64 idx_patches_6976_64 64 size_patches_6912_64
theorem size_part7040 : part7040.length = 32 := rfl
noncomputable def idx_part7040 := FastIndex.chunk part7040
theorem size_part7072 : part7072.length = 32 := rfl
noncomputable def idx_part7072 := FastIndex.chunk part7072
noncomputable def patches_7040_64 : List Trace.Patch := part7040 ++ part7072
theorem size_patches_7040_64 : patches_7040_64.length = 64 := by simp only [patches_7040_64, List.length_append, size_part7040, size_part7072]
noncomputable def idx_patches_7040_64 := FastIndex.append idx_part7040 idx_part7072 32 size_part7040
theorem size_part7104 : part7104.length = 32 := rfl
noncomputable def idx_part7104 := FastIndex.chunk part7104
theorem size_part7136 : part7136.length = 32 := rfl
noncomputable def idx_part7136 := FastIndex.chunk part7136
noncomputable def patches_7104_64 : List Trace.Patch := part7104 ++ part7136
theorem size_patches_7104_64 : patches_7104_64.length = 64 := by simp only [patches_7104_64, List.length_append, size_part7104, size_part7136]
noncomputable def idx_patches_7104_64 := FastIndex.append idx_part7104 idx_part7136 32 size_part7104
noncomputable def patches_7040_128 : List Trace.Patch := patches_7040_64 ++ patches_7104_64
theorem size_patches_7040_128 : patches_7040_128.length = 128 := by simp only [patches_7040_128, List.length_append, size_patches_7040_64, size_patches_7104_64]
noncomputable def idx_patches_7040_128 := FastIndex.append idx_patches_7040_64 idx_patches_7104_64 64 size_patches_7040_64
noncomputable def patches_6912_256 : List Trace.Patch := patches_6912_128 ++ patches_7040_128
theorem size_patches_6912_256 : patches_6912_256.length = 256 := by simp only [patches_6912_256, List.length_append, size_patches_6912_128, size_patches_7040_128]
noncomputable def idx_patches_6912_256 := FastIndex.append idx_patches_6912_128 idx_patches_7040_128 128 size_patches_6912_128
noncomputable def patches_6656_512 : List Trace.Patch := patches_6656_256 ++ patches_6912_256
theorem size_patches_6656_512 : patches_6656_512.length = 512 := by simp only [patches_6656_512, List.length_append, size_patches_6656_256, size_patches_6912_256]
noncomputable def idx_patches_6656_512 := FastIndex.append idx_patches_6656_256 idx_patches_6912_256 256 size_patches_6656_256
noncomputable def patches_6144_1024 : List Trace.Patch := patches_6144_512 ++ patches_6656_512
theorem size_patches_6144_1024 : patches_6144_1024.length = 1024 := by simp only [patches_6144_1024, List.length_append, size_patches_6144_512, size_patches_6656_512]
noncomputable def idx_patches_6144_1024 := FastIndex.append idx_patches_6144_512 idx_patches_6656_512 512 size_patches_6144_512
theorem size_part7168 : part7168.length = 32 := rfl
noncomputable def idx_part7168 := FastIndex.chunk part7168
theorem size_part7200 : part7200.length = 32 := rfl
noncomputable def idx_part7200 := FastIndex.chunk part7200
noncomputable def patches_7168_64 : List Trace.Patch := part7168 ++ part7200
theorem size_patches_7168_64 : patches_7168_64.length = 64 := by simp only [patches_7168_64, List.length_append, size_part7168, size_part7200]
noncomputable def idx_patches_7168_64 := FastIndex.append idx_part7168 idx_part7200 32 size_part7168
theorem size_part7232 : part7232.length = 32 := rfl
noncomputable def idx_part7232 := FastIndex.chunk part7232
theorem size_part7264 : part7264.length = 32 := rfl
noncomputable def idx_part7264 := FastIndex.chunk part7264
noncomputable def patches_7232_64 : List Trace.Patch := part7232 ++ part7264
theorem size_patches_7232_64 : patches_7232_64.length = 64 := by simp only [patches_7232_64, List.length_append, size_part7232, size_part7264]
noncomputable def idx_patches_7232_64 := FastIndex.append idx_part7232 idx_part7264 32 size_part7232
noncomputable def patches_7168_128 : List Trace.Patch := patches_7168_64 ++ patches_7232_64
theorem size_patches_7168_128 : patches_7168_128.length = 128 := by simp only [patches_7168_128, List.length_append, size_patches_7168_64, size_patches_7232_64]
noncomputable def idx_patches_7168_128 := FastIndex.append idx_patches_7168_64 idx_patches_7232_64 64 size_patches_7168_64
theorem size_part7296 : part7296.length = 32 := rfl
noncomputable def idx_part7296 := FastIndex.chunk part7296
theorem size_part7328 : part7328.length = 32 := rfl
noncomputable def idx_part7328 := FastIndex.chunk part7328
noncomputable def patches_7296_64 : List Trace.Patch := part7296 ++ part7328
theorem size_patches_7296_64 : patches_7296_64.length = 64 := by simp only [patches_7296_64, List.length_append, size_part7296, size_part7328]
noncomputable def idx_patches_7296_64 := FastIndex.append idx_part7296 idx_part7328 32 size_part7296
theorem size_part7360 : part7360.length = 32 := rfl
noncomputable def idx_part7360 := FastIndex.chunk part7360
theorem size_part7392 : part7392.length = 32 := rfl
noncomputable def idx_part7392 := FastIndex.chunk part7392
noncomputable def patches_7360_64 : List Trace.Patch := part7360 ++ part7392
theorem size_patches_7360_64 : patches_7360_64.length = 64 := by simp only [patches_7360_64, List.length_append, size_part7360, size_part7392]
noncomputable def idx_patches_7360_64 := FastIndex.append idx_part7360 idx_part7392 32 size_part7360
noncomputable def patches_7296_128 : List Trace.Patch := patches_7296_64 ++ patches_7360_64
theorem size_patches_7296_128 : patches_7296_128.length = 128 := by simp only [patches_7296_128, List.length_append, size_patches_7296_64, size_patches_7360_64]
noncomputable def idx_patches_7296_128 := FastIndex.append idx_patches_7296_64 idx_patches_7360_64 64 size_patches_7296_64
noncomputable def patches_7168_256 : List Trace.Patch := patches_7168_128 ++ patches_7296_128
theorem size_patches_7168_256 : patches_7168_256.length = 256 := by simp only [patches_7168_256, List.length_append, size_patches_7168_128, size_patches_7296_128]
noncomputable def idx_patches_7168_256 := FastIndex.append idx_patches_7168_128 idx_patches_7296_128 128 size_patches_7168_128
theorem size_part7424 : part7424.length = 32 := rfl
noncomputable def idx_part7424 := FastIndex.chunk part7424
theorem size_part7456 : part7456.length = 32 := rfl
noncomputable def idx_part7456 := FastIndex.chunk part7456
noncomputable def patches_7424_64 : List Trace.Patch := part7424 ++ part7456
theorem size_patches_7424_64 : patches_7424_64.length = 64 := by simp only [patches_7424_64, List.length_append, size_part7424, size_part7456]
noncomputable def idx_patches_7424_64 := FastIndex.append idx_part7424 idx_part7456 32 size_part7424
theorem size_part7488 : part7488.length = 32 := rfl
noncomputable def idx_part7488 := FastIndex.chunk part7488
theorem size_part7520 : part7520.length = 32 := rfl
noncomputable def idx_part7520 := FastIndex.chunk part7520
noncomputable def patches_7488_64 : List Trace.Patch := part7488 ++ part7520
theorem size_patches_7488_64 : patches_7488_64.length = 64 := by simp only [patches_7488_64, List.length_append, size_part7488, size_part7520]
noncomputable def idx_patches_7488_64 := FastIndex.append idx_part7488 idx_part7520 32 size_part7488
noncomputable def patches_7424_128 : List Trace.Patch := patches_7424_64 ++ patches_7488_64
theorem size_patches_7424_128 : patches_7424_128.length = 128 := by simp only [patches_7424_128, List.length_append, size_patches_7424_64, size_patches_7488_64]
noncomputable def idx_patches_7424_128 := FastIndex.append idx_patches_7424_64 idx_patches_7488_64 64 size_patches_7424_64
theorem size_part7552 : part7552.length = 32 := rfl
noncomputable def idx_part7552 := FastIndex.chunk part7552
theorem size_part7584 : part7584.length = 32 := rfl
noncomputable def idx_part7584 := FastIndex.chunk part7584
noncomputable def patches_7552_64 : List Trace.Patch := part7552 ++ part7584
theorem size_patches_7552_64 : patches_7552_64.length = 64 := by simp only [patches_7552_64, List.length_append, size_part7552, size_part7584]
noncomputable def idx_patches_7552_64 := FastIndex.append idx_part7552 idx_part7584 32 size_part7552
theorem size_part7616 : part7616.length = 32 := rfl
noncomputable def idx_part7616 := FastIndex.chunk part7616
theorem size_part7648 : part7648.length = 32 := rfl
noncomputable def idx_part7648 := FastIndex.chunk part7648
noncomputable def patches_7616_64 : List Trace.Patch := part7616 ++ part7648
theorem size_patches_7616_64 : patches_7616_64.length = 64 := by simp only [patches_7616_64, List.length_append, size_part7616, size_part7648]
noncomputable def idx_patches_7616_64 := FastIndex.append idx_part7616 idx_part7648 32 size_part7616
noncomputable def patches_7552_128 : List Trace.Patch := patches_7552_64 ++ patches_7616_64
theorem size_patches_7552_128 : patches_7552_128.length = 128 := by simp only [patches_7552_128, List.length_append, size_patches_7552_64, size_patches_7616_64]
noncomputable def idx_patches_7552_128 := FastIndex.append idx_patches_7552_64 idx_patches_7616_64 64 size_patches_7552_64
noncomputable def patches_7424_256 : List Trace.Patch := patches_7424_128 ++ patches_7552_128
theorem size_patches_7424_256 : patches_7424_256.length = 256 := by simp only [patches_7424_256, List.length_append, size_patches_7424_128, size_patches_7552_128]
noncomputable def idx_patches_7424_256 := FastIndex.append idx_patches_7424_128 idx_patches_7552_128 128 size_patches_7424_128
noncomputable def patches_7168_512 : List Trace.Patch := patches_7168_256 ++ patches_7424_256
theorem size_patches_7168_512 : patches_7168_512.length = 512 := by simp only [patches_7168_512, List.length_append, size_patches_7168_256, size_patches_7424_256]
noncomputable def idx_patches_7168_512 := FastIndex.append idx_patches_7168_256 idx_patches_7424_256 256 size_patches_7168_256
theorem size_part7680 : part7680.length = 32 := rfl
noncomputable def idx_part7680 := FastIndex.chunk part7680
theorem size_part7712 : part7712.length = 32 := rfl
noncomputable def idx_part7712 := FastIndex.chunk part7712
noncomputable def patches_7680_64 : List Trace.Patch := part7680 ++ part7712
theorem size_patches_7680_64 : patches_7680_64.length = 64 := by simp only [patches_7680_64, List.length_append, size_part7680, size_part7712]
noncomputable def idx_patches_7680_64 := FastIndex.append idx_part7680 idx_part7712 32 size_part7680
theorem size_part7744 : part7744.length = 32 := rfl
noncomputable def idx_part7744 := FastIndex.chunk part7744
theorem size_part7776 : part7776.length = 32 := rfl
noncomputable def idx_part7776 := FastIndex.chunk part7776
noncomputable def patches_7744_64 : List Trace.Patch := part7744 ++ part7776
theorem size_patches_7744_64 : patches_7744_64.length = 64 := by simp only [patches_7744_64, List.length_append, size_part7744, size_part7776]
noncomputable def idx_patches_7744_64 := FastIndex.append idx_part7744 idx_part7776 32 size_part7744
noncomputable def patches_7680_128 : List Trace.Patch := patches_7680_64 ++ patches_7744_64
theorem size_patches_7680_128 : patches_7680_128.length = 128 := by simp only [patches_7680_128, List.length_append, size_patches_7680_64, size_patches_7744_64]
noncomputable def idx_patches_7680_128 := FastIndex.append idx_patches_7680_64 idx_patches_7744_64 64 size_patches_7680_64
theorem size_part7808 : part7808.length = 32 := rfl
noncomputable def idx_part7808 := FastIndex.chunk part7808
theorem size_part7840 : part7840.length = 32 := rfl
noncomputable def idx_part7840 := FastIndex.chunk part7840
noncomputable def patches_7808_64 : List Trace.Patch := part7808 ++ part7840
theorem size_patches_7808_64 : patches_7808_64.length = 64 := by simp only [patches_7808_64, List.length_append, size_part7808, size_part7840]
noncomputable def idx_patches_7808_64 := FastIndex.append idx_part7808 idx_part7840 32 size_part7808
theorem size_part7872 : part7872.length = 32 := rfl
noncomputable def idx_part7872 := FastIndex.chunk part7872
theorem size_part7904 : part7904.length = 32 := rfl
noncomputable def idx_part7904 := FastIndex.chunk part7904
noncomputable def patches_7872_64 : List Trace.Patch := part7872 ++ part7904
theorem size_patches_7872_64 : patches_7872_64.length = 64 := by simp only [patches_7872_64, List.length_append, size_part7872, size_part7904]
noncomputable def idx_patches_7872_64 := FastIndex.append idx_part7872 idx_part7904 32 size_part7872
noncomputable def patches_7808_128 : List Trace.Patch := patches_7808_64 ++ patches_7872_64
theorem size_patches_7808_128 : patches_7808_128.length = 128 := by simp only [patches_7808_128, List.length_append, size_patches_7808_64, size_patches_7872_64]
noncomputable def idx_patches_7808_128 := FastIndex.append idx_patches_7808_64 idx_patches_7872_64 64 size_patches_7808_64
noncomputable def patches_7680_256 : List Trace.Patch := patches_7680_128 ++ patches_7808_128
theorem size_patches_7680_256 : patches_7680_256.length = 256 := by simp only [patches_7680_256, List.length_append, size_patches_7680_128, size_patches_7808_128]
noncomputable def idx_patches_7680_256 := FastIndex.append idx_patches_7680_128 idx_patches_7808_128 128 size_patches_7680_128
theorem size_part7936 : part7936.length = 32 := rfl
noncomputable def idx_part7936 := FastIndex.chunk part7936
theorem size_part7968 : part7968.length = 32 := rfl
noncomputable def idx_part7968 := FastIndex.chunk part7968
noncomputable def patches_7936_64 : List Trace.Patch := part7936 ++ part7968
theorem size_patches_7936_64 : patches_7936_64.length = 64 := by simp only [patches_7936_64, List.length_append, size_part7936, size_part7968]
noncomputable def idx_patches_7936_64 := FastIndex.append idx_part7936 idx_part7968 32 size_part7936
theorem size_part8000 : part8000.length = 32 := rfl
noncomputable def idx_part8000 := FastIndex.chunk part8000
theorem size_part8032 : part8032.length = 32 := rfl
noncomputable def idx_part8032 := FastIndex.chunk part8032
noncomputable def patches_8000_64 : List Trace.Patch := part8000 ++ part8032
theorem size_patches_8000_64 : patches_8000_64.length = 64 := by simp only [patches_8000_64, List.length_append, size_part8000, size_part8032]
noncomputable def idx_patches_8000_64 := FastIndex.append idx_part8000 idx_part8032 32 size_part8000
noncomputable def patches_7936_128 : List Trace.Patch := patches_7936_64 ++ patches_8000_64
theorem size_patches_7936_128 : patches_7936_128.length = 128 := by simp only [patches_7936_128, List.length_append, size_patches_7936_64, size_patches_8000_64]
noncomputable def idx_patches_7936_128 := FastIndex.append idx_patches_7936_64 idx_patches_8000_64 64 size_patches_7936_64
theorem size_part8064 : part8064.length = 32 := rfl
noncomputable def idx_part8064 := FastIndex.chunk part8064
theorem size_part8096 : part8096.length = 32 := rfl
noncomputable def idx_part8096 := FastIndex.chunk part8096
noncomputable def patches_8064_64 : List Trace.Patch := part8064 ++ part8096
theorem size_patches_8064_64 : patches_8064_64.length = 64 := by simp only [patches_8064_64, List.length_append, size_part8064, size_part8096]
noncomputable def idx_patches_8064_64 := FastIndex.append idx_part8064 idx_part8096 32 size_part8064
theorem size_part8128 : part8128.length = 32 := rfl
noncomputable def idx_part8128 := FastIndex.chunk part8128
theorem size_part8160 : part8160.length = 32 := rfl
noncomputable def idx_part8160 := FastIndex.chunk part8160
noncomputable def patches_8128_64 : List Trace.Patch := part8128 ++ part8160
theorem size_patches_8128_64 : patches_8128_64.length = 64 := by simp only [patches_8128_64, List.length_append, size_part8128, size_part8160]
noncomputable def idx_patches_8128_64 := FastIndex.append idx_part8128 idx_part8160 32 size_part8128
noncomputable def patches_8064_128 : List Trace.Patch := patches_8064_64 ++ patches_8128_64
theorem size_patches_8064_128 : patches_8064_128.length = 128 := by simp only [patches_8064_128, List.length_append, size_patches_8064_64, size_patches_8128_64]
noncomputable def idx_patches_8064_128 := FastIndex.append idx_patches_8064_64 idx_patches_8128_64 64 size_patches_8064_64
noncomputable def patches_7936_256 : List Trace.Patch := patches_7936_128 ++ patches_8064_128
theorem size_patches_7936_256 : patches_7936_256.length = 256 := by simp only [patches_7936_256, List.length_append, size_patches_7936_128, size_patches_8064_128]
noncomputable def idx_patches_7936_256 := FastIndex.append idx_patches_7936_128 idx_patches_8064_128 128 size_patches_7936_128
noncomputable def patches_7680_512 : List Trace.Patch := patches_7680_256 ++ patches_7936_256
theorem size_patches_7680_512 : patches_7680_512.length = 512 := by simp only [patches_7680_512, List.length_append, size_patches_7680_256, size_patches_7936_256]
noncomputable def idx_patches_7680_512 := FastIndex.append idx_patches_7680_256 idx_patches_7936_256 256 size_patches_7680_256
noncomputable def patches_7168_1024 : List Trace.Patch := patches_7168_512 ++ patches_7680_512
theorem size_patches_7168_1024 : patches_7168_1024.length = 1024 := by simp only [patches_7168_1024, List.length_append, size_patches_7168_512, size_patches_7680_512]
noncomputable def idx_patches_7168_1024 := FastIndex.append idx_patches_7168_512 idx_patches_7680_512 512 size_patches_7168_512
noncomputable def patches_6144_2048 : List Trace.Patch := patches_6144_1024 ++ patches_7168_1024
theorem size_patches_6144_2048 : patches_6144_2048.length = 2048 := by simp only [patches_6144_2048, List.length_append, size_patches_6144_1024, size_patches_7168_1024]
noncomputable def idx_patches_6144_2048 := FastIndex.append idx_patches_6144_1024 idx_patches_7168_1024 1024 size_patches_6144_1024
noncomputable def patches_4096_4096 : List Trace.Patch := patches_4096_2048 ++ patches_6144_2048
theorem size_patches_4096_4096 : patches_4096_4096.length = 4096 := by simp only [patches_4096_4096, List.length_append, size_patches_4096_2048, size_patches_6144_2048]
noncomputable def idx_patches_4096_4096 := FastIndex.append idx_patches_4096_2048 idx_patches_6144_2048 2048 size_patches_4096_2048
noncomputable def patches_0_8192 : List Trace.Patch := patches_0_4096 ++ patches_4096_4096
theorem size_patches_0_8192 : patches_0_8192.length = 8192 := by simp only [patches_0_8192, List.length_append, size_patches_0_4096, size_patches_4096_4096]
noncomputable def idx_patches_0_8192 := FastIndex.append idx_patches_0_4096 idx_patches_4096_4096 4096 size_patches_0_4096
theorem size_part8192 : part8192.length = 8 := rfl
noncomputable def idx_part8192 := FastIndex.chunk part8192
noncomputable def patches_0_8200 : List Trace.Patch := patches_0_8192 ++ part8192
theorem size_patches_0_8200 : patches_0_8200.length = 8200 := by simp only [patches_0_8200, List.length_append, size_patches_0_8192, size_part8192]
noncomputable def idx_patches_0_8200 := FastIndex.append idx_patches_0_8192 idx_part8192 8192 size_patches_0_8192
theorem eq_patches : idx_patches_0_8200.data = patches := rfl
theorem size_spokes0 : spokes0.length = 32 := rfl
noncomputable def idx_spokes0 := FastIndex.chunk spokes0
theorem size_spokes32 : spokes32.length = 32 := rfl
noncomputable def idx_spokes32 := FastIndex.chunk spokes32
noncomputable def schedules_0_64 : List Schedule := spokes0 ++ spokes32
theorem size_schedules_0_64 : schedules_0_64.length = 64 := by simp only [schedules_0_64, List.length_append, size_spokes0, size_spokes32]
noncomputable def idx_schedules_0_64 := FastIndex.append idx_spokes0 idx_spokes32 32 size_spokes0
theorem size_spokes64 : spokes64.length = 32 := rfl
noncomputable def idx_spokes64 := FastIndex.chunk spokes64
theorem size_spokes96 : spokes96.length = 32 := rfl
noncomputable def idx_spokes96 := FastIndex.chunk spokes96
noncomputable def schedules_64_64 : List Schedule := spokes64 ++ spokes96
theorem size_schedules_64_64 : schedules_64_64.length = 64 := by simp only [schedules_64_64, List.length_append, size_spokes64, size_spokes96]
noncomputable def idx_schedules_64_64 := FastIndex.append idx_spokes64 idx_spokes96 32 size_spokes64
noncomputable def schedules_0_128 : List Schedule := schedules_0_64 ++ schedules_64_64
theorem size_schedules_0_128 : schedules_0_128.length = 128 := by simp only [schedules_0_128, List.length_append, size_schedules_0_64, size_schedules_64_64]
noncomputable def idx_schedules_0_128 := FastIndex.append idx_schedules_0_64 idx_schedules_64_64 64 size_schedules_0_64
theorem size_spokes128 : spokes128.length = 32 := rfl
noncomputable def idx_spokes128 := FastIndex.chunk spokes128
theorem size_spokes160 : spokes160.length = 32 := rfl
noncomputable def idx_spokes160 := FastIndex.chunk spokes160
noncomputable def schedules_128_64 : List Schedule := spokes128 ++ spokes160
theorem size_schedules_128_64 : schedules_128_64.length = 64 := by simp only [schedules_128_64, List.length_append, size_spokes128, size_spokes160]
noncomputable def idx_schedules_128_64 := FastIndex.append idx_spokes128 idx_spokes160 32 size_spokes128
theorem size_spokes192 : spokes192.length = 32 := rfl
noncomputable def idx_spokes192 := FastIndex.chunk spokes192
theorem size_spokes224 : spokes224.length = 32 := rfl
noncomputable def idx_spokes224 := FastIndex.chunk spokes224
noncomputable def schedules_192_64 : List Schedule := spokes192 ++ spokes224
theorem size_schedules_192_64 : schedules_192_64.length = 64 := by simp only [schedules_192_64, List.length_append, size_spokes192, size_spokes224]
noncomputable def idx_schedules_192_64 := FastIndex.append idx_spokes192 idx_spokes224 32 size_spokes192
noncomputable def schedules_128_128 : List Schedule := schedules_128_64 ++ schedules_192_64
theorem size_schedules_128_128 : schedules_128_128.length = 128 := by simp only [schedules_128_128, List.length_append, size_schedules_128_64, size_schedules_192_64]
noncomputable def idx_schedules_128_128 := FastIndex.append idx_schedules_128_64 idx_schedules_192_64 64 size_schedules_128_64
noncomputable def schedules_0_256 : List Schedule := schedules_0_128 ++ schedules_128_128
theorem size_schedules_0_256 : schedules_0_256.length = 256 := by simp only [schedules_0_256, List.length_append, size_schedules_0_128, size_schedules_128_128]
noncomputable def idx_schedules_0_256 := FastIndex.append idx_schedules_0_128 idx_schedules_128_128 128 size_schedules_0_128
theorem size_spokes256 : spokes256.length = 32 := rfl
noncomputable def idx_spokes256 := FastIndex.chunk spokes256
theorem size_spokes288 : spokes288.length = 32 := rfl
noncomputable def idx_spokes288 := FastIndex.chunk spokes288
noncomputable def schedules_256_64 : List Schedule := spokes256 ++ spokes288
theorem size_schedules_256_64 : schedules_256_64.length = 64 := by simp only [schedules_256_64, List.length_append, size_spokes256, size_spokes288]
noncomputable def idx_schedules_256_64 := FastIndex.append idx_spokes256 idx_spokes288 32 size_spokes256
theorem size_spokes320 : spokes320.length = 32 := rfl
noncomputable def idx_spokes320 := FastIndex.chunk spokes320
theorem size_spokes352 : spokes352.length = 32 := rfl
noncomputable def idx_spokes352 := FastIndex.chunk spokes352
noncomputable def schedules_320_64 : List Schedule := spokes320 ++ spokes352
theorem size_schedules_320_64 : schedules_320_64.length = 64 := by simp only [schedules_320_64, List.length_append, size_spokes320, size_spokes352]
noncomputable def idx_schedules_320_64 := FastIndex.append idx_spokes320 idx_spokes352 32 size_spokes320
noncomputable def schedules_256_128 : List Schedule := schedules_256_64 ++ schedules_320_64
theorem size_schedules_256_128 : schedules_256_128.length = 128 := by simp only [schedules_256_128, List.length_append, size_schedules_256_64, size_schedules_320_64]
noncomputable def idx_schedules_256_128 := FastIndex.append idx_schedules_256_64 idx_schedules_320_64 64 size_schedules_256_64
theorem size_spokes384 : spokes384.length = 32 := rfl
noncomputable def idx_spokes384 := FastIndex.chunk spokes384
theorem size_spokes416 : spokes416.length = 32 := rfl
noncomputable def idx_spokes416 := FastIndex.chunk spokes416
noncomputable def schedules_384_64 : List Schedule := spokes384 ++ spokes416
theorem size_schedules_384_64 : schedules_384_64.length = 64 := by simp only [schedules_384_64, List.length_append, size_spokes384, size_spokes416]
noncomputable def idx_schedules_384_64 := FastIndex.append idx_spokes384 idx_spokes416 32 size_spokes384
theorem size_spokes448 : spokes448.length = 32 := rfl
noncomputable def idx_spokes448 := FastIndex.chunk spokes448
theorem size_spokes480 : spokes480.length = 32 := rfl
noncomputable def idx_spokes480 := FastIndex.chunk spokes480
noncomputable def schedules_448_64 : List Schedule := spokes448 ++ spokes480
theorem size_schedules_448_64 : schedules_448_64.length = 64 := by simp only [schedules_448_64, List.length_append, size_spokes448, size_spokes480]
noncomputable def idx_schedules_448_64 := FastIndex.append idx_spokes448 idx_spokes480 32 size_spokes448
noncomputable def schedules_384_128 : List Schedule := schedules_384_64 ++ schedules_448_64
theorem size_schedules_384_128 : schedules_384_128.length = 128 := by simp only [schedules_384_128, List.length_append, size_schedules_384_64, size_schedules_448_64]
noncomputable def idx_schedules_384_128 := FastIndex.append idx_schedules_384_64 idx_schedules_448_64 64 size_schedules_384_64
noncomputable def schedules_256_256 : List Schedule := schedules_256_128 ++ schedules_384_128
theorem size_schedules_256_256 : schedules_256_256.length = 256 := by simp only [schedules_256_256, List.length_append, size_schedules_256_128, size_schedules_384_128]
noncomputable def idx_schedules_256_256 := FastIndex.append idx_schedules_256_128 idx_schedules_384_128 128 size_schedules_256_128
noncomputable def schedules_0_512 : List Schedule := schedules_0_256 ++ schedules_256_256
theorem size_schedules_0_512 : schedules_0_512.length = 512 := by simp only [schedules_0_512, List.length_append, size_schedules_0_256, size_schedules_256_256]
noncomputable def idx_schedules_0_512 := FastIndex.append idx_schedules_0_256 idx_schedules_256_256 256 size_schedules_0_256
theorem size_spokes512 : spokes512.length = 32 := rfl
noncomputable def idx_spokes512 := FastIndex.chunk spokes512
theorem size_spokes544 : spokes544.length = 32 := rfl
noncomputable def idx_spokes544 := FastIndex.chunk spokes544
noncomputable def schedules_512_64 : List Schedule := spokes512 ++ spokes544
theorem size_schedules_512_64 : schedules_512_64.length = 64 := by simp only [schedules_512_64, List.length_append, size_spokes512, size_spokes544]
noncomputable def idx_schedules_512_64 := FastIndex.append idx_spokes512 idx_spokes544 32 size_spokes512
theorem size_spokes576 : spokes576.length = 32 := rfl
noncomputable def idx_spokes576 := FastIndex.chunk spokes576
theorem size_spokes608 : spokes608.length = 32 := rfl
noncomputable def idx_spokes608 := FastIndex.chunk spokes608
noncomputable def schedules_576_64 : List Schedule := spokes576 ++ spokes608
theorem size_schedules_576_64 : schedules_576_64.length = 64 := by simp only [schedules_576_64, List.length_append, size_spokes576, size_spokes608]
noncomputable def idx_schedules_576_64 := FastIndex.append idx_spokes576 idx_spokes608 32 size_spokes576
noncomputable def schedules_512_128 : List Schedule := schedules_512_64 ++ schedules_576_64
theorem size_schedules_512_128 : schedules_512_128.length = 128 := by simp only [schedules_512_128, List.length_append, size_schedules_512_64, size_schedules_576_64]
noncomputable def idx_schedules_512_128 := FastIndex.append idx_schedules_512_64 idx_schedules_576_64 64 size_schedules_512_64
theorem size_spokes640 : spokes640.length = 32 := rfl
noncomputable def idx_spokes640 := FastIndex.chunk spokes640
theorem size_spokes672 : spokes672.length = 32 := rfl
noncomputable def idx_spokes672 := FastIndex.chunk spokes672
noncomputable def schedules_640_64 : List Schedule := spokes640 ++ spokes672
theorem size_schedules_640_64 : schedules_640_64.length = 64 := by simp only [schedules_640_64, List.length_append, size_spokes640, size_spokes672]
noncomputable def idx_schedules_640_64 := FastIndex.append idx_spokes640 idx_spokes672 32 size_spokes640
theorem size_spokes704 : spokes704.length = 32 := rfl
noncomputable def idx_spokes704 := FastIndex.chunk spokes704
theorem size_spokes736 : spokes736.length = 32 := rfl
noncomputable def idx_spokes736 := FastIndex.chunk spokes736
noncomputable def schedules_704_64 : List Schedule := spokes704 ++ spokes736
theorem size_schedules_704_64 : schedules_704_64.length = 64 := by simp only [schedules_704_64, List.length_append, size_spokes704, size_spokes736]
noncomputable def idx_schedules_704_64 := FastIndex.append idx_spokes704 idx_spokes736 32 size_spokes704
noncomputable def schedules_640_128 : List Schedule := schedules_640_64 ++ schedules_704_64
theorem size_schedules_640_128 : schedules_640_128.length = 128 := by simp only [schedules_640_128, List.length_append, size_schedules_640_64, size_schedules_704_64]
noncomputable def idx_schedules_640_128 := FastIndex.append idx_schedules_640_64 idx_schedules_704_64 64 size_schedules_640_64
noncomputable def schedules_512_256 : List Schedule := schedules_512_128 ++ schedules_640_128
theorem size_schedules_512_256 : schedules_512_256.length = 256 := by simp only [schedules_512_256, List.length_append, size_schedules_512_128, size_schedules_640_128]
noncomputable def idx_schedules_512_256 := FastIndex.append idx_schedules_512_128 idx_schedules_640_128 128 size_schedules_512_128
theorem size_spokes768 : spokes768.length = 32 := rfl
noncomputable def idx_spokes768 := FastIndex.chunk spokes768
theorem size_spokes800 : spokes800.length = 32 := rfl
noncomputable def idx_spokes800 := FastIndex.chunk spokes800
noncomputable def schedules_768_64 : List Schedule := spokes768 ++ spokes800
theorem size_schedules_768_64 : schedules_768_64.length = 64 := by simp only [schedules_768_64, List.length_append, size_spokes768, size_spokes800]
noncomputable def idx_schedules_768_64 := FastIndex.append idx_spokes768 idx_spokes800 32 size_spokes768
theorem size_spokes832 : spokes832.length = 32 := rfl
noncomputable def idx_spokes832 := FastIndex.chunk spokes832
theorem size_spokes864 : spokes864.length = 32 := rfl
noncomputable def idx_spokes864 := FastIndex.chunk spokes864
noncomputable def schedules_832_64 : List Schedule := spokes832 ++ spokes864
theorem size_schedules_832_64 : schedules_832_64.length = 64 := by simp only [schedules_832_64, List.length_append, size_spokes832, size_spokes864]
noncomputable def idx_schedules_832_64 := FastIndex.append idx_spokes832 idx_spokes864 32 size_spokes832
noncomputable def schedules_768_128 : List Schedule := schedules_768_64 ++ schedules_832_64
theorem size_schedules_768_128 : schedules_768_128.length = 128 := by simp only [schedules_768_128, List.length_append, size_schedules_768_64, size_schedules_832_64]
noncomputable def idx_schedules_768_128 := FastIndex.append idx_schedules_768_64 idx_schedules_832_64 64 size_schedules_768_64
theorem size_spokes896 : spokes896.length = 32 := rfl
noncomputable def idx_spokes896 := FastIndex.chunk spokes896
theorem size_spokes928 : spokes928.length = 32 := rfl
noncomputable def idx_spokes928 := FastIndex.chunk spokes928
noncomputable def schedules_896_64 : List Schedule := spokes896 ++ spokes928
theorem size_schedules_896_64 : schedules_896_64.length = 64 := by simp only [schedules_896_64, List.length_append, size_spokes896, size_spokes928]
noncomputable def idx_schedules_896_64 := FastIndex.append idx_spokes896 idx_spokes928 32 size_spokes896
theorem size_spokes960 : spokes960.length = 32 := rfl
noncomputable def idx_spokes960 := FastIndex.chunk spokes960
theorem size_spokes992 : spokes992.length = 32 := rfl
noncomputable def idx_spokes992 := FastIndex.chunk spokes992
noncomputable def schedules_960_64 : List Schedule := spokes960 ++ spokes992
theorem size_schedules_960_64 : schedules_960_64.length = 64 := by simp only [schedules_960_64, List.length_append, size_spokes960, size_spokes992]
noncomputable def idx_schedules_960_64 := FastIndex.append idx_spokes960 idx_spokes992 32 size_spokes960
noncomputable def schedules_896_128 : List Schedule := schedules_896_64 ++ schedules_960_64
theorem size_schedules_896_128 : schedules_896_128.length = 128 := by simp only [schedules_896_128, List.length_append, size_schedules_896_64, size_schedules_960_64]
noncomputable def idx_schedules_896_128 := FastIndex.append idx_schedules_896_64 idx_schedules_960_64 64 size_schedules_896_64
noncomputable def schedules_768_256 : List Schedule := schedules_768_128 ++ schedules_896_128
theorem size_schedules_768_256 : schedules_768_256.length = 256 := by simp only [schedules_768_256, List.length_append, size_schedules_768_128, size_schedules_896_128]
noncomputable def idx_schedules_768_256 := FastIndex.append idx_schedules_768_128 idx_schedules_896_128 128 size_schedules_768_128
noncomputable def schedules_512_512 : List Schedule := schedules_512_256 ++ schedules_768_256
theorem size_schedules_512_512 : schedules_512_512.length = 512 := by simp only [schedules_512_512, List.length_append, size_schedules_512_256, size_schedules_768_256]
noncomputable def idx_schedules_512_512 := FastIndex.append idx_schedules_512_256 idx_schedules_768_256 256 size_schedules_512_256
noncomputable def schedules_0_1024 : List Schedule := schedules_0_512 ++ schedules_512_512
theorem size_schedules_0_1024 : schedules_0_1024.length = 1024 := by simp only [schedules_0_1024, List.length_append, size_schedules_0_512, size_schedules_512_512]
noncomputable def idx_schedules_0_1024 := FastIndex.append idx_schedules_0_512 idx_schedules_512_512 512 size_schedules_0_512
theorem size_spokes1024 : spokes1024.length = 32 := rfl
noncomputable def idx_spokes1024 := FastIndex.chunk spokes1024
theorem size_spokes1056 : spokes1056.length = 32 := rfl
noncomputable def idx_spokes1056 := FastIndex.chunk spokes1056
noncomputable def schedules_1024_64 : List Schedule := spokes1024 ++ spokes1056
theorem size_schedules_1024_64 : schedules_1024_64.length = 64 := by simp only [schedules_1024_64, List.length_append, size_spokes1024, size_spokes1056]
noncomputable def idx_schedules_1024_64 := FastIndex.append idx_spokes1024 idx_spokes1056 32 size_spokes1024
theorem size_spokes1088 : spokes1088.length = 32 := rfl
noncomputable def idx_spokes1088 := FastIndex.chunk spokes1088
theorem size_spokes1120 : spokes1120.length = 32 := rfl
noncomputable def idx_spokes1120 := FastIndex.chunk spokes1120
noncomputable def schedules_1088_64 : List Schedule := spokes1088 ++ spokes1120
theorem size_schedules_1088_64 : schedules_1088_64.length = 64 := by simp only [schedules_1088_64, List.length_append, size_spokes1088, size_spokes1120]
noncomputable def idx_schedules_1088_64 := FastIndex.append idx_spokes1088 idx_spokes1120 32 size_spokes1088
noncomputable def schedules_1024_128 : List Schedule := schedules_1024_64 ++ schedules_1088_64
theorem size_schedules_1024_128 : schedules_1024_128.length = 128 := by simp only [schedules_1024_128, List.length_append, size_schedules_1024_64, size_schedules_1088_64]
noncomputable def idx_schedules_1024_128 := FastIndex.append idx_schedules_1024_64 idx_schedules_1088_64 64 size_schedules_1024_64
theorem size_spokes1152 : spokes1152.length = 32 := rfl
noncomputable def idx_spokes1152 := FastIndex.chunk spokes1152
theorem size_spokes1184 : spokes1184.length = 32 := rfl
noncomputable def idx_spokes1184 := FastIndex.chunk spokes1184
noncomputable def schedules_1152_64 : List Schedule := spokes1152 ++ spokes1184
theorem size_schedules_1152_64 : schedules_1152_64.length = 64 := by simp only [schedules_1152_64, List.length_append, size_spokes1152, size_spokes1184]
noncomputable def idx_schedules_1152_64 := FastIndex.append idx_spokes1152 idx_spokes1184 32 size_spokes1152
theorem size_spokes1216 : spokes1216.length = 32 := rfl
noncomputable def idx_spokes1216 := FastIndex.chunk spokes1216
theorem size_spokes1248 : spokes1248.length = 32 := rfl
noncomputable def idx_spokes1248 := FastIndex.chunk spokes1248
noncomputable def schedules_1216_64 : List Schedule := spokes1216 ++ spokes1248
theorem size_schedules_1216_64 : schedules_1216_64.length = 64 := by simp only [schedules_1216_64, List.length_append, size_spokes1216, size_spokes1248]
noncomputable def idx_schedules_1216_64 := FastIndex.append idx_spokes1216 idx_spokes1248 32 size_spokes1216
noncomputable def schedules_1152_128 : List Schedule := schedules_1152_64 ++ schedules_1216_64
theorem size_schedules_1152_128 : schedules_1152_128.length = 128 := by simp only [schedules_1152_128, List.length_append, size_schedules_1152_64, size_schedules_1216_64]
noncomputable def idx_schedules_1152_128 := FastIndex.append idx_schedules_1152_64 idx_schedules_1216_64 64 size_schedules_1152_64
noncomputable def schedules_1024_256 : List Schedule := schedules_1024_128 ++ schedules_1152_128
theorem size_schedules_1024_256 : schedules_1024_256.length = 256 := by simp only [schedules_1024_256, List.length_append, size_schedules_1024_128, size_schedules_1152_128]
noncomputable def idx_schedules_1024_256 := FastIndex.append idx_schedules_1024_128 idx_schedules_1152_128 128 size_schedules_1024_128
theorem size_spokes1280 : spokes1280.length = 32 := rfl
noncomputable def idx_spokes1280 := FastIndex.chunk spokes1280
theorem size_spokes1312 : spokes1312.length = 32 := rfl
noncomputable def idx_spokes1312 := FastIndex.chunk spokes1312
noncomputable def schedules_1280_64 : List Schedule := spokes1280 ++ spokes1312
theorem size_schedules_1280_64 : schedules_1280_64.length = 64 := by simp only [schedules_1280_64, List.length_append, size_spokes1280, size_spokes1312]
noncomputable def idx_schedules_1280_64 := FastIndex.append idx_spokes1280 idx_spokes1312 32 size_spokes1280
theorem size_spokes1344 : spokes1344.length = 32 := rfl
noncomputable def idx_spokes1344 := FastIndex.chunk spokes1344
theorem size_spokes1376 : spokes1376.length = 32 := rfl
noncomputable def idx_spokes1376 := FastIndex.chunk spokes1376
noncomputable def schedules_1344_64 : List Schedule := spokes1344 ++ spokes1376
theorem size_schedules_1344_64 : schedules_1344_64.length = 64 := by simp only [schedules_1344_64, List.length_append, size_spokes1344, size_spokes1376]
noncomputable def idx_schedules_1344_64 := FastIndex.append idx_spokes1344 idx_spokes1376 32 size_spokes1344
noncomputable def schedules_1280_128 : List Schedule := schedules_1280_64 ++ schedules_1344_64
theorem size_schedules_1280_128 : schedules_1280_128.length = 128 := by simp only [schedules_1280_128, List.length_append, size_schedules_1280_64, size_schedules_1344_64]
noncomputable def idx_schedules_1280_128 := FastIndex.append idx_schedules_1280_64 idx_schedules_1344_64 64 size_schedules_1280_64
theorem size_spokes1408 : spokes1408.length = 32 := rfl
noncomputable def idx_spokes1408 := FastIndex.chunk spokes1408
theorem size_spokes1440 : spokes1440.length = 32 := rfl
noncomputable def idx_spokes1440 := FastIndex.chunk spokes1440
noncomputable def schedules_1408_64 : List Schedule := spokes1408 ++ spokes1440
theorem size_schedules_1408_64 : schedules_1408_64.length = 64 := by simp only [schedules_1408_64, List.length_append, size_spokes1408, size_spokes1440]
noncomputable def idx_schedules_1408_64 := FastIndex.append idx_spokes1408 idx_spokes1440 32 size_spokes1408
theorem size_spokes1472 : spokes1472.length = 32 := rfl
noncomputable def idx_spokes1472 := FastIndex.chunk spokes1472
theorem size_spokes1504 : spokes1504.length = 32 := rfl
noncomputable def idx_spokes1504 := FastIndex.chunk spokes1504
noncomputable def schedules_1472_64 : List Schedule := spokes1472 ++ spokes1504
theorem size_schedules_1472_64 : schedules_1472_64.length = 64 := by simp only [schedules_1472_64, List.length_append, size_spokes1472, size_spokes1504]
noncomputable def idx_schedules_1472_64 := FastIndex.append idx_spokes1472 idx_spokes1504 32 size_spokes1472
noncomputable def schedules_1408_128 : List Schedule := schedules_1408_64 ++ schedules_1472_64
theorem size_schedules_1408_128 : schedules_1408_128.length = 128 := by simp only [schedules_1408_128, List.length_append, size_schedules_1408_64, size_schedules_1472_64]
noncomputable def idx_schedules_1408_128 := FastIndex.append idx_schedules_1408_64 idx_schedules_1472_64 64 size_schedules_1408_64
noncomputable def schedules_1280_256 : List Schedule := schedules_1280_128 ++ schedules_1408_128
theorem size_schedules_1280_256 : schedules_1280_256.length = 256 := by simp only [schedules_1280_256, List.length_append, size_schedules_1280_128, size_schedules_1408_128]
noncomputable def idx_schedules_1280_256 := FastIndex.append idx_schedules_1280_128 idx_schedules_1408_128 128 size_schedules_1280_128
noncomputable def schedules_1024_512 : List Schedule := schedules_1024_256 ++ schedules_1280_256
theorem size_schedules_1024_512 : schedules_1024_512.length = 512 := by simp only [schedules_1024_512, List.length_append, size_schedules_1024_256, size_schedules_1280_256]
noncomputable def idx_schedules_1024_512 := FastIndex.append idx_schedules_1024_256 idx_schedules_1280_256 256 size_schedules_1024_256
theorem size_spokes1536 : spokes1536.length = 32 := rfl
noncomputable def idx_spokes1536 := FastIndex.chunk spokes1536
theorem size_spokes1568 : spokes1568.length = 32 := rfl
noncomputable def idx_spokes1568 := FastIndex.chunk spokes1568
noncomputable def schedules_1536_64 : List Schedule := spokes1536 ++ spokes1568
theorem size_schedules_1536_64 : schedules_1536_64.length = 64 := by simp only [schedules_1536_64, List.length_append, size_spokes1536, size_spokes1568]
noncomputable def idx_schedules_1536_64 := FastIndex.append idx_spokes1536 idx_spokes1568 32 size_spokes1536
theorem size_spokes1600 : spokes1600.length = 32 := rfl
noncomputable def idx_spokes1600 := FastIndex.chunk spokes1600
theorem size_spokes1632 : spokes1632.length = 32 := rfl
noncomputable def idx_spokes1632 := FastIndex.chunk spokes1632
noncomputable def schedules_1600_64 : List Schedule := spokes1600 ++ spokes1632
theorem size_schedules_1600_64 : schedules_1600_64.length = 64 := by simp only [schedules_1600_64, List.length_append, size_spokes1600, size_spokes1632]
noncomputable def idx_schedules_1600_64 := FastIndex.append idx_spokes1600 idx_spokes1632 32 size_spokes1600
noncomputable def schedules_1536_128 : List Schedule := schedules_1536_64 ++ schedules_1600_64
theorem size_schedules_1536_128 : schedules_1536_128.length = 128 := by simp only [schedules_1536_128, List.length_append, size_schedules_1536_64, size_schedules_1600_64]
noncomputable def idx_schedules_1536_128 := FastIndex.append idx_schedules_1536_64 idx_schedules_1600_64 64 size_schedules_1536_64
theorem size_spokes1664 : spokes1664.length = 32 := rfl
noncomputable def idx_spokes1664 := FastIndex.chunk spokes1664
theorem size_spokes1696 : spokes1696.length = 32 := rfl
noncomputable def idx_spokes1696 := FastIndex.chunk spokes1696
noncomputable def schedules_1664_64 : List Schedule := spokes1664 ++ spokes1696
theorem size_schedules_1664_64 : schedules_1664_64.length = 64 := by simp only [schedules_1664_64, List.length_append, size_spokes1664, size_spokes1696]
noncomputable def idx_schedules_1664_64 := FastIndex.append idx_spokes1664 idx_spokes1696 32 size_spokes1664
theorem size_spokes1728 : spokes1728.length = 32 := rfl
noncomputable def idx_spokes1728 := FastIndex.chunk spokes1728
theorem size_spokes1760 : spokes1760.length = 32 := rfl
noncomputable def idx_spokes1760 := FastIndex.chunk spokes1760
noncomputable def schedules_1728_64 : List Schedule := spokes1728 ++ spokes1760
theorem size_schedules_1728_64 : schedules_1728_64.length = 64 := by simp only [schedules_1728_64, List.length_append, size_spokes1728, size_spokes1760]
noncomputable def idx_schedules_1728_64 := FastIndex.append idx_spokes1728 idx_spokes1760 32 size_spokes1728
noncomputable def schedules_1664_128 : List Schedule := schedules_1664_64 ++ schedules_1728_64
theorem size_schedules_1664_128 : schedules_1664_128.length = 128 := by simp only [schedules_1664_128, List.length_append, size_schedules_1664_64, size_schedules_1728_64]
noncomputable def idx_schedules_1664_128 := FastIndex.append idx_schedules_1664_64 idx_schedules_1728_64 64 size_schedules_1664_64
noncomputable def schedules_1536_256 : List Schedule := schedules_1536_128 ++ schedules_1664_128
theorem size_schedules_1536_256 : schedules_1536_256.length = 256 := by simp only [schedules_1536_256, List.length_append, size_schedules_1536_128, size_schedules_1664_128]
noncomputable def idx_schedules_1536_256 := FastIndex.append idx_schedules_1536_128 idx_schedules_1664_128 128 size_schedules_1536_128
theorem size_spokes1792 : spokes1792.length = 32 := rfl
noncomputable def idx_spokes1792 := FastIndex.chunk spokes1792
theorem size_spokes1824 : spokes1824.length = 32 := rfl
noncomputable def idx_spokes1824 := FastIndex.chunk spokes1824
noncomputable def schedules_1792_64 : List Schedule := spokes1792 ++ spokes1824
theorem size_schedules_1792_64 : schedules_1792_64.length = 64 := by simp only [schedules_1792_64, List.length_append, size_spokes1792, size_spokes1824]
noncomputable def idx_schedules_1792_64 := FastIndex.append idx_spokes1792 idx_spokes1824 32 size_spokes1792
theorem size_spokes1856 : spokes1856.length = 32 := rfl
noncomputable def idx_spokes1856 := FastIndex.chunk spokes1856
theorem size_spokes1888 : spokes1888.length = 32 := rfl
noncomputable def idx_spokes1888 := FastIndex.chunk spokes1888
noncomputable def schedules_1856_64 : List Schedule := spokes1856 ++ spokes1888
theorem size_schedules_1856_64 : schedules_1856_64.length = 64 := by simp only [schedules_1856_64, List.length_append, size_spokes1856, size_spokes1888]
noncomputable def idx_schedules_1856_64 := FastIndex.append idx_spokes1856 idx_spokes1888 32 size_spokes1856
noncomputable def schedules_1792_128 : List Schedule := schedules_1792_64 ++ schedules_1856_64
theorem size_schedules_1792_128 : schedules_1792_128.length = 128 := by simp only [schedules_1792_128, List.length_append, size_schedules_1792_64, size_schedules_1856_64]
noncomputable def idx_schedules_1792_128 := FastIndex.append idx_schedules_1792_64 idx_schedules_1856_64 64 size_schedules_1792_64
theorem size_spokes1920 : spokes1920.length = 32 := rfl
noncomputable def idx_spokes1920 := FastIndex.chunk spokes1920
theorem size_spokes1952 : spokes1952.length = 32 := rfl
noncomputable def idx_spokes1952 := FastIndex.chunk spokes1952
noncomputable def schedules_1920_64 : List Schedule := spokes1920 ++ spokes1952
theorem size_schedules_1920_64 : schedules_1920_64.length = 64 := by simp only [schedules_1920_64, List.length_append, size_spokes1920, size_spokes1952]
noncomputable def idx_schedules_1920_64 := FastIndex.append idx_spokes1920 idx_spokes1952 32 size_spokes1920
theorem size_spokes1984 : spokes1984.length = 32 := rfl
noncomputable def idx_spokes1984 := FastIndex.chunk spokes1984
theorem size_spokes2016 : spokes2016.length = 32 := rfl
noncomputable def idx_spokes2016 := FastIndex.chunk spokes2016
noncomputable def schedules_1984_64 : List Schedule := spokes1984 ++ spokes2016
theorem size_schedules_1984_64 : schedules_1984_64.length = 64 := by simp only [schedules_1984_64, List.length_append, size_spokes1984, size_spokes2016]
noncomputable def idx_schedules_1984_64 := FastIndex.append idx_spokes1984 idx_spokes2016 32 size_spokes1984
noncomputable def schedules_1920_128 : List Schedule := schedules_1920_64 ++ schedules_1984_64
theorem size_schedules_1920_128 : schedules_1920_128.length = 128 := by simp only [schedules_1920_128, List.length_append, size_schedules_1920_64, size_schedules_1984_64]
noncomputable def idx_schedules_1920_128 := FastIndex.append idx_schedules_1920_64 idx_schedules_1984_64 64 size_schedules_1920_64
noncomputable def schedules_1792_256 : List Schedule := schedules_1792_128 ++ schedules_1920_128
theorem size_schedules_1792_256 : schedules_1792_256.length = 256 := by simp only [schedules_1792_256, List.length_append, size_schedules_1792_128, size_schedules_1920_128]
noncomputable def idx_schedules_1792_256 := FastIndex.append idx_schedules_1792_128 idx_schedules_1920_128 128 size_schedules_1792_128
noncomputable def schedules_1536_512 : List Schedule := schedules_1536_256 ++ schedules_1792_256
theorem size_schedules_1536_512 : schedules_1536_512.length = 512 := by simp only [schedules_1536_512, List.length_append, size_schedules_1536_256, size_schedules_1792_256]
noncomputable def idx_schedules_1536_512 := FastIndex.append idx_schedules_1536_256 idx_schedules_1792_256 256 size_schedules_1536_256
noncomputable def schedules_1024_1024 : List Schedule := schedules_1024_512 ++ schedules_1536_512
theorem size_schedules_1024_1024 : schedules_1024_1024.length = 1024 := by simp only [schedules_1024_1024, List.length_append, size_schedules_1024_512, size_schedules_1536_512]
noncomputable def idx_schedules_1024_1024 := FastIndex.append idx_schedules_1024_512 idx_schedules_1536_512 512 size_schedules_1024_512
noncomputable def schedules_0_2048 : List Schedule := schedules_0_1024 ++ schedules_1024_1024
theorem size_schedules_0_2048 : schedules_0_2048.length = 2048 := by simp only [schedules_0_2048, List.length_append, size_schedules_0_1024, size_schedules_1024_1024]
noncomputable def idx_schedules_0_2048 := FastIndex.append idx_schedules_0_1024 idx_schedules_1024_1024 1024 size_schedules_0_1024
theorem size_spokes2048 : spokes2048.length = 32 := rfl
noncomputable def idx_spokes2048 := FastIndex.chunk spokes2048
theorem size_spokes2080 : spokes2080.length = 32 := rfl
noncomputable def idx_spokes2080 := FastIndex.chunk spokes2080
noncomputable def schedules_2048_64 : List Schedule := spokes2048 ++ spokes2080
theorem size_schedules_2048_64 : schedules_2048_64.length = 64 := by simp only [schedules_2048_64, List.length_append, size_spokes2048, size_spokes2080]
noncomputable def idx_schedules_2048_64 := FastIndex.append idx_spokes2048 idx_spokes2080 32 size_spokes2048
theorem size_spokes2112 : spokes2112.length = 32 := rfl
noncomputable def idx_spokes2112 := FastIndex.chunk spokes2112
theorem size_spokes2144 : spokes2144.length = 32 := rfl
noncomputable def idx_spokes2144 := FastIndex.chunk spokes2144
noncomputable def schedules_2112_64 : List Schedule := spokes2112 ++ spokes2144
theorem size_schedules_2112_64 : schedules_2112_64.length = 64 := by simp only [schedules_2112_64, List.length_append, size_spokes2112, size_spokes2144]
noncomputable def idx_schedules_2112_64 := FastIndex.append idx_spokes2112 idx_spokes2144 32 size_spokes2112
noncomputable def schedules_2048_128 : List Schedule := schedules_2048_64 ++ schedules_2112_64
theorem size_schedules_2048_128 : schedules_2048_128.length = 128 := by simp only [schedules_2048_128, List.length_append, size_schedules_2048_64, size_schedules_2112_64]
noncomputable def idx_schedules_2048_128 := FastIndex.append idx_schedules_2048_64 idx_schedules_2112_64 64 size_schedules_2048_64
theorem size_spokes2176 : spokes2176.length = 32 := rfl
noncomputable def idx_spokes2176 := FastIndex.chunk spokes2176
theorem size_spokes2208 : spokes2208.length = 32 := rfl
noncomputable def idx_spokes2208 := FastIndex.chunk spokes2208
noncomputable def schedules_2176_64 : List Schedule := spokes2176 ++ spokes2208
theorem size_schedules_2176_64 : schedules_2176_64.length = 64 := by simp only [schedules_2176_64, List.length_append, size_spokes2176, size_spokes2208]
noncomputable def idx_schedules_2176_64 := FastIndex.append idx_spokes2176 idx_spokes2208 32 size_spokes2176
theorem size_spokes2240 : spokes2240.length = 32 := rfl
noncomputable def idx_spokes2240 := FastIndex.chunk spokes2240
theorem size_spokes2272 : spokes2272.length = 32 := rfl
noncomputable def idx_spokes2272 := FastIndex.chunk spokes2272
noncomputable def schedules_2240_64 : List Schedule := spokes2240 ++ spokes2272
theorem size_schedules_2240_64 : schedules_2240_64.length = 64 := by simp only [schedules_2240_64, List.length_append, size_spokes2240, size_spokes2272]
noncomputable def idx_schedules_2240_64 := FastIndex.append idx_spokes2240 idx_spokes2272 32 size_spokes2240
noncomputable def schedules_2176_128 : List Schedule := schedules_2176_64 ++ schedules_2240_64
theorem size_schedules_2176_128 : schedules_2176_128.length = 128 := by simp only [schedules_2176_128, List.length_append, size_schedules_2176_64, size_schedules_2240_64]
noncomputable def idx_schedules_2176_128 := FastIndex.append idx_schedules_2176_64 idx_schedules_2240_64 64 size_schedules_2176_64
noncomputable def schedules_2048_256 : List Schedule := schedules_2048_128 ++ schedules_2176_128
theorem size_schedules_2048_256 : schedules_2048_256.length = 256 := by simp only [schedules_2048_256, List.length_append, size_schedules_2048_128, size_schedules_2176_128]
noncomputable def idx_schedules_2048_256 := FastIndex.append idx_schedules_2048_128 idx_schedules_2176_128 128 size_schedules_2048_128
theorem size_spokes2304 : spokes2304.length = 32 := rfl
noncomputable def idx_spokes2304 := FastIndex.chunk spokes2304
theorem size_spokes2336 : spokes2336.length = 32 := rfl
noncomputable def idx_spokes2336 := FastIndex.chunk spokes2336
noncomputable def schedules_2304_64 : List Schedule := spokes2304 ++ spokes2336
theorem size_schedules_2304_64 : schedules_2304_64.length = 64 := by simp only [schedules_2304_64, List.length_append, size_spokes2304, size_spokes2336]
noncomputable def idx_schedules_2304_64 := FastIndex.append idx_spokes2304 idx_spokes2336 32 size_spokes2304
theorem size_spokes2368 : spokes2368.length = 32 := rfl
noncomputable def idx_spokes2368 := FastIndex.chunk spokes2368
theorem size_spokes2400 : spokes2400.length = 32 := rfl
noncomputable def idx_spokes2400 := FastIndex.chunk spokes2400
noncomputable def schedules_2368_64 : List Schedule := spokes2368 ++ spokes2400
theorem size_schedules_2368_64 : schedules_2368_64.length = 64 := by simp only [schedules_2368_64, List.length_append, size_spokes2368, size_spokes2400]
noncomputable def idx_schedules_2368_64 := FastIndex.append idx_spokes2368 idx_spokes2400 32 size_spokes2368
noncomputable def schedules_2304_128 : List Schedule := schedules_2304_64 ++ schedules_2368_64
theorem size_schedules_2304_128 : schedules_2304_128.length = 128 := by simp only [schedules_2304_128, List.length_append, size_schedules_2304_64, size_schedules_2368_64]
noncomputable def idx_schedules_2304_128 := FastIndex.append idx_schedules_2304_64 idx_schedules_2368_64 64 size_schedules_2304_64
theorem size_spokes2432 : spokes2432.length = 32 := rfl
noncomputable def idx_spokes2432 := FastIndex.chunk spokes2432
theorem size_spokes2464 : spokes2464.length = 32 := rfl
noncomputable def idx_spokes2464 := FastIndex.chunk spokes2464
noncomputable def schedules_2432_64 : List Schedule := spokes2432 ++ spokes2464
theorem size_schedules_2432_64 : schedules_2432_64.length = 64 := by simp only [schedules_2432_64, List.length_append, size_spokes2432, size_spokes2464]
noncomputable def idx_schedules_2432_64 := FastIndex.append idx_spokes2432 idx_spokes2464 32 size_spokes2432
theorem size_spokes2496 : spokes2496.length = 32 := rfl
noncomputable def idx_spokes2496 := FastIndex.chunk spokes2496
theorem size_spokes2528 : spokes2528.length = 32 := rfl
noncomputable def idx_spokes2528 := FastIndex.chunk spokes2528
noncomputable def schedules_2496_64 : List Schedule := spokes2496 ++ spokes2528
theorem size_schedules_2496_64 : schedules_2496_64.length = 64 := by simp only [schedules_2496_64, List.length_append, size_spokes2496, size_spokes2528]
noncomputable def idx_schedules_2496_64 := FastIndex.append idx_spokes2496 idx_spokes2528 32 size_spokes2496
noncomputable def schedules_2432_128 : List Schedule := schedules_2432_64 ++ schedules_2496_64
theorem size_schedules_2432_128 : schedules_2432_128.length = 128 := by simp only [schedules_2432_128, List.length_append, size_schedules_2432_64, size_schedules_2496_64]
noncomputable def idx_schedules_2432_128 := FastIndex.append idx_schedules_2432_64 idx_schedules_2496_64 64 size_schedules_2432_64
noncomputable def schedules_2304_256 : List Schedule := schedules_2304_128 ++ schedules_2432_128
theorem size_schedules_2304_256 : schedules_2304_256.length = 256 := by simp only [schedules_2304_256, List.length_append, size_schedules_2304_128, size_schedules_2432_128]
noncomputable def idx_schedules_2304_256 := FastIndex.append idx_schedules_2304_128 idx_schedules_2432_128 128 size_schedules_2304_128
noncomputable def schedules_2048_512 : List Schedule := schedules_2048_256 ++ schedules_2304_256
theorem size_schedules_2048_512 : schedules_2048_512.length = 512 := by simp only [schedules_2048_512, List.length_append, size_schedules_2048_256, size_schedules_2304_256]
noncomputable def idx_schedules_2048_512 := FastIndex.append idx_schedules_2048_256 idx_schedules_2304_256 256 size_schedules_2048_256
theorem size_spokes2560 : spokes2560.length = 32 := rfl
noncomputable def idx_spokes2560 := FastIndex.chunk spokes2560
theorem size_spokes2592 : spokes2592.length = 32 := rfl
noncomputable def idx_spokes2592 := FastIndex.chunk spokes2592
noncomputable def schedules_2560_64 : List Schedule := spokes2560 ++ spokes2592
theorem size_schedules_2560_64 : schedules_2560_64.length = 64 := by simp only [schedules_2560_64, List.length_append, size_spokes2560, size_spokes2592]
noncomputable def idx_schedules_2560_64 := FastIndex.append idx_spokes2560 idx_spokes2592 32 size_spokes2560
theorem size_spokes2624 : spokes2624.length = 32 := rfl
noncomputable def idx_spokes2624 := FastIndex.chunk spokes2624
theorem size_spokes2656 : spokes2656.length = 32 := rfl
noncomputable def idx_spokes2656 := FastIndex.chunk spokes2656
noncomputable def schedules_2624_64 : List Schedule := spokes2624 ++ spokes2656
theorem size_schedules_2624_64 : schedules_2624_64.length = 64 := by simp only [schedules_2624_64, List.length_append, size_spokes2624, size_spokes2656]
noncomputable def idx_schedules_2624_64 := FastIndex.append idx_spokes2624 idx_spokes2656 32 size_spokes2624
noncomputable def schedules_2560_128 : List Schedule := schedules_2560_64 ++ schedules_2624_64
theorem size_schedules_2560_128 : schedules_2560_128.length = 128 := by simp only [schedules_2560_128, List.length_append, size_schedules_2560_64, size_schedules_2624_64]
noncomputable def idx_schedules_2560_128 := FastIndex.append idx_schedules_2560_64 idx_schedules_2624_64 64 size_schedules_2560_64
theorem size_spokes2688 : spokes2688.length = 32 := rfl
noncomputable def idx_spokes2688 := FastIndex.chunk spokes2688
theorem size_spokes2720 : spokes2720.length = 32 := rfl
noncomputable def idx_spokes2720 := FastIndex.chunk spokes2720
noncomputable def schedules_2688_64 : List Schedule := spokes2688 ++ spokes2720
theorem size_schedules_2688_64 : schedules_2688_64.length = 64 := by simp only [schedules_2688_64, List.length_append, size_spokes2688, size_spokes2720]
noncomputable def idx_schedules_2688_64 := FastIndex.append idx_spokes2688 idx_spokes2720 32 size_spokes2688
theorem size_spokes2752 : spokes2752.length = 32 := rfl
noncomputable def idx_spokes2752 := FastIndex.chunk spokes2752
theorem size_spokes2784 : spokes2784.length = 32 := rfl
noncomputable def idx_spokes2784 := FastIndex.chunk spokes2784
noncomputable def schedules_2752_64 : List Schedule := spokes2752 ++ spokes2784
theorem size_schedules_2752_64 : schedules_2752_64.length = 64 := by simp only [schedules_2752_64, List.length_append, size_spokes2752, size_spokes2784]
noncomputable def idx_schedules_2752_64 := FastIndex.append idx_spokes2752 idx_spokes2784 32 size_spokes2752
noncomputable def schedules_2688_128 : List Schedule := schedules_2688_64 ++ schedules_2752_64
theorem size_schedules_2688_128 : schedules_2688_128.length = 128 := by simp only [schedules_2688_128, List.length_append, size_schedules_2688_64, size_schedules_2752_64]
noncomputable def idx_schedules_2688_128 := FastIndex.append idx_schedules_2688_64 idx_schedules_2752_64 64 size_schedules_2688_64
noncomputable def schedules_2560_256 : List Schedule := schedules_2560_128 ++ schedules_2688_128
theorem size_schedules_2560_256 : schedules_2560_256.length = 256 := by simp only [schedules_2560_256, List.length_append, size_schedules_2560_128, size_schedules_2688_128]
noncomputable def idx_schedules_2560_256 := FastIndex.append idx_schedules_2560_128 idx_schedules_2688_128 128 size_schedules_2560_128
theorem size_spokes2816 : spokes2816.length = 32 := rfl
noncomputable def idx_spokes2816 := FastIndex.chunk spokes2816
theorem size_spokes2848 : spokes2848.length = 32 := rfl
noncomputable def idx_spokes2848 := FastIndex.chunk spokes2848
noncomputable def schedules_2816_64 : List Schedule := spokes2816 ++ spokes2848
theorem size_schedules_2816_64 : schedules_2816_64.length = 64 := by simp only [schedules_2816_64, List.length_append, size_spokes2816, size_spokes2848]
noncomputable def idx_schedules_2816_64 := FastIndex.append idx_spokes2816 idx_spokes2848 32 size_spokes2816
theorem size_spokes2880 : spokes2880.length = 32 := rfl
noncomputable def idx_spokes2880 := FastIndex.chunk spokes2880
theorem size_spokes2912 : spokes2912.length = 32 := rfl
noncomputable def idx_spokes2912 := FastIndex.chunk spokes2912
noncomputable def schedules_2880_64 : List Schedule := spokes2880 ++ spokes2912
theorem size_schedules_2880_64 : schedules_2880_64.length = 64 := by simp only [schedules_2880_64, List.length_append, size_spokes2880, size_spokes2912]
noncomputable def idx_schedules_2880_64 := FastIndex.append idx_spokes2880 idx_spokes2912 32 size_spokes2880
noncomputable def schedules_2816_128 : List Schedule := schedules_2816_64 ++ schedules_2880_64
theorem size_schedules_2816_128 : schedules_2816_128.length = 128 := by simp only [schedules_2816_128, List.length_append, size_schedules_2816_64, size_schedules_2880_64]
noncomputable def idx_schedules_2816_128 := FastIndex.append idx_schedules_2816_64 idx_schedules_2880_64 64 size_schedules_2816_64
theorem size_spokes2944 : spokes2944.length = 32 := rfl
noncomputable def idx_spokes2944 := FastIndex.chunk spokes2944
theorem size_spokes2976 : spokes2976.length = 32 := rfl
noncomputable def idx_spokes2976 := FastIndex.chunk spokes2976
noncomputable def schedules_2944_64 : List Schedule := spokes2944 ++ spokes2976
theorem size_schedules_2944_64 : schedules_2944_64.length = 64 := by simp only [schedules_2944_64, List.length_append, size_spokes2944, size_spokes2976]
noncomputable def idx_schedules_2944_64 := FastIndex.append idx_spokes2944 idx_spokes2976 32 size_spokes2944
theorem size_spokes3008 : spokes3008.length = 32 := rfl
noncomputable def idx_spokes3008 := FastIndex.chunk spokes3008
theorem size_spokes3040 : spokes3040.length = 32 := rfl
noncomputable def idx_spokes3040 := FastIndex.chunk spokes3040
noncomputable def schedules_3008_64 : List Schedule := spokes3008 ++ spokes3040
theorem size_schedules_3008_64 : schedules_3008_64.length = 64 := by simp only [schedules_3008_64, List.length_append, size_spokes3008, size_spokes3040]
noncomputable def idx_schedules_3008_64 := FastIndex.append idx_spokes3008 idx_spokes3040 32 size_spokes3008
noncomputable def schedules_2944_128 : List Schedule := schedules_2944_64 ++ schedules_3008_64
theorem size_schedules_2944_128 : schedules_2944_128.length = 128 := by simp only [schedules_2944_128, List.length_append, size_schedules_2944_64, size_schedules_3008_64]
noncomputable def idx_schedules_2944_128 := FastIndex.append idx_schedules_2944_64 idx_schedules_3008_64 64 size_schedules_2944_64
noncomputable def schedules_2816_256 : List Schedule := schedules_2816_128 ++ schedules_2944_128
theorem size_schedules_2816_256 : schedules_2816_256.length = 256 := by simp only [schedules_2816_256, List.length_append, size_schedules_2816_128, size_schedules_2944_128]
noncomputable def idx_schedules_2816_256 := FastIndex.append idx_schedules_2816_128 idx_schedules_2944_128 128 size_schedules_2816_128
noncomputable def schedules_2560_512 : List Schedule := schedules_2560_256 ++ schedules_2816_256
theorem size_schedules_2560_512 : schedules_2560_512.length = 512 := by simp only [schedules_2560_512, List.length_append, size_schedules_2560_256, size_schedules_2816_256]
noncomputable def idx_schedules_2560_512 := FastIndex.append idx_schedules_2560_256 idx_schedules_2816_256 256 size_schedules_2560_256
noncomputable def schedules_2048_1024 : List Schedule := schedules_2048_512 ++ schedules_2560_512
theorem size_schedules_2048_1024 : schedules_2048_1024.length = 1024 := by simp only [schedules_2048_1024, List.length_append, size_schedules_2048_512, size_schedules_2560_512]
noncomputable def idx_schedules_2048_1024 := FastIndex.append idx_schedules_2048_512 idx_schedules_2560_512 512 size_schedules_2048_512
theorem size_spokes3072 : spokes3072.length = 32 := rfl
noncomputable def idx_spokes3072 := FastIndex.chunk spokes3072
theorem size_spokes3104 : spokes3104.length = 32 := rfl
noncomputable def idx_spokes3104 := FastIndex.chunk spokes3104
noncomputable def schedules_3072_64 : List Schedule := spokes3072 ++ spokes3104
theorem size_schedules_3072_64 : schedules_3072_64.length = 64 := by simp only [schedules_3072_64, List.length_append, size_spokes3072, size_spokes3104]
noncomputable def idx_schedules_3072_64 := FastIndex.append idx_spokes3072 idx_spokes3104 32 size_spokes3072
theorem size_spokes3136 : spokes3136.length = 32 := rfl
noncomputable def idx_spokes3136 := FastIndex.chunk spokes3136
theorem size_spokes3168 : spokes3168.length = 32 := rfl
noncomputable def idx_spokes3168 := FastIndex.chunk spokes3168
noncomputable def schedules_3136_64 : List Schedule := spokes3136 ++ spokes3168
theorem size_schedules_3136_64 : schedules_3136_64.length = 64 := by simp only [schedules_3136_64, List.length_append, size_spokes3136, size_spokes3168]
noncomputable def idx_schedules_3136_64 := FastIndex.append idx_spokes3136 idx_spokes3168 32 size_spokes3136
noncomputable def schedules_3072_128 : List Schedule := schedules_3072_64 ++ schedules_3136_64
theorem size_schedules_3072_128 : schedules_3072_128.length = 128 := by simp only [schedules_3072_128, List.length_append, size_schedules_3072_64, size_schedules_3136_64]
noncomputable def idx_schedules_3072_128 := FastIndex.append idx_schedules_3072_64 idx_schedules_3136_64 64 size_schedules_3072_64
theorem size_spokes3200 : spokes3200.length = 32 := rfl
noncomputable def idx_spokes3200 := FastIndex.chunk spokes3200
theorem size_spokes3232 : spokes3232.length = 32 := rfl
noncomputable def idx_spokes3232 := FastIndex.chunk spokes3232
noncomputable def schedules_3200_64 : List Schedule := spokes3200 ++ spokes3232
theorem size_schedules_3200_64 : schedules_3200_64.length = 64 := by simp only [schedules_3200_64, List.length_append, size_spokes3200, size_spokes3232]
noncomputable def idx_schedules_3200_64 := FastIndex.append idx_spokes3200 idx_spokes3232 32 size_spokes3200
theorem size_spokes3264 : spokes3264.length = 32 := rfl
noncomputable def idx_spokes3264 := FastIndex.chunk spokes3264
theorem size_spokes3296 : spokes3296.length = 32 := rfl
noncomputable def idx_spokes3296 := FastIndex.chunk spokes3296
noncomputable def schedules_3264_64 : List Schedule := spokes3264 ++ spokes3296
theorem size_schedules_3264_64 : schedules_3264_64.length = 64 := by simp only [schedules_3264_64, List.length_append, size_spokes3264, size_spokes3296]
noncomputable def idx_schedules_3264_64 := FastIndex.append idx_spokes3264 idx_spokes3296 32 size_spokes3264
noncomputable def schedules_3200_128 : List Schedule := schedules_3200_64 ++ schedules_3264_64
theorem size_schedules_3200_128 : schedules_3200_128.length = 128 := by simp only [schedules_3200_128, List.length_append, size_schedules_3200_64, size_schedules_3264_64]
noncomputable def idx_schedules_3200_128 := FastIndex.append idx_schedules_3200_64 idx_schedules_3264_64 64 size_schedules_3200_64
noncomputable def schedules_3072_256 : List Schedule := schedules_3072_128 ++ schedules_3200_128
theorem size_schedules_3072_256 : schedules_3072_256.length = 256 := by simp only [schedules_3072_256, List.length_append, size_schedules_3072_128, size_schedules_3200_128]
noncomputable def idx_schedules_3072_256 := FastIndex.append idx_schedules_3072_128 idx_schedules_3200_128 128 size_schedules_3072_128
theorem size_spokes3328 : spokes3328.length = 32 := rfl
noncomputable def idx_spokes3328 := FastIndex.chunk spokes3328
theorem size_spokes3360 : spokes3360.length = 32 := rfl
noncomputable def idx_spokes3360 := FastIndex.chunk spokes3360
noncomputable def schedules_3328_64 : List Schedule := spokes3328 ++ spokes3360
theorem size_schedules_3328_64 : schedules_3328_64.length = 64 := by simp only [schedules_3328_64, List.length_append, size_spokes3328, size_spokes3360]
noncomputable def idx_schedules_3328_64 := FastIndex.append idx_spokes3328 idx_spokes3360 32 size_spokes3328
theorem size_spokes3392 : spokes3392.length = 32 := rfl
noncomputable def idx_spokes3392 := FastIndex.chunk spokes3392
theorem size_spokes3424 : spokes3424.length = 32 := rfl
noncomputable def idx_spokes3424 := FastIndex.chunk spokes3424
noncomputable def schedules_3392_64 : List Schedule := spokes3392 ++ spokes3424
theorem size_schedules_3392_64 : schedules_3392_64.length = 64 := by simp only [schedules_3392_64, List.length_append, size_spokes3392, size_spokes3424]
noncomputable def idx_schedules_3392_64 := FastIndex.append idx_spokes3392 idx_spokes3424 32 size_spokes3392
noncomputable def schedules_3328_128 : List Schedule := schedules_3328_64 ++ schedules_3392_64
theorem size_schedules_3328_128 : schedules_3328_128.length = 128 := by simp only [schedules_3328_128, List.length_append, size_schedules_3328_64, size_schedules_3392_64]
noncomputable def idx_schedules_3328_128 := FastIndex.append idx_schedules_3328_64 idx_schedules_3392_64 64 size_schedules_3328_64
theorem size_spokes3456 : spokes3456.length = 32 := rfl
noncomputable def idx_spokes3456 := FastIndex.chunk spokes3456
theorem size_spokes3488 : spokes3488.length = 32 := rfl
noncomputable def idx_spokes3488 := FastIndex.chunk spokes3488
noncomputable def schedules_3456_64 : List Schedule := spokes3456 ++ spokes3488
theorem size_schedules_3456_64 : schedules_3456_64.length = 64 := by simp only [schedules_3456_64, List.length_append, size_spokes3456, size_spokes3488]
noncomputable def idx_schedules_3456_64 := FastIndex.append idx_spokes3456 idx_spokes3488 32 size_spokes3456
theorem size_spokes3520 : spokes3520.length = 32 := rfl
noncomputable def idx_spokes3520 := FastIndex.chunk spokes3520
theorem size_spokes3552 : spokes3552.length = 32 := rfl
noncomputable def idx_spokes3552 := FastIndex.chunk spokes3552
noncomputable def schedules_3520_64 : List Schedule := spokes3520 ++ spokes3552
theorem size_schedules_3520_64 : schedules_3520_64.length = 64 := by simp only [schedules_3520_64, List.length_append, size_spokes3520, size_spokes3552]
noncomputable def idx_schedules_3520_64 := FastIndex.append idx_spokes3520 idx_spokes3552 32 size_spokes3520
noncomputable def schedules_3456_128 : List Schedule := schedules_3456_64 ++ schedules_3520_64
theorem size_schedules_3456_128 : schedules_3456_128.length = 128 := by simp only [schedules_3456_128, List.length_append, size_schedules_3456_64, size_schedules_3520_64]
noncomputable def idx_schedules_3456_128 := FastIndex.append idx_schedules_3456_64 idx_schedules_3520_64 64 size_schedules_3456_64
noncomputable def schedules_3328_256 : List Schedule := schedules_3328_128 ++ schedules_3456_128
theorem size_schedules_3328_256 : schedules_3328_256.length = 256 := by simp only [schedules_3328_256, List.length_append, size_schedules_3328_128, size_schedules_3456_128]
noncomputable def idx_schedules_3328_256 := FastIndex.append idx_schedules_3328_128 idx_schedules_3456_128 128 size_schedules_3328_128
noncomputable def schedules_3072_512 : List Schedule := schedules_3072_256 ++ schedules_3328_256
theorem size_schedules_3072_512 : schedules_3072_512.length = 512 := by simp only [schedules_3072_512, List.length_append, size_schedules_3072_256, size_schedules_3328_256]
noncomputable def idx_schedules_3072_512 := FastIndex.append idx_schedules_3072_256 idx_schedules_3328_256 256 size_schedules_3072_256
theorem size_spokes3584 : spokes3584.length = 32 := rfl
noncomputable def idx_spokes3584 := FastIndex.chunk spokes3584
theorem size_spokes3616 : spokes3616.length = 32 := rfl
noncomputable def idx_spokes3616 := FastIndex.chunk spokes3616
noncomputable def schedules_3584_64 : List Schedule := spokes3584 ++ spokes3616
theorem size_schedules_3584_64 : schedules_3584_64.length = 64 := by simp only [schedules_3584_64, List.length_append, size_spokes3584, size_spokes3616]
noncomputable def idx_schedules_3584_64 := FastIndex.append idx_spokes3584 idx_spokes3616 32 size_spokes3584
theorem size_spokes3648 : spokes3648.length = 32 := rfl
noncomputable def idx_spokes3648 := FastIndex.chunk spokes3648
theorem size_spokes3680 : spokes3680.length = 32 := rfl
noncomputable def idx_spokes3680 := FastIndex.chunk spokes3680
noncomputable def schedules_3648_64 : List Schedule := spokes3648 ++ spokes3680
theorem size_schedules_3648_64 : schedules_3648_64.length = 64 := by simp only [schedules_3648_64, List.length_append, size_spokes3648, size_spokes3680]
noncomputable def idx_schedules_3648_64 := FastIndex.append idx_spokes3648 idx_spokes3680 32 size_spokes3648
noncomputable def schedules_3584_128 : List Schedule := schedules_3584_64 ++ schedules_3648_64
theorem size_schedules_3584_128 : schedules_3584_128.length = 128 := by simp only [schedules_3584_128, List.length_append, size_schedules_3584_64, size_schedules_3648_64]
noncomputable def idx_schedules_3584_128 := FastIndex.append idx_schedules_3584_64 idx_schedules_3648_64 64 size_schedules_3584_64
theorem size_spokes3712 : spokes3712.length = 32 := rfl
noncomputable def idx_spokes3712 := FastIndex.chunk spokes3712
theorem size_spokes3744 : spokes3744.length = 32 := rfl
noncomputable def idx_spokes3744 := FastIndex.chunk spokes3744
noncomputable def schedules_3712_64 : List Schedule := spokes3712 ++ spokes3744
theorem size_schedules_3712_64 : schedules_3712_64.length = 64 := by simp only [schedules_3712_64, List.length_append, size_spokes3712, size_spokes3744]
noncomputable def idx_schedules_3712_64 := FastIndex.append idx_spokes3712 idx_spokes3744 32 size_spokes3712
theorem size_spokes3776 : spokes3776.length = 32 := rfl
noncomputable def idx_spokes3776 := FastIndex.chunk spokes3776
theorem size_spokes3808 : spokes3808.length = 32 := rfl
noncomputable def idx_spokes3808 := FastIndex.chunk spokes3808
noncomputable def schedules_3776_64 : List Schedule := spokes3776 ++ spokes3808
theorem size_schedules_3776_64 : schedules_3776_64.length = 64 := by simp only [schedules_3776_64, List.length_append, size_spokes3776, size_spokes3808]
noncomputable def idx_schedules_3776_64 := FastIndex.append idx_spokes3776 idx_spokes3808 32 size_spokes3776
noncomputable def schedules_3712_128 : List Schedule := schedules_3712_64 ++ schedules_3776_64
theorem size_schedules_3712_128 : schedules_3712_128.length = 128 := by simp only [schedules_3712_128, List.length_append, size_schedules_3712_64, size_schedules_3776_64]
noncomputable def idx_schedules_3712_128 := FastIndex.append idx_schedules_3712_64 idx_schedules_3776_64 64 size_schedules_3712_64
noncomputable def schedules_3584_256 : List Schedule := schedules_3584_128 ++ schedules_3712_128
theorem size_schedules_3584_256 : schedules_3584_256.length = 256 := by simp only [schedules_3584_256, List.length_append, size_schedules_3584_128, size_schedules_3712_128]
noncomputable def idx_schedules_3584_256 := FastIndex.append idx_schedules_3584_128 idx_schedules_3712_128 128 size_schedules_3584_128
theorem size_spokes3840 : spokes3840.length = 32 := rfl
noncomputable def idx_spokes3840 := FastIndex.chunk spokes3840
theorem size_spokes3872 : spokes3872.length = 32 := rfl
noncomputable def idx_spokes3872 := FastIndex.chunk spokes3872
noncomputable def schedules_3840_64 : List Schedule := spokes3840 ++ spokes3872
theorem size_schedules_3840_64 : schedules_3840_64.length = 64 := by simp only [schedules_3840_64, List.length_append, size_spokes3840, size_spokes3872]
noncomputable def idx_schedules_3840_64 := FastIndex.append idx_spokes3840 idx_spokes3872 32 size_spokes3840
theorem size_spokes3904 : spokes3904.length = 32 := rfl
noncomputable def idx_spokes3904 := FastIndex.chunk spokes3904
theorem size_spokes3936 : spokes3936.length = 32 := rfl
noncomputable def idx_spokes3936 := FastIndex.chunk spokes3936
noncomputable def schedules_3904_64 : List Schedule := spokes3904 ++ spokes3936
theorem size_schedules_3904_64 : schedules_3904_64.length = 64 := by simp only [schedules_3904_64, List.length_append, size_spokes3904, size_spokes3936]
noncomputable def idx_schedules_3904_64 := FastIndex.append idx_spokes3904 idx_spokes3936 32 size_spokes3904
noncomputable def schedules_3840_128 : List Schedule := schedules_3840_64 ++ schedules_3904_64
theorem size_schedules_3840_128 : schedules_3840_128.length = 128 := by simp only [schedules_3840_128, List.length_append, size_schedules_3840_64, size_schedules_3904_64]
noncomputable def idx_schedules_3840_128 := FastIndex.append idx_schedules_3840_64 idx_schedules_3904_64 64 size_schedules_3840_64
theorem size_spokes3968 : spokes3968.length = 32 := rfl
noncomputable def idx_spokes3968 := FastIndex.chunk spokes3968
theorem size_spokes4000 : spokes4000.length = 32 := rfl
noncomputable def idx_spokes4000 := FastIndex.chunk spokes4000
noncomputable def schedules_3968_64 : List Schedule := spokes3968 ++ spokes4000
theorem size_schedules_3968_64 : schedules_3968_64.length = 64 := by simp only [schedules_3968_64, List.length_append, size_spokes3968, size_spokes4000]
noncomputable def idx_schedules_3968_64 := FastIndex.append idx_spokes3968 idx_spokes4000 32 size_spokes3968
theorem size_spokes4032 : spokes4032.length = 32 := rfl
noncomputable def idx_spokes4032 := FastIndex.chunk spokes4032
theorem size_spokes4064 : spokes4064.length = 32 := rfl
noncomputable def idx_spokes4064 := FastIndex.chunk spokes4064
noncomputable def schedules_4032_64 : List Schedule := spokes4032 ++ spokes4064
theorem size_schedules_4032_64 : schedules_4032_64.length = 64 := by simp only [schedules_4032_64, List.length_append, size_spokes4032, size_spokes4064]
noncomputable def idx_schedules_4032_64 := FastIndex.append idx_spokes4032 idx_spokes4064 32 size_spokes4032
noncomputable def schedules_3968_128 : List Schedule := schedules_3968_64 ++ schedules_4032_64
theorem size_schedules_3968_128 : schedules_3968_128.length = 128 := by simp only [schedules_3968_128, List.length_append, size_schedules_3968_64, size_schedules_4032_64]
noncomputable def idx_schedules_3968_128 := FastIndex.append idx_schedules_3968_64 idx_schedules_4032_64 64 size_schedules_3968_64
noncomputable def schedules_3840_256 : List Schedule := schedules_3840_128 ++ schedules_3968_128
theorem size_schedules_3840_256 : schedules_3840_256.length = 256 := by simp only [schedules_3840_256, List.length_append, size_schedules_3840_128, size_schedules_3968_128]
noncomputable def idx_schedules_3840_256 := FastIndex.append idx_schedules_3840_128 idx_schedules_3968_128 128 size_schedules_3840_128
noncomputable def schedules_3584_512 : List Schedule := schedules_3584_256 ++ schedules_3840_256
theorem size_schedules_3584_512 : schedules_3584_512.length = 512 := by simp only [schedules_3584_512, List.length_append, size_schedules_3584_256, size_schedules_3840_256]
noncomputable def idx_schedules_3584_512 := FastIndex.append idx_schedules_3584_256 idx_schedules_3840_256 256 size_schedules_3584_256
noncomputable def schedules_3072_1024 : List Schedule := schedules_3072_512 ++ schedules_3584_512
theorem size_schedules_3072_1024 : schedules_3072_1024.length = 1024 := by simp only [schedules_3072_1024, List.length_append, size_schedules_3072_512, size_schedules_3584_512]
noncomputable def idx_schedules_3072_1024 := FastIndex.append idx_schedules_3072_512 idx_schedules_3584_512 512 size_schedules_3072_512
noncomputable def schedules_2048_2048 : List Schedule := schedules_2048_1024 ++ schedules_3072_1024
theorem size_schedules_2048_2048 : schedules_2048_2048.length = 2048 := by simp only [schedules_2048_2048, List.length_append, size_schedules_2048_1024, size_schedules_3072_1024]
noncomputable def idx_schedules_2048_2048 := FastIndex.append idx_schedules_2048_1024 idx_schedules_3072_1024 1024 size_schedules_2048_1024
noncomputable def schedules_0_4096 : List Schedule := schedules_0_2048 ++ schedules_2048_2048
theorem size_schedules_0_4096 : schedules_0_4096.length = 4096 := by simp only [schedules_0_4096, List.length_append, size_schedules_0_2048, size_schedules_2048_2048]
noncomputable def idx_schedules_0_4096 := FastIndex.append idx_schedules_0_2048 idx_schedules_2048_2048 2048 size_schedules_0_2048
theorem size_spokes4096 : spokes4096.length = 32 := rfl
noncomputable def idx_spokes4096 := FastIndex.chunk spokes4096
theorem size_spokes4128 : spokes4128.length = 32 := rfl
noncomputable def idx_spokes4128 := FastIndex.chunk spokes4128
noncomputable def schedules_4096_64 : List Schedule := spokes4096 ++ spokes4128
theorem size_schedules_4096_64 : schedules_4096_64.length = 64 := by simp only [schedules_4096_64, List.length_append, size_spokes4096, size_spokes4128]
noncomputable def idx_schedules_4096_64 := FastIndex.append idx_spokes4096 idx_spokes4128 32 size_spokes4096
theorem size_spokes4160 : spokes4160.length = 32 := rfl
noncomputable def idx_spokes4160 := FastIndex.chunk spokes4160
theorem size_spokes4192 : spokes4192.length = 32 := rfl
noncomputable def idx_spokes4192 := FastIndex.chunk spokes4192
noncomputable def schedules_4160_64 : List Schedule := spokes4160 ++ spokes4192
theorem size_schedules_4160_64 : schedules_4160_64.length = 64 := by simp only [schedules_4160_64, List.length_append, size_spokes4160, size_spokes4192]
noncomputable def idx_schedules_4160_64 := FastIndex.append idx_spokes4160 idx_spokes4192 32 size_spokes4160
noncomputable def schedules_4096_128 : List Schedule := schedules_4096_64 ++ schedules_4160_64
theorem size_schedules_4096_128 : schedules_4096_128.length = 128 := by simp only [schedules_4096_128, List.length_append, size_schedules_4096_64, size_schedules_4160_64]
noncomputable def idx_schedules_4096_128 := FastIndex.append idx_schedules_4096_64 idx_schedules_4160_64 64 size_schedules_4096_64
theorem size_spokes4224 : spokes4224.length = 32 := rfl
noncomputable def idx_spokes4224 := FastIndex.chunk spokes4224
theorem size_spokes4256 : spokes4256.length = 32 := rfl
noncomputable def idx_spokes4256 := FastIndex.chunk spokes4256
noncomputable def schedules_4224_64 : List Schedule := spokes4224 ++ spokes4256
theorem size_schedules_4224_64 : schedules_4224_64.length = 64 := by simp only [schedules_4224_64, List.length_append, size_spokes4224, size_spokes4256]
noncomputable def idx_schedules_4224_64 := FastIndex.append idx_spokes4224 idx_spokes4256 32 size_spokes4224
theorem size_spokes4288 : spokes4288.length = 32 := rfl
noncomputable def idx_spokes4288 := FastIndex.chunk spokes4288
theorem size_spokes4320 : spokes4320.length = 32 := rfl
noncomputable def idx_spokes4320 := FastIndex.chunk spokes4320
noncomputable def schedules_4288_64 : List Schedule := spokes4288 ++ spokes4320
theorem size_schedules_4288_64 : schedules_4288_64.length = 64 := by simp only [schedules_4288_64, List.length_append, size_spokes4288, size_spokes4320]
noncomputable def idx_schedules_4288_64 := FastIndex.append idx_spokes4288 idx_spokes4320 32 size_spokes4288
noncomputable def schedules_4224_128 : List Schedule := schedules_4224_64 ++ schedules_4288_64
theorem size_schedules_4224_128 : schedules_4224_128.length = 128 := by simp only [schedules_4224_128, List.length_append, size_schedules_4224_64, size_schedules_4288_64]
noncomputable def idx_schedules_4224_128 := FastIndex.append idx_schedules_4224_64 idx_schedules_4288_64 64 size_schedules_4224_64
noncomputable def schedules_4096_256 : List Schedule := schedules_4096_128 ++ schedules_4224_128
theorem size_schedules_4096_256 : schedules_4096_256.length = 256 := by simp only [schedules_4096_256, List.length_append, size_schedules_4096_128, size_schedules_4224_128]
noncomputable def idx_schedules_4096_256 := FastIndex.append idx_schedules_4096_128 idx_schedules_4224_128 128 size_schedules_4096_128
theorem size_spokes4352 : spokes4352.length = 32 := rfl
noncomputable def idx_spokes4352 := FastIndex.chunk spokes4352
theorem size_spokes4384 : spokes4384.length = 32 := rfl
noncomputable def idx_spokes4384 := FastIndex.chunk spokes4384
noncomputable def schedules_4352_64 : List Schedule := spokes4352 ++ spokes4384
theorem size_schedules_4352_64 : schedules_4352_64.length = 64 := by simp only [schedules_4352_64, List.length_append, size_spokes4352, size_spokes4384]
noncomputable def idx_schedules_4352_64 := FastIndex.append idx_spokes4352 idx_spokes4384 32 size_spokes4352
theorem size_spokes4416 : spokes4416.length = 32 := rfl
noncomputable def idx_spokes4416 := FastIndex.chunk spokes4416
theorem size_spokes4448 : spokes4448.length = 32 := rfl
noncomputable def idx_spokes4448 := FastIndex.chunk spokes4448
noncomputable def schedules_4416_64 : List Schedule := spokes4416 ++ spokes4448
theorem size_schedules_4416_64 : schedules_4416_64.length = 64 := by simp only [schedules_4416_64, List.length_append, size_spokes4416, size_spokes4448]
noncomputable def idx_schedules_4416_64 := FastIndex.append idx_spokes4416 idx_spokes4448 32 size_spokes4416
noncomputable def schedules_4352_128 : List Schedule := schedules_4352_64 ++ schedules_4416_64
theorem size_schedules_4352_128 : schedules_4352_128.length = 128 := by simp only [schedules_4352_128, List.length_append, size_schedules_4352_64, size_schedules_4416_64]
noncomputable def idx_schedules_4352_128 := FastIndex.append idx_schedules_4352_64 idx_schedules_4416_64 64 size_schedules_4352_64
theorem size_spokes4480 : spokes4480.length = 32 := rfl
noncomputable def idx_spokes4480 := FastIndex.chunk spokes4480
theorem size_spokes4512 : spokes4512.length = 32 := rfl
noncomputable def idx_spokes4512 := FastIndex.chunk spokes4512
noncomputable def schedules_4480_64 : List Schedule := spokes4480 ++ spokes4512
theorem size_schedules_4480_64 : schedules_4480_64.length = 64 := by simp only [schedules_4480_64, List.length_append, size_spokes4480, size_spokes4512]
noncomputable def idx_schedules_4480_64 := FastIndex.append idx_spokes4480 idx_spokes4512 32 size_spokes4480
theorem size_spokes4544 : spokes4544.length = 32 := rfl
noncomputable def idx_spokes4544 := FastIndex.chunk spokes4544
theorem size_spokes4576 : spokes4576.length = 32 := rfl
noncomputable def idx_spokes4576 := FastIndex.chunk spokes4576
noncomputable def schedules_4544_64 : List Schedule := spokes4544 ++ spokes4576
theorem size_schedules_4544_64 : schedules_4544_64.length = 64 := by simp only [schedules_4544_64, List.length_append, size_spokes4544, size_spokes4576]
noncomputable def idx_schedules_4544_64 := FastIndex.append idx_spokes4544 idx_spokes4576 32 size_spokes4544
noncomputable def schedules_4480_128 : List Schedule := schedules_4480_64 ++ schedules_4544_64
theorem size_schedules_4480_128 : schedules_4480_128.length = 128 := by simp only [schedules_4480_128, List.length_append, size_schedules_4480_64, size_schedules_4544_64]
noncomputable def idx_schedules_4480_128 := FastIndex.append idx_schedules_4480_64 idx_schedules_4544_64 64 size_schedules_4480_64
noncomputable def schedules_4352_256 : List Schedule := schedules_4352_128 ++ schedules_4480_128
theorem size_schedules_4352_256 : schedules_4352_256.length = 256 := by simp only [schedules_4352_256, List.length_append, size_schedules_4352_128, size_schedules_4480_128]
noncomputable def idx_schedules_4352_256 := FastIndex.append idx_schedules_4352_128 idx_schedules_4480_128 128 size_schedules_4352_128
noncomputable def schedules_4096_512 : List Schedule := schedules_4096_256 ++ schedules_4352_256
theorem size_schedules_4096_512 : schedules_4096_512.length = 512 := by simp only [schedules_4096_512, List.length_append, size_schedules_4096_256, size_schedules_4352_256]
noncomputable def idx_schedules_4096_512 := FastIndex.append idx_schedules_4096_256 idx_schedules_4352_256 256 size_schedules_4096_256
theorem size_spokes4608 : spokes4608.length = 32 := rfl
noncomputable def idx_spokes4608 := FastIndex.chunk spokes4608
theorem size_spokes4640 : spokes4640.length = 32 := rfl
noncomputable def idx_spokes4640 := FastIndex.chunk spokes4640
noncomputable def schedules_4608_64 : List Schedule := spokes4608 ++ spokes4640
theorem size_schedules_4608_64 : schedules_4608_64.length = 64 := by simp only [schedules_4608_64, List.length_append, size_spokes4608, size_spokes4640]
noncomputable def idx_schedules_4608_64 := FastIndex.append idx_spokes4608 idx_spokes4640 32 size_spokes4608
theorem size_spokes4672 : spokes4672.length = 32 := rfl
noncomputable def idx_spokes4672 := FastIndex.chunk spokes4672
theorem size_spokes4704 : spokes4704.length = 32 := rfl
noncomputable def idx_spokes4704 := FastIndex.chunk spokes4704
noncomputable def schedules_4672_64 : List Schedule := spokes4672 ++ spokes4704
theorem size_schedules_4672_64 : schedules_4672_64.length = 64 := by simp only [schedules_4672_64, List.length_append, size_spokes4672, size_spokes4704]
noncomputable def idx_schedules_4672_64 := FastIndex.append idx_spokes4672 idx_spokes4704 32 size_spokes4672
noncomputable def schedules_4608_128 : List Schedule := schedules_4608_64 ++ schedules_4672_64
theorem size_schedules_4608_128 : schedules_4608_128.length = 128 := by simp only [schedules_4608_128, List.length_append, size_schedules_4608_64, size_schedules_4672_64]
noncomputable def idx_schedules_4608_128 := FastIndex.append idx_schedules_4608_64 idx_schedules_4672_64 64 size_schedules_4608_64
theorem size_spokes4736 : spokes4736.length = 32 := rfl
noncomputable def idx_spokes4736 := FastIndex.chunk spokes4736
theorem size_spokes4768 : spokes4768.length = 32 := rfl
noncomputable def idx_spokes4768 := FastIndex.chunk spokes4768
noncomputable def schedules_4736_64 : List Schedule := spokes4736 ++ spokes4768
theorem size_schedules_4736_64 : schedules_4736_64.length = 64 := by simp only [schedules_4736_64, List.length_append, size_spokes4736, size_spokes4768]
noncomputable def idx_schedules_4736_64 := FastIndex.append idx_spokes4736 idx_spokes4768 32 size_spokes4736
theorem size_spokes4800 : spokes4800.length = 32 := rfl
noncomputable def idx_spokes4800 := FastIndex.chunk spokes4800
theorem size_spokes4832 : spokes4832.length = 32 := rfl
noncomputable def idx_spokes4832 := FastIndex.chunk spokes4832
noncomputable def schedules_4800_64 : List Schedule := spokes4800 ++ spokes4832
theorem size_schedules_4800_64 : schedules_4800_64.length = 64 := by simp only [schedules_4800_64, List.length_append, size_spokes4800, size_spokes4832]
noncomputable def idx_schedules_4800_64 := FastIndex.append idx_spokes4800 idx_spokes4832 32 size_spokes4800
noncomputable def schedules_4736_128 : List Schedule := schedules_4736_64 ++ schedules_4800_64
theorem size_schedules_4736_128 : schedules_4736_128.length = 128 := by simp only [schedules_4736_128, List.length_append, size_schedules_4736_64, size_schedules_4800_64]
noncomputable def idx_schedules_4736_128 := FastIndex.append idx_schedules_4736_64 idx_schedules_4800_64 64 size_schedules_4736_64
noncomputable def schedules_4608_256 : List Schedule := schedules_4608_128 ++ schedules_4736_128
theorem size_schedules_4608_256 : schedules_4608_256.length = 256 := by simp only [schedules_4608_256, List.length_append, size_schedules_4608_128, size_schedules_4736_128]
noncomputable def idx_schedules_4608_256 := FastIndex.append idx_schedules_4608_128 idx_schedules_4736_128 128 size_schedules_4608_128
theorem size_spokes4864 : spokes4864.length = 32 := rfl
noncomputable def idx_spokes4864 := FastIndex.chunk spokes4864
theorem size_spokes4896 : spokes4896.length = 32 := rfl
noncomputable def idx_spokes4896 := FastIndex.chunk spokes4896
noncomputable def schedules_4864_64 : List Schedule := spokes4864 ++ spokes4896
theorem size_schedules_4864_64 : schedules_4864_64.length = 64 := by simp only [schedules_4864_64, List.length_append, size_spokes4864, size_spokes4896]
noncomputable def idx_schedules_4864_64 := FastIndex.append idx_spokes4864 idx_spokes4896 32 size_spokes4864
theorem size_spokes4928 : spokes4928.length = 32 := rfl
noncomputable def idx_spokes4928 := FastIndex.chunk spokes4928
theorem size_spokes4960 : spokes4960.length = 32 := rfl
noncomputable def idx_spokes4960 := FastIndex.chunk spokes4960
noncomputable def schedules_4928_64 : List Schedule := spokes4928 ++ spokes4960
theorem size_schedules_4928_64 : schedules_4928_64.length = 64 := by simp only [schedules_4928_64, List.length_append, size_spokes4928, size_spokes4960]
noncomputable def idx_schedules_4928_64 := FastIndex.append idx_spokes4928 idx_spokes4960 32 size_spokes4928
noncomputable def schedules_4864_128 : List Schedule := schedules_4864_64 ++ schedules_4928_64
theorem size_schedules_4864_128 : schedules_4864_128.length = 128 := by simp only [schedules_4864_128, List.length_append, size_schedules_4864_64, size_schedules_4928_64]
noncomputable def idx_schedules_4864_128 := FastIndex.append idx_schedules_4864_64 idx_schedules_4928_64 64 size_schedules_4864_64
theorem size_spokes4992 : spokes4992.length = 32 := rfl
noncomputable def idx_spokes4992 := FastIndex.chunk spokes4992
theorem size_spokes5024 : spokes5024.length = 32 := rfl
noncomputable def idx_spokes5024 := FastIndex.chunk spokes5024
noncomputable def schedules_4992_64 : List Schedule := spokes4992 ++ spokes5024
theorem size_schedules_4992_64 : schedules_4992_64.length = 64 := by simp only [schedules_4992_64, List.length_append, size_spokes4992, size_spokes5024]
noncomputable def idx_schedules_4992_64 := FastIndex.append idx_spokes4992 idx_spokes5024 32 size_spokes4992
theorem size_spokes5056 : spokes5056.length = 32 := rfl
noncomputable def idx_spokes5056 := FastIndex.chunk spokes5056
theorem size_spokes5088 : spokes5088.length = 32 := rfl
noncomputable def idx_spokes5088 := FastIndex.chunk spokes5088
noncomputable def schedules_5056_64 : List Schedule := spokes5056 ++ spokes5088
theorem size_schedules_5056_64 : schedules_5056_64.length = 64 := by simp only [schedules_5056_64, List.length_append, size_spokes5056, size_spokes5088]
noncomputable def idx_schedules_5056_64 := FastIndex.append idx_spokes5056 idx_spokes5088 32 size_spokes5056
noncomputable def schedules_4992_128 : List Schedule := schedules_4992_64 ++ schedules_5056_64
theorem size_schedules_4992_128 : schedules_4992_128.length = 128 := by simp only [schedules_4992_128, List.length_append, size_schedules_4992_64, size_schedules_5056_64]
noncomputable def idx_schedules_4992_128 := FastIndex.append idx_schedules_4992_64 idx_schedules_5056_64 64 size_schedules_4992_64
noncomputable def schedules_4864_256 : List Schedule := schedules_4864_128 ++ schedules_4992_128
theorem size_schedules_4864_256 : schedules_4864_256.length = 256 := by simp only [schedules_4864_256, List.length_append, size_schedules_4864_128, size_schedules_4992_128]
noncomputable def idx_schedules_4864_256 := FastIndex.append idx_schedules_4864_128 idx_schedules_4992_128 128 size_schedules_4864_128
noncomputable def schedules_4608_512 : List Schedule := schedules_4608_256 ++ schedules_4864_256
theorem size_schedules_4608_512 : schedules_4608_512.length = 512 := by simp only [schedules_4608_512, List.length_append, size_schedules_4608_256, size_schedules_4864_256]
noncomputable def idx_schedules_4608_512 := FastIndex.append idx_schedules_4608_256 idx_schedules_4864_256 256 size_schedules_4608_256
noncomputable def schedules_4096_1024 : List Schedule := schedules_4096_512 ++ schedules_4608_512
theorem size_schedules_4096_1024 : schedules_4096_1024.length = 1024 := by simp only [schedules_4096_1024, List.length_append, size_schedules_4096_512, size_schedules_4608_512]
noncomputable def idx_schedules_4096_1024 := FastIndex.append idx_schedules_4096_512 idx_schedules_4608_512 512 size_schedules_4096_512
theorem size_spokes5120 : spokes5120.length = 32 := rfl
noncomputable def idx_spokes5120 := FastIndex.chunk spokes5120
theorem size_spokes5152 : spokes5152.length = 32 := rfl
noncomputable def idx_spokes5152 := FastIndex.chunk spokes5152
noncomputable def schedules_5120_64 : List Schedule := spokes5120 ++ spokes5152
theorem size_schedules_5120_64 : schedules_5120_64.length = 64 := by simp only [schedules_5120_64, List.length_append, size_spokes5120, size_spokes5152]
noncomputable def idx_schedules_5120_64 := FastIndex.append idx_spokes5120 idx_spokes5152 32 size_spokes5120
theorem size_spokes5184 : spokes5184.length = 32 := rfl
noncomputable def idx_spokes5184 := FastIndex.chunk spokes5184
theorem size_spokes5216 : spokes5216.length = 32 := rfl
noncomputable def idx_spokes5216 := FastIndex.chunk spokes5216
noncomputable def schedules_5184_64 : List Schedule := spokes5184 ++ spokes5216
theorem size_schedules_5184_64 : schedules_5184_64.length = 64 := by simp only [schedules_5184_64, List.length_append, size_spokes5184, size_spokes5216]
noncomputable def idx_schedules_5184_64 := FastIndex.append idx_spokes5184 idx_spokes5216 32 size_spokes5184
noncomputable def schedules_5120_128 : List Schedule := schedules_5120_64 ++ schedules_5184_64
theorem size_schedules_5120_128 : schedules_5120_128.length = 128 := by simp only [schedules_5120_128, List.length_append, size_schedules_5120_64, size_schedules_5184_64]
noncomputable def idx_schedules_5120_128 := FastIndex.append idx_schedules_5120_64 idx_schedules_5184_64 64 size_schedules_5120_64
theorem size_spokes5248 : spokes5248.length = 32 := rfl
noncomputable def idx_spokes5248 := FastIndex.chunk spokes5248
theorem size_spokes5280 : spokes5280.length = 32 := rfl
noncomputable def idx_spokes5280 := FastIndex.chunk spokes5280
noncomputable def schedules_5248_64 : List Schedule := spokes5248 ++ spokes5280
theorem size_schedules_5248_64 : schedules_5248_64.length = 64 := by simp only [schedules_5248_64, List.length_append, size_spokes5248, size_spokes5280]
noncomputable def idx_schedules_5248_64 := FastIndex.append idx_spokes5248 idx_spokes5280 32 size_spokes5248
theorem size_spokes5312 : spokes5312.length = 32 := rfl
noncomputable def idx_spokes5312 := FastIndex.chunk spokes5312
theorem size_spokes5344 : spokes5344.length = 32 := rfl
noncomputable def idx_spokes5344 := FastIndex.chunk spokes5344
noncomputable def schedules_5312_64 : List Schedule := spokes5312 ++ spokes5344
theorem size_schedules_5312_64 : schedules_5312_64.length = 64 := by simp only [schedules_5312_64, List.length_append, size_spokes5312, size_spokes5344]
noncomputable def idx_schedules_5312_64 := FastIndex.append idx_spokes5312 idx_spokes5344 32 size_spokes5312
noncomputable def schedules_5248_128 : List Schedule := schedules_5248_64 ++ schedules_5312_64
theorem size_schedules_5248_128 : schedules_5248_128.length = 128 := by simp only [schedules_5248_128, List.length_append, size_schedules_5248_64, size_schedules_5312_64]
noncomputable def idx_schedules_5248_128 := FastIndex.append idx_schedules_5248_64 idx_schedules_5312_64 64 size_schedules_5248_64
noncomputable def schedules_5120_256 : List Schedule := schedules_5120_128 ++ schedules_5248_128
theorem size_schedules_5120_256 : schedules_5120_256.length = 256 := by simp only [schedules_5120_256, List.length_append, size_schedules_5120_128, size_schedules_5248_128]
noncomputable def idx_schedules_5120_256 := FastIndex.append idx_schedules_5120_128 idx_schedules_5248_128 128 size_schedules_5120_128
theorem size_spokes5376 : spokes5376.length = 32 := rfl
noncomputable def idx_spokes5376 := FastIndex.chunk spokes5376
theorem size_spokes5408 : spokes5408.length = 32 := rfl
noncomputable def idx_spokes5408 := FastIndex.chunk spokes5408
noncomputable def schedules_5376_64 : List Schedule := spokes5376 ++ spokes5408
theorem size_schedules_5376_64 : schedules_5376_64.length = 64 := by simp only [schedules_5376_64, List.length_append, size_spokes5376, size_spokes5408]
noncomputable def idx_schedules_5376_64 := FastIndex.append idx_spokes5376 idx_spokes5408 32 size_spokes5376
theorem size_spokes5440 : spokes5440.length = 32 := rfl
noncomputable def idx_spokes5440 := FastIndex.chunk spokes5440
theorem size_spokes5472 : spokes5472.length = 32 := rfl
noncomputable def idx_spokes5472 := FastIndex.chunk spokes5472
noncomputable def schedules_5440_64 : List Schedule := spokes5440 ++ spokes5472
theorem size_schedules_5440_64 : schedules_5440_64.length = 64 := by simp only [schedules_5440_64, List.length_append, size_spokes5440, size_spokes5472]
noncomputable def idx_schedules_5440_64 := FastIndex.append idx_spokes5440 idx_spokes5472 32 size_spokes5440
noncomputable def schedules_5376_128 : List Schedule := schedules_5376_64 ++ schedules_5440_64
theorem size_schedules_5376_128 : schedules_5376_128.length = 128 := by simp only [schedules_5376_128, List.length_append, size_schedules_5376_64, size_schedules_5440_64]
noncomputable def idx_schedules_5376_128 := FastIndex.append idx_schedules_5376_64 idx_schedules_5440_64 64 size_schedules_5376_64
theorem size_spokes5504 : spokes5504.length = 32 := rfl
noncomputable def idx_spokes5504 := FastIndex.chunk spokes5504
theorem size_spokes5536 : spokes5536.length = 32 := rfl
noncomputable def idx_spokes5536 := FastIndex.chunk spokes5536
noncomputable def schedules_5504_64 : List Schedule := spokes5504 ++ spokes5536
theorem size_schedules_5504_64 : schedules_5504_64.length = 64 := by simp only [schedules_5504_64, List.length_append, size_spokes5504, size_spokes5536]
noncomputable def idx_schedules_5504_64 := FastIndex.append idx_spokes5504 idx_spokes5536 32 size_spokes5504
theorem size_spokes5568 : spokes5568.length = 32 := rfl
noncomputable def idx_spokes5568 := FastIndex.chunk spokes5568
theorem size_spokes5600 : spokes5600.length = 32 := rfl
noncomputable def idx_spokes5600 := FastIndex.chunk spokes5600
noncomputable def schedules_5568_64 : List Schedule := spokes5568 ++ spokes5600
theorem size_schedules_5568_64 : schedules_5568_64.length = 64 := by simp only [schedules_5568_64, List.length_append, size_spokes5568, size_spokes5600]
noncomputable def idx_schedules_5568_64 := FastIndex.append idx_spokes5568 idx_spokes5600 32 size_spokes5568
noncomputable def schedules_5504_128 : List Schedule := schedules_5504_64 ++ schedules_5568_64
theorem size_schedules_5504_128 : schedules_5504_128.length = 128 := by simp only [schedules_5504_128, List.length_append, size_schedules_5504_64, size_schedules_5568_64]
noncomputable def idx_schedules_5504_128 := FastIndex.append idx_schedules_5504_64 idx_schedules_5568_64 64 size_schedules_5504_64
noncomputable def schedules_5376_256 : List Schedule := schedules_5376_128 ++ schedules_5504_128
theorem size_schedules_5376_256 : schedules_5376_256.length = 256 := by simp only [schedules_5376_256, List.length_append, size_schedules_5376_128, size_schedules_5504_128]
noncomputable def idx_schedules_5376_256 := FastIndex.append idx_schedules_5376_128 idx_schedules_5504_128 128 size_schedules_5376_128
noncomputable def schedules_5120_512 : List Schedule := schedules_5120_256 ++ schedules_5376_256
theorem size_schedules_5120_512 : schedules_5120_512.length = 512 := by simp only [schedules_5120_512, List.length_append, size_schedules_5120_256, size_schedules_5376_256]
noncomputable def idx_schedules_5120_512 := FastIndex.append idx_schedules_5120_256 idx_schedules_5376_256 256 size_schedules_5120_256
theorem size_spokes5632 : spokes5632.length = 32 := rfl
noncomputable def idx_spokes5632 := FastIndex.chunk spokes5632
theorem size_spokes5664 : spokes5664.length = 32 := rfl
noncomputable def idx_spokes5664 := FastIndex.chunk spokes5664
noncomputable def schedules_5632_64 : List Schedule := spokes5632 ++ spokes5664
theorem size_schedules_5632_64 : schedules_5632_64.length = 64 := by simp only [schedules_5632_64, List.length_append, size_spokes5632, size_spokes5664]
noncomputable def idx_schedules_5632_64 := FastIndex.append idx_spokes5632 idx_spokes5664 32 size_spokes5632
theorem size_spokes5696 : spokes5696.length = 32 := rfl
noncomputable def idx_spokes5696 := FastIndex.chunk spokes5696
theorem size_spokes5728 : spokes5728.length = 32 := rfl
noncomputable def idx_spokes5728 := FastIndex.chunk spokes5728
noncomputable def schedules_5696_64 : List Schedule := spokes5696 ++ spokes5728
theorem size_schedules_5696_64 : schedules_5696_64.length = 64 := by simp only [schedules_5696_64, List.length_append, size_spokes5696, size_spokes5728]
noncomputable def idx_schedules_5696_64 := FastIndex.append idx_spokes5696 idx_spokes5728 32 size_spokes5696
noncomputable def schedules_5632_128 : List Schedule := schedules_5632_64 ++ schedules_5696_64
theorem size_schedules_5632_128 : schedules_5632_128.length = 128 := by simp only [schedules_5632_128, List.length_append, size_schedules_5632_64, size_schedules_5696_64]
noncomputable def idx_schedules_5632_128 := FastIndex.append idx_schedules_5632_64 idx_schedules_5696_64 64 size_schedules_5632_64
theorem size_spokes5760 : spokes5760.length = 32 := rfl
noncomputable def idx_spokes5760 := FastIndex.chunk spokes5760
theorem size_spokes5792 : spokes5792.length = 32 := rfl
noncomputable def idx_spokes5792 := FastIndex.chunk spokes5792
noncomputable def schedules_5760_64 : List Schedule := spokes5760 ++ spokes5792
theorem size_schedules_5760_64 : schedules_5760_64.length = 64 := by simp only [schedules_5760_64, List.length_append, size_spokes5760, size_spokes5792]
noncomputable def idx_schedules_5760_64 := FastIndex.append idx_spokes5760 idx_spokes5792 32 size_spokes5760
theorem size_spokes5824 : spokes5824.length = 32 := rfl
noncomputable def idx_spokes5824 := FastIndex.chunk spokes5824
theorem size_spokes5856 : spokes5856.length = 32 := rfl
noncomputable def idx_spokes5856 := FastIndex.chunk spokes5856
noncomputable def schedules_5824_64 : List Schedule := spokes5824 ++ spokes5856
theorem size_schedules_5824_64 : schedules_5824_64.length = 64 := by simp only [schedules_5824_64, List.length_append, size_spokes5824, size_spokes5856]
noncomputable def idx_schedules_5824_64 := FastIndex.append idx_spokes5824 idx_spokes5856 32 size_spokes5824
noncomputable def schedules_5760_128 : List Schedule := schedules_5760_64 ++ schedules_5824_64
theorem size_schedules_5760_128 : schedules_5760_128.length = 128 := by simp only [schedules_5760_128, List.length_append, size_schedules_5760_64, size_schedules_5824_64]
noncomputable def idx_schedules_5760_128 := FastIndex.append idx_schedules_5760_64 idx_schedules_5824_64 64 size_schedules_5760_64
noncomputable def schedules_5632_256 : List Schedule := schedules_5632_128 ++ schedules_5760_128
theorem size_schedules_5632_256 : schedules_5632_256.length = 256 := by simp only [schedules_5632_256, List.length_append, size_schedules_5632_128, size_schedules_5760_128]
noncomputable def idx_schedules_5632_256 := FastIndex.append idx_schedules_5632_128 idx_schedules_5760_128 128 size_schedules_5632_128
theorem size_spokes5888 : spokes5888.length = 32 := rfl
noncomputable def idx_spokes5888 := FastIndex.chunk spokes5888
theorem size_spokes5920 : spokes5920.length = 32 := rfl
noncomputable def idx_spokes5920 := FastIndex.chunk spokes5920
noncomputable def schedules_5888_64 : List Schedule := spokes5888 ++ spokes5920
theorem size_schedules_5888_64 : schedules_5888_64.length = 64 := by simp only [schedules_5888_64, List.length_append, size_spokes5888, size_spokes5920]
noncomputable def idx_schedules_5888_64 := FastIndex.append idx_spokes5888 idx_spokes5920 32 size_spokes5888
theorem size_spokes5952 : spokes5952.length = 32 := rfl
noncomputable def idx_spokes5952 := FastIndex.chunk spokes5952
theorem size_spokes5984 : spokes5984.length = 32 := rfl
noncomputable def idx_spokes5984 := FastIndex.chunk spokes5984
noncomputable def schedules_5952_64 : List Schedule := spokes5952 ++ spokes5984
theorem size_schedules_5952_64 : schedules_5952_64.length = 64 := by simp only [schedules_5952_64, List.length_append, size_spokes5952, size_spokes5984]
noncomputable def idx_schedules_5952_64 := FastIndex.append idx_spokes5952 idx_spokes5984 32 size_spokes5952
noncomputable def schedules_5888_128 : List Schedule := schedules_5888_64 ++ schedules_5952_64
theorem size_schedules_5888_128 : schedules_5888_128.length = 128 := by simp only [schedules_5888_128, List.length_append, size_schedules_5888_64, size_schedules_5952_64]
noncomputable def idx_schedules_5888_128 := FastIndex.append idx_schedules_5888_64 idx_schedules_5952_64 64 size_schedules_5888_64
theorem size_spokes6016 : spokes6016.length = 32 := rfl
noncomputable def idx_spokes6016 := FastIndex.chunk spokes6016
theorem size_spokes6048 : spokes6048.length = 32 := rfl
noncomputable def idx_spokes6048 := FastIndex.chunk spokes6048
noncomputable def schedules_6016_64 : List Schedule := spokes6016 ++ spokes6048
theorem size_schedules_6016_64 : schedules_6016_64.length = 64 := by simp only [schedules_6016_64, List.length_append, size_spokes6016, size_spokes6048]
noncomputable def idx_schedules_6016_64 := FastIndex.append idx_spokes6016 idx_spokes6048 32 size_spokes6016
theorem size_spokes6080 : spokes6080.length = 32 := rfl
noncomputable def idx_spokes6080 := FastIndex.chunk spokes6080
theorem size_spokes6112 : spokes6112.length = 32 := rfl
noncomputable def idx_spokes6112 := FastIndex.chunk spokes6112
noncomputable def schedules_6080_64 : List Schedule := spokes6080 ++ spokes6112
theorem size_schedules_6080_64 : schedules_6080_64.length = 64 := by simp only [schedules_6080_64, List.length_append, size_spokes6080, size_spokes6112]
noncomputable def idx_schedules_6080_64 := FastIndex.append idx_spokes6080 idx_spokes6112 32 size_spokes6080
noncomputable def schedules_6016_128 : List Schedule := schedules_6016_64 ++ schedules_6080_64
theorem size_schedules_6016_128 : schedules_6016_128.length = 128 := by simp only [schedules_6016_128, List.length_append, size_schedules_6016_64, size_schedules_6080_64]
noncomputable def idx_schedules_6016_128 := FastIndex.append idx_schedules_6016_64 idx_schedules_6080_64 64 size_schedules_6016_64
noncomputable def schedules_5888_256 : List Schedule := schedules_5888_128 ++ schedules_6016_128
theorem size_schedules_5888_256 : schedules_5888_256.length = 256 := by simp only [schedules_5888_256, List.length_append, size_schedules_5888_128, size_schedules_6016_128]
noncomputable def idx_schedules_5888_256 := FastIndex.append idx_schedules_5888_128 idx_schedules_6016_128 128 size_schedules_5888_128
noncomputable def schedules_5632_512 : List Schedule := schedules_5632_256 ++ schedules_5888_256
theorem size_schedules_5632_512 : schedules_5632_512.length = 512 := by simp only [schedules_5632_512, List.length_append, size_schedules_5632_256, size_schedules_5888_256]
noncomputable def idx_schedules_5632_512 := FastIndex.append idx_schedules_5632_256 idx_schedules_5888_256 256 size_schedules_5632_256
noncomputable def schedules_5120_1024 : List Schedule := schedules_5120_512 ++ schedules_5632_512
theorem size_schedules_5120_1024 : schedules_5120_1024.length = 1024 := by simp only [schedules_5120_1024, List.length_append, size_schedules_5120_512, size_schedules_5632_512]
noncomputable def idx_schedules_5120_1024 := FastIndex.append idx_schedules_5120_512 idx_schedules_5632_512 512 size_schedules_5120_512
noncomputable def schedules_4096_2048 : List Schedule := schedules_4096_1024 ++ schedules_5120_1024
theorem size_schedules_4096_2048 : schedules_4096_2048.length = 2048 := by simp only [schedules_4096_2048, List.length_append, size_schedules_4096_1024, size_schedules_5120_1024]
noncomputable def idx_schedules_4096_2048 := FastIndex.append idx_schedules_4096_1024 idx_schedules_5120_1024 1024 size_schedules_4096_1024
theorem size_spokes6144 : spokes6144.length = 32 := rfl
noncomputable def idx_spokes6144 := FastIndex.chunk spokes6144
theorem size_spokes6176 : spokes6176.length = 32 := rfl
noncomputable def idx_spokes6176 := FastIndex.chunk spokes6176
noncomputable def schedules_6144_64 : List Schedule := spokes6144 ++ spokes6176
theorem size_schedules_6144_64 : schedules_6144_64.length = 64 := by simp only [schedules_6144_64, List.length_append, size_spokes6144, size_spokes6176]
noncomputable def idx_schedules_6144_64 := FastIndex.append idx_spokes6144 idx_spokes6176 32 size_spokes6144
theorem size_spokes6208 : spokes6208.length = 32 := rfl
noncomputable def idx_spokes6208 := FastIndex.chunk spokes6208
theorem size_spokes6240 : spokes6240.length = 32 := rfl
noncomputable def idx_spokes6240 := FastIndex.chunk spokes6240
noncomputable def schedules_6208_64 : List Schedule := spokes6208 ++ spokes6240
theorem size_schedules_6208_64 : schedules_6208_64.length = 64 := by simp only [schedules_6208_64, List.length_append, size_spokes6208, size_spokes6240]
noncomputable def idx_schedules_6208_64 := FastIndex.append idx_spokes6208 idx_spokes6240 32 size_spokes6208
noncomputable def schedules_6144_128 : List Schedule := schedules_6144_64 ++ schedules_6208_64
theorem size_schedules_6144_128 : schedules_6144_128.length = 128 := by simp only [schedules_6144_128, List.length_append, size_schedules_6144_64, size_schedules_6208_64]
noncomputable def idx_schedules_6144_128 := FastIndex.append idx_schedules_6144_64 idx_schedules_6208_64 64 size_schedules_6144_64
theorem size_spokes6272 : spokes6272.length = 32 := rfl
noncomputable def idx_spokes6272 := FastIndex.chunk spokes6272
theorem size_spokes6304 : spokes6304.length = 32 := rfl
noncomputable def idx_spokes6304 := FastIndex.chunk spokes6304
noncomputable def schedules_6272_64 : List Schedule := spokes6272 ++ spokes6304
theorem size_schedules_6272_64 : schedules_6272_64.length = 64 := by simp only [schedules_6272_64, List.length_append, size_spokes6272, size_spokes6304]
noncomputable def idx_schedules_6272_64 := FastIndex.append idx_spokes6272 idx_spokes6304 32 size_spokes6272
theorem size_spokes6336 : spokes6336.length = 32 := rfl
noncomputable def idx_spokes6336 := FastIndex.chunk spokes6336
theorem size_spokes6368 : spokes6368.length = 32 := rfl
noncomputable def idx_spokes6368 := FastIndex.chunk spokes6368
noncomputable def schedules_6336_64 : List Schedule := spokes6336 ++ spokes6368
theorem size_schedules_6336_64 : schedules_6336_64.length = 64 := by simp only [schedules_6336_64, List.length_append, size_spokes6336, size_spokes6368]
noncomputable def idx_schedules_6336_64 := FastIndex.append idx_spokes6336 idx_spokes6368 32 size_spokes6336
noncomputable def schedules_6272_128 : List Schedule := schedules_6272_64 ++ schedules_6336_64
theorem size_schedules_6272_128 : schedules_6272_128.length = 128 := by simp only [schedules_6272_128, List.length_append, size_schedules_6272_64, size_schedules_6336_64]
noncomputable def idx_schedules_6272_128 := FastIndex.append idx_schedules_6272_64 idx_schedules_6336_64 64 size_schedules_6272_64
noncomputable def schedules_6144_256 : List Schedule := schedules_6144_128 ++ schedules_6272_128
theorem size_schedules_6144_256 : schedules_6144_256.length = 256 := by simp only [schedules_6144_256, List.length_append, size_schedules_6144_128, size_schedules_6272_128]
noncomputable def idx_schedules_6144_256 := FastIndex.append idx_schedules_6144_128 idx_schedules_6272_128 128 size_schedules_6144_128
theorem size_spokes6400 : spokes6400.length = 32 := rfl
noncomputable def idx_spokes6400 := FastIndex.chunk spokes6400
theorem size_spokes6432 : spokes6432.length = 32 := rfl
noncomputable def idx_spokes6432 := FastIndex.chunk spokes6432
noncomputable def schedules_6400_64 : List Schedule := spokes6400 ++ spokes6432
theorem size_schedules_6400_64 : schedules_6400_64.length = 64 := by simp only [schedules_6400_64, List.length_append, size_spokes6400, size_spokes6432]
noncomputable def idx_schedules_6400_64 := FastIndex.append idx_spokes6400 idx_spokes6432 32 size_spokes6400
theorem size_spokes6464 : spokes6464.length = 32 := rfl
noncomputable def idx_spokes6464 := FastIndex.chunk spokes6464
theorem size_spokes6496 : spokes6496.length = 32 := rfl
noncomputable def idx_spokes6496 := FastIndex.chunk spokes6496
noncomputable def schedules_6464_64 : List Schedule := spokes6464 ++ spokes6496
theorem size_schedules_6464_64 : schedules_6464_64.length = 64 := by simp only [schedules_6464_64, List.length_append, size_spokes6464, size_spokes6496]
noncomputable def idx_schedules_6464_64 := FastIndex.append idx_spokes6464 idx_spokes6496 32 size_spokes6464
noncomputable def schedules_6400_128 : List Schedule := schedules_6400_64 ++ schedules_6464_64
theorem size_schedules_6400_128 : schedules_6400_128.length = 128 := by simp only [schedules_6400_128, List.length_append, size_schedules_6400_64, size_schedules_6464_64]
noncomputable def idx_schedules_6400_128 := FastIndex.append idx_schedules_6400_64 idx_schedules_6464_64 64 size_schedules_6400_64
theorem size_spokes6528 : spokes6528.length = 32 := rfl
noncomputable def idx_spokes6528 := FastIndex.chunk spokes6528
theorem size_spokes6560 : spokes6560.length = 32 := rfl
noncomputable def idx_spokes6560 := FastIndex.chunk spokes6560
noncomputable def schedules_6528_64 : List Schedule := spokes6528 ++ spokes6560
theorem size_schedules_6528_64 : schedules_6528_64.length = 64 := by simp only [schedules_6528_64, List.length_append, size_spokes6528, size_spokes6560]
noncomputable def idx_schedules_6528_64 := FastIndex.append idx_spokes6528 idx_spokes6560 32 size_spokes6528
theorem size_spokes6592 : spokes6592.length = 32 := rfl
noncomputable def idx_spokes6592 := FastIndex.chunk spokes6592
theorem size_spokes6624 : spokes6624.length = 32 := rfl
noncomputable def idx_spokes6624 := FastIndex.chunk spokes6624
noncomputable def schedules_6592_64 : List Schedule := spokes6592 ++ spokes6624
theorem size_schedules_6592_64 : schedules_6592_64.length = 64 := by simp only [schedules_6592_64, List.length_append, size_spokes6592, size_spokes6624]
noncomputable def idx_schedules_6592_64 := FastIndex.append idx_spokes6592 idx_spokes6624 32 size_spokes6592
noncomputable def schedules_6528_128 : List Schedule := schedules_6528_64 ++ schedules_6592_64
theorem size_schedules_6528_128 : schedules_6528_128.length = 128 := by simp only [schedules_6528_128, List.length_append, size_schedules_6528_64, size_schedules_6592_64]
noncomputable def idx_schedules_6528_128 := FastIndex.append idx_schedules_6528_64 idx_schedules_6592_64 64 size_schedules_6528_64
noncomputable def schedules_6400_256 : List Schedule := schedules_6400_128 ++ schedules_6528_128
theorem size_schedules_6400_256 : schedules_6400_256.length = 256 := by simp only [schedules_6400_256, List.length_append, size_schedules_6400_128, size_schedules_6528_128]
noncomputable def idx_schedules_6400_256 := FastIndex.append idx_schedules_6400_128 idx_schedules_6528_128 128 size_schedules_6400_128
noncomputable def schedules_6144_512 : List Schedule := schedules_6144_256 ++ schedules_6400_256
theorem size_schedules_6144_512 : schedules_6144_512.length = 512 := by simp only [schedules_6144_512, List.length_append, size_schedules_6144_256, size_schedules_6400_256]
noncomputable def idx_schedules_6144_512 := FastIndex.append idx_schedules_6144_256 idx_schedules_6400_256 256 size_schedules_6144_256
theorem size_spokes6656 : spokes6656.length = 32 := rfl
noncomputable def idx_spokes6656 := FastIndex.chunk spokes6656
theorem size_spokes6688 : spokes6688.length = 32 := rfl
noncomputable def idx_spokes6688 := FastIndex.chunk spokes6688
noncomputable def schedules_6656_64 : List Schedule := spokes6656 ++ spokes6688
theorem size_schedules_6656_64 : schedules_6656_64.length = 64 := by simp only [schedules_6656_64, List.length_append, size_spokes6656, size_spokes6688]
noncomputable def idx_schedules_6656_64 := FastIndex.append idx_spokes6656 idx_spokes6688 32 size_spokes6656
theorem size_spokes6720 : spokes6720.length = 32 := rfl
noncomputable def idx_spokes6720 := FastIndex.chunk spokes6720
theorem size_spokes6752 : spokes6752.length = 32 := rfl
noncomputable def idx_spokes6752 := FastIndex.chunk spokes6752
noncomputable def schedules_6720_64 : List Schedule := spokes6720 ++ spokes6752
theorem size_schedules_6720_64 : schedules_6720_64.length = 64 := by simp only [schedules_6720_64, List.length_append, size_spokes6720, size_spokes6752]
noncomputable def idx_schedules_6720_64 := FastIndex.append idx_spokes6720 idx_spokes6752 32 size_spokes6720
noncomputable def schedules_6656_128 : List Schedule := schedules_6656_64 ++ schedules_6720_64
theorem size_schedules_6656_128 : schedules_6656_128.length = 128 := by simp only [schedules_6656_128, List.length_append, size_schedules_6656_64, size_schedules_6720_64]
noncomputable def idx_schedules_6656_128 := FastIndex.append idx_schedules_6656_64 idx_schedules_6720_64 64 size_schedules_6656_64
theorem size_spokes6784 : spokes6784.length = 32 := rfl
noncomputable def idx_spokes6784 := FastIndex.chunk spokes6784
theorem size_spokes6816 : spokes6816.length = 32 := rfl
noncomputable def idx_spokes6816 := FastIndex.chunk spokes6816
noncomputable def schedules_6784_64 : List Schedule := spokes6784 ++ spokes6816
theorem size_schedules_6784_64 : schedules_6784_64.length = 64 := by simp only [schedules_6784_64, List.length_append, size_spokes6784, size_spokes6816]
noncomputable def idx_schedules_6784_64 := FastIndex.append idx_spokes6784 idx_spokes6816 32 size_spokes6784
theorem size_spokes6848 : spokes6848.length = 32 := rfl
noncomputable def idx_spokes6848 := FastIndex.chunk spokes6848
theorem size_spokes6880 : spokes6880.length = 32 := rfl
noncomputable def idx_spokes6880 := FastIndex.chunk spokes6880
noncomputable def schedules_6848_64 : List Schedule := spokes6848 ++ spokes6880
theorem size_schedules_6848_64 : schedules_6848_64.length = 64 := by simp only [schedules_6848_64, List.length_append, size_spokes6848, size_spokes6880]
noncomputable def idx_schedules_6848_64 := FastIndex.append idx_spokes6848 idx_spokes6880 32 size_spokes6848
noncomputable def schedules_6784_128 : List Schedule := schedules_6784_64 ++ schedules_6848_64
theorem size_schedules_6784_128 : schedules_6784_128.length = 128 := by simp only [schedules_6784_128, List.length_append, size_schedules_6784_64, size_schedules_6848_64]
noncomputable def idx_schedules_6784_128 := FastIndex.append idx_schedules_6784_64 idx_schedules_6848_64 64 size_schedules_6784_64
noncomputable def schedules_6656_256 : List Schedule := schedules_6656_128 ++ schedules_6784_128
theorem size_schedules_6656_256 : schedules_6656_256.length = 256 := by simp only [schedules_6656_256, List.length_append, size_schedules_6656_128, size_schedules_6784_128]
noncomputable def idx_schedules_6656_256 := FastIndex.append idx_schedules_6656_128 idx_schedules_6784_128 128 size_schedules_6656_128
theorem size_spokes6912 : spokes6912.length = 32 := rfl
noncomputable def idx_spokes6912 := FastIndex.chunk spokes6912
theorem size_spokes6944 : spokes6944.length = 32 := rfl
noncomputable def idx_spokes6944 := FastIndex.chunk spokes6944
noncomputable def schedules_6912_64 : List Schedule := spokes6912 ++ spokes6944
theorem size_schedules_6912_64 : schedules_6912_64.length = 64 := by simp only [schedules_6912_64, List.length_append, size_spokes6912, size_spokes6944]
noncomputable def idx_schedules_6912_64 := FastIndex.append idx_spokes6912 idx_spokes6944 32 size_spokes6912
theorem size_spokes6976 : spokes6976.length = 32 := rfl
noncomputable def idx_spokes6976 := FastIndex.chunk spokes6976
theorem size_spokes7008 : spokes7008.length = 32 := rfl
noncomputable def idx_spokes7008 := FastIndex.chunk spokes7008
noncomputable def schedules_6976_64 : List Schedule := spokes6976 ++ spokes7008
theorem size_schedules_6976_64 : schedules_6976_64.length = 64 := by simp only [schedules_6976_64, List.length_append, size_spokes6976, size_spokes7008]
noncomputable def idx_schedules_6976_64 := FastIndex.append idx_spokes6976 idx_spokes7008 32 size_spokes6976
noncomputable def schedules_6912_128 : List Schedule := schedules_6912_64 ++ schedules_6976_64
theorem size_schedules_6912_128 : schedules_6912_128.length = 128 := by simp only [schedules_6912_128, List.length_append, size_schedules_6912_64, size_schedules_6976_64]
noncomputable def idx_schedules_6912_128 := FastIndex.append idx_schedules_6912_64 idx_schedules_6976_64 64 size_schedules_6912_64
theorem size_spokes7040 : spokes7040.length = 32 := rfl
noncomputable def idx_spokes7040 := FastIndex.chunk spokes7040
theorem size_spokes7072 : spokes7072.length = 32 := rfl
noncomputable def idx_spokes7072 := FastIndex.chunk spokes7072
noncomputable def schedules_7040_64 : List Schedule := spokes7040 ++ spokes7072
theorem size_schedules_7040_64 : schedules_7040_64.length = 64 := by simp only [schedules_7040_64, List.length_append, size_spokes7040, size_spokes7072]
noncomputable def idx_schedules_7040_64 := FastIndex.append idx_spokes7040 idx_spokes7072 32 size_spokes7040
theorem size_spokes7104 : spokes7104.length = 32 := rfl
noncomputable def idx_spokes7104 := FastIndex.chunk spokes7104
theorem size_spokes7136 : spokes7136.length = 32 := rfl
noncomputable def idx_spokes7136 := FastIndex.chunk spokes7136
noncomputable def schedules_7104_64 : List Schedule := spokes7104 ++ spokes7136
theorem size_schedules_7104_64 : schedules_7104_64.length = 64 := by simp only [schedules_7104_64, List.length_append, size_spokes7104, size_spokes7136]
noncomputable def idx_schedules_7104_64 := FastIndex.append idx_spokes7104 idx_spokes7136 32 size_spokes7104
noncomputable def schedules_7040_128 : List Schedule := schedules_7040_64 ++ schedules_7104_64
theorem size_schedules_7040_128 : schedules_7040_128.length = 128 := by simp only [schedules_7040_128, List.length_append, size_schedules_7040_64, size_schedules_7104_64]
noncomputable def idx_schedules_7040_128 := FastIndex.append idx_schedules_7040_64 idx_schedules_7104_64 64 size_schedules_7040_64
noncomputable def schedules_6912_256 : List Schedule := schedules_6912_128 ++ schedules_7040_128
theorem size_schedules_6912_256 : schedules_6912_256.length = 256 := by simp only [schedules_6912_256, List.length_append, size_schedules_6912_128, size_schedules_7040_128]
noncomputable def idx_schedules_6912_256 := FastIndex.append idx_schedules_6912_128 idx_schedules_7040_128 128 size_schedules_6912_128
noncomputable def schedules_6656_512 : List Schedule := schedules_6656_256 ++ schedules_6912_256
theorem size_schedules_6656_512 : schedules_6656_512.length = 512 := by simp only [schedules_6656_512, List.length_append, size_schedules_6656_256, size_schedules_6912_256]
noncomputable def idx_schedules_6656_512 := FastIndex.append idx_schedules_6656_256 idx_schedules_6912_256 256 size_schedules_6656_256
noncomputable def schedules_6144_1024 : List Schedule := schedules_6144_512 ++ schedules_6656_512
theorem size_schedules_6144_1024 : schedules_6144_1024.length = 1024 := by simp only [schedules_6144_1024, List.length_append, size_schedules_6144_512, size_schedules_6656_512]
noncomputable def idx_schedules_6144_1024 := FastIndex.append idx_schedules_6144_512 idx_schedules_6656_512 512 size_schedules_6144_512
theorem size_spokes7168 : spokes7168.length = 32 := rfl
noncomputable def idx_spokes7168 := FastIndex.chunk spokes7168
theorem size_spokes7200 : spokes7200.length = 32 := rfl
noncomputable def idx_spokes7200 := FastIndex.chunk spokes7200
noncomputable def schedules_7168_64 : List Schedule := spokes7168 ++ spokes7200
theorem size_schedules_7168_64 : schedules_7168_64.length = 64 := by simp only [schedules_7168_64, List.length_append, size_spokes7168, size_spokes7200]
noncomputable def idx_schedules_7168_64 := FastIndex.append idx_spokes7168 idx_spokes7200 32 size_spokes7168
theorem size_spokes7232 : spokes7232.length = 32 := rfl
noncomputable def idx_spokes7232 := FastIndex.chunk spokes7232
theorem size_spokes7264 : spokes7264.length = 32 := rfl
noncomputable def idx_spokes7264 := FastIndex.chunk spokes7264
noncomputable def schedules_7232_64 : List Schedule := spokes7232 ++ spokes7264
theorem size_schedules_7232_64 : schedules_7232_64.length = 64 := by simp only [schedules_7232_64, List.length_append, size_spokes7232, size_spokes7264]
noncomputable def idx_schedules_7232_64 := FastIndex.append idx_spokes7232 idx_spokes7264 32 size_spokes7232
noncomputable def schedules_7168_128 : List Schedule := schedules_7168_64 ++ schedules_7232_64
theorem size_schedules_7168_128 : schedules_7168_128.length = 128 := by simp only [schedules_7168_128, List.length_append, size_schedules_7168_64, size_schedules_7232_64]
noncomputable def idx_schedules_7168_128 := FastIndex.append idx_schedules_7168_64 idx_schedules_7232_64 64 size_schedules_7168_64
theorem size_spokes7296 : spokes7296.length = 32 := rfl
noncomputable def idx_spokes7296 := FastIndex.chunk spokes7296
theorem size_spokes7328 : spokes7328.length = 32 := rfl
noncomputable def idx_spokes7328 := FastIndex.chunk spokes7328
noncomputable def schedules_7296_64 : List Schedule := spokes7296 ++ spokes7328
theorem size_schedules_7296_64 : schedules_7296_64.length = 64 := by simp only [schedules_7296_64, List.length_append, size_spokes7296, size_spokes7328]
noncomputable def idx_schedules_7296_64 := FastIndex.append idx_spokes7296 idx_spokes7328 32 size_spokes7296
theorem size_spokes7360 : spokes7360.length = 32 := rfl
noncomputable def idx_spokes7360 := FastIndex.chunk spokes7360
theorem size_spokes7392 : spokes7392.length = 32 := rfl
noncomputable def idx_spokes7392 := FastIndex.chunk spokes7392
noncomputable def schedules_7360_64 : List Schedule := spokes7360 ++ spokes7392
theorem size_schedules_7360_64 : schedules_7360_64.length = 64 := by simp only [schedules_7360_64, List.length_append, size_spokes7360, size_spokes7392]
noncomputable def idx_schedules_7360_64 := FastIndex.append idx_spokes7360 idx_spokes7392 32 size_spokes7360
noncomputable def schedules_7296_128 : List Schedule := schedules_7296_64 ++ schedules_7360_64
theorem size_schedules_7296_128 : schedules_7296_128.length = 128 := by simp only [schedules_7296_128, List.length_append, size_schedules_7296_64, size_schedules_7360_64]
noncomputable def idx_schedules_7296_128 := FastIndex.append idx_schedules_7296_64 idx_schedules_7360_64 64 size_schedules_7296_64
noncomputable def schedules_7168_256 : List Schedule := schedules_7168_128 ++ schedules_7296_128
theorem size_schedules_7168_256 : schedules_7168_256.length = 256 := by simp only [schedules_7168_256, List.length_append, size_schedules_7168_128, size_schedules_7296_128]
noncomputable def idx_schedules_7168_256 := FastIndex.append idx_schedules_7168_128 idx_schedules_7296_128 128 size_schedules_7168_128
theorem size_spokes7424 : spokes7424.length = 32 := rfl
noncomputable def idx_spokes7424 := FastIndex.chunk spokes7424
theorem size_spokes7456 : spokes7456.length = 32 := rfl
noncomputable def idx_spokes7456 := FastIndex.chunk spokes7456
noncomputable def schedules_7424_64 : List Schedule := spokes7424 ++ spokes7456
theorem size_schedules_7424_64 : schedules_7424_64.length = 64 := by simp only [schedules_7424_64, List.length_append, size_spokes7424, size_spokes7456]
noncomputable def idx_schedules_7424_64 := FastIndex.append idx_spokes7424 idx_spokes7456 32 size_spokes7424
theorem size_spokes7488 : spokes7488.length = 32 := rfl
noncomputable def idx_spokes7488 := FastIndex.chunk spokes7488
theorem size_spokes7520 : spokes7520.length = 32 := rfl
noncomputable def idx_spokes7520 := FastIndex.chunk spokes7520
noncomputable def schedules_7488_64 : List Schedule := spokes7488 ++ spokes7520
theorem size_schedules_7488_64 : schedules_7488_64.length = 64 := by simp only [schedules_7488_64, List.length_append, size_spokes7488, size_spokes7520]
noncomputable def idx_schedules_7488_64 := FastIndex.append idx_spokes7488 idx_spokes7520 32 size_spokes7488
noncomputable def schedules_7424_128 : List Schedule := schedules_7424_64 ++ schedules_7488_64
theorem size_schedules_7424_128 : schedules_7424_128.length = 128 := by simp only [schedules_7424_128, List.length_append, size_schedules_7424_64, size_schedules_7488_64]
noncomputable def idx_schedules_7424_128 := FastIndex.append idx_schedules_7424_64 idx_schedules_7488_64 64 size_schedules_7424_64
theorem size_spokes7552 : spokes7552.length = 32 := rfl
noncomputable def idx_spokes7552 := FastIndex.chunk spokes7552
theorem size_spokes7584 : spokes7584.length = 32 := rfl
noncomputable def idx_spokes7584 := FastIndex.chunk spokes7584
noncomputable def schedules_7552_64 : List Schedule := spokes7552 ++ spokes7584
theorem size_schedules_7552_64 : schedules_7552_64.length = 64 := by simp only [schedules_7552_64, List.length_append, size_spokes7552, size_spokes7584]
noncomputable def idx_schedules_7552_64 := FastIndex.append idx_spokes7552 idx_spokes7584 32 size_spokes7552
theorem size_spokes7616 : spokes7616.length = 32 := rfl
noncomputable def idx_spokes7616 := FastIndex.chunk spokes7616
theorem size_spokes7648 : spokes7648.length = 32 := rfl
noncomputable def idx_spokes7648 := FastIndex.chunk spokes7648
noncomputable def schedules_7616_64 : List Schedule := spokes7616 ++ spokes7648
theorem size_schedules_7616_64 : schedules_7616_64.length = 64 := by simp only [schedules_7616_64, List.length_append, size_spokes7616, size_spokes7648]
noncomputable def idx_schedules_7616_64 := FastIndex.append idx_spokes7616 idx_spokes7648 32 size_spokes7616
noncomputable def schedules_7552_128 : List Schedule := schedules_7552_64 ++ schedules_7616_64
theorem size_schedules_7552_128 : schedules_7552_128.length = 128 := by simp only [schedules_7552_128, List.length_append, size_schedules_7552_64, size_schedules_7616_64]
noncomputable def idx_schedules_7552_128 := FastIndex.append idx_schedules_7552_64 idx_schedules_7616_64 64 size_schedules_7552_64
noncomputable def schedules_7424_256 : List Schedule := schedules_7424_128 ++ schedules_7552_128
theorem size_schedules_7424_256 : schedules_7424_256.length = 256 := by simp only [schedules_7424_256, List.length_append, size_schedules_7424_128, size_schedules_7552_128]
noncomputable def idx_schedules_7424_256 := FastIndex.append idx_schedules_7424_128 idx_schedules_7552_128 128 size_schedules_7424_128
noncomputable def schedules_7168_512 : List Schedule := schedules_7168_256 ++ schedules_7424_256
theorem size_schedules_7168_512 : schedules_7168_512.length = 512 := by simp only [schedules_7168_512, List.length_append, size_schedules_7168_256, size_schedules_7424_256]
noncomputable def idx_schedules_7168_512 := FastIndex.append idx_schedules_7168_256 idx_schedules_7424_256 256 size_schedules_7168_256
theorem size_spokes7680 : spokes7680.length = 32 := rfl
noncomputable def idx_spokes7680 := FastIndex.chunk spokes7680
theorem size_spokes7712 : spokes7712.length = 32 := rfl
noncomputable def idx_spokes7712 := FastIndex.chunk spokes7712
noncomputable def schedules_7680_64 : List Schedule := spokes7680 ++ spokes7712
theorem size_schedules_7680_64 : schedules_7680_64.length = 64 := by simp only [schedules_7680_64, List.length_append, size_spokes7680, size_spokes7712]
noncomputable def idx_schedules_7680_64 := FastIndex.append idx_spokes7680 idx_spokes7712 32 size_spokes7680
theorem size_spokes7744 : spokes7744.length = 32 := rfl
noncomputable def idx_spokes7744 := FastIndex.chunk spokes7744
theorem size_spokes7776 : spokes7776.length = 32 := rfl
noncomputable def idx_spokes7776 := FastIndex.chunk spokes7776
noncomputable def schedules_7744_64 : List Schedule := spokes7744 ++ spokes7776
theorem size_schedules_7744_64 : schedules_7744_64.length = 64 := by simp only [schedules_7744_64, List.length_append, size_spokes7744, size_spokes7776]
noncomputable def idx_schedules_7744_64 := FastIndex.append idx_spokes7744 idx_spokes7776 32 size_spokes7744
noncomputable def schedules_7680_128 : List Schedule := schedules_7680_64 ++ schedules_7744_64
theorem size_schedules_7680_128 : schedules_7680_128.length = 128 := by simp only [schedules_7680_128, List.length_append, size_schedules_7680_64, size_schedules_7744_64]
noncomputable def idx_schedules_7680_128 := FastIndex.append idx_schedules_7680_64 idx_schedules_7744_64 64 size_schedules_7680_64
theorem size_spokes7808 : spokes7808.length = 32 := rfl
noncomputable def idx_spokes7808 := FastIndex.chunk spokes7808
theorem size_spokes7840 : spokes7840.length = 32 := rfl
noncomputable def idx_spokes7840 := FastIndex.chunk spokes7840
noncomputable def schedules_7808_64 : List Schedule := spokes7808 ++ spokes7840
theorem size_schedules_7808_64 : schedules_7808_64.length = 64 := by simp only [schedules_7808_64, List.length_append, size_spokes7808, size_spokes7840]
noncomputable def idx_schedules_7808_64 := FastIndex.append idx_spokes7808 idx_spokes7840 32 size_spokes7808
theorem size_spokes7872 : spokes7872.length = 32 := rfl
noncomputable def idx_spokes7872 := FastIndex.chunk spokes7872
theorem size_spokes7904 : spokes7904.length = 32 := rfl
noncomputable def idx_spokes7904 := FastIndex.chunk spokes7904
noncomputable def schedules_7872_64 : List Schedule := spokes7872 ++ spokes7904
theorem size_schedules_7872_64 : schedules_7872_64.length = 64 := by simp only [schedules_7872_64, List.length_append, size_spokes7872, size_spokes7904]
noncomputable def idx_schedules_7872_64 := FastIndex.append idx_spokes7872 idx_spokes7904 32 size_spokes7872
noncomputable def schedules_7808_128 : List Schedule := schedules_7808_64 ++ schedules_7872_64
theorem size_schedules_7808_128 : schedules_7808_128.length = 128 := by simp only [schedules_7808_128, List.length_append, size_schedules_7808_64, size_schedules_7872_64]
noncomputable def idx_schedules_7808_128 := FastIndex.append idx_schedules_7808_64 idx_schedules_7872_64 64 size_schedules_7808_64
noncomputable def schedules_7680_256 : List Schedule := schedules_7680_128 ++ schedules_7808_128
theorem size_schedules_7680_256 : schedules_7680_256.length = 256 := by simp only [schedules_7680_256, List.length_append, size_schedules_7680_128, size_schedules_7808_128]
noncomputable def idx_schedules_7680_256 := FastIndex.append idx_schedules_7680_128 idx_schedules_7808_128 128 size_schedules_7680_128
theorem size_spokes7936 : spokes7936.length = 32 := rfl
noncomputable def idx_spokes7936 := FastIndex.chunk spokes7936
theorem size_spokes7968 : spokes7968.length = 32 := rfl
noncomputable def idx_spokes7968 := FastIndex.chunk spokes7968
noncomputable def schedules_7936_64 : List Schedule := spokes7936 ++ spokes7968
theorem size_schedules_7936_64 : schedules_7936_64.length = 64 := by simp only [schedules_7936_64, List.length_append, size_spokes7936, size_spokes7968]
noncomputable def idx_schedules_7936_64 := FastIndex.append idx_spokes7936 idx_spokes7968 32 size_spokes7936
theorem size_spokes8000 : spokes8000.length = 32 := rfl
noncomputable def idx_spokes8000 := FastIndex.chunk spokes8000
theorem size_spokes8032 : spokes8032.length = 32 := rfl
noncomputable def idx_spokes8032 := FastIndex.chunk spokes8032
noncomputable def schedules_8000_64 : List Schedule := spokes8000 ++ spokes8032
theorem size_schedules_8000_64 : schedules_8000_64.length = 64 := by simp only [schedules_8000_64, List.length_append, size_spokes8000, size_spokes8032]
noncomputable def idx_schedules_8000_64 := FastIndex.append idx_spokes8000 idx_spokes8032 32 size_spokes8000
noncomputable def schedules_7936_128 : List Schedule := schedules_7936_64 ++ schedules_8000_64
theorem size_schedules_7936_128 : schedules_7936_128.length = 128 := by simp only [schedules_7936_128, List.length_append, size_schedules_7936_64, size_schedules_8000_64]
noncomputable def idx_schedules_7936_128 := FastIndex.append idx_schedules_7936_64 idx_schedules_8000_64 64 size_schedules_7936_64
theorem size_spokes8064 : spokes8064.length = 32 := rfl
noncomputable def idx_spokes8064 := FastIndex.chunk spokes8064
theorem size_spokes8096 : spokes8096.length = 32 := rfl
noncomputable def idx_spokes8096 := FastIndex.chunk spokes8096
noncomputable def schedules_8064_64 : List Schedule := spokes8064 ++ spokes8096
theorem size_schedules_8064_64 : schedules_8064_64.length = 64 := by simp only [schedules_8064_64, List.length_append, size_spokes8064, size_spokes8096]
noncomputable def idx_schedules_8064_64 := FastIndex.append idx_spokes8064 idx_spokes8096 32 size_spokes8064
theorem size_spokes8128 : spokes8128.length = 32 := rfl
noncomputable def idx_spokes8128 := FastIndex.chunk spokes8128
theorem size_spokes8160 : spokes8160.length = 32 := rfl
noncomputable def idx_spokes8160 := FastIndex.chunk spokes8160
noncomputable def schedules_8128_64 : List Schedule := spokes8128 ++ spokes8160
theorem size_schedules_8128_64 : schedules_8128_64.length = 64 := by simp only [schedules_8128_64, List.length_append, size_spokes8128, size_spokes8160]
noncomputable def idx_schedules_8128_64 := FastIndex.append idx_spokes8128 idx_spokes8160 32 size_spokes8128
noncomputable def schedules_8064_128 : List Schedule := schedules_8064_64 ++ schedules_8128_64
theorem size_schedules_8064_128 : schedules_8064_128.length = 128 := by simp only [schedules_8064_128, List.length_append, size_schedules_8064_64, size_schedules_8128_64]
noncomputable def idx_schedules_8064_128 := FastIndex.append idx_schedules_8064_64 idx_schedules_8128_64 64 size_schedules_8064_64
noncomputable def schedules_7936_256 : List Schedule := schedules_7936_128 ++ schedules_8064_128
theorem size_schedules_7936_256 : schedules_7936_256.length = 256 := by simp only [schedules_7936_256, List.length_append, size_schedules_7936_128, size_schedules_8064_128]
noncomputable def idx_schedules_7936_256 := FastIndex.append idx_schedules_7936_128 idx_schedules_8064_128 128 size_schedules_7936_128
noncomputable def schedules_7680_512 : List Schedule := schedules_7680_256 ++ schedules_7936_256
theorem size_schedules_7680_512 : schedules_7680_512.length = 512 := by simp only [schedules_7680_512, List.length_append, size_schedules_7680_256, size_schedules_7936_256]
noncomputable def idx_schedules_7680_512 := FastIndex.append idx_schedules_7680_256 idx_schedules_7936_256 256 size_schedules_7680_256
noncomputable def schedules_7168_1024 : List Schedule := schedules_7168_512 ++ schedules_7680_512
theorem size_schedules_7168_1024 : schedules_7168_1024.length = 1024 := by simp only [schedules_7168_1024, List.length_append, size_schedules_7168_512, size_schedules_7680_512]
noncomputable def idx_schedules_7168_1024 := FastIndex.append idx_schedules_7168_512 idx_schedules_7680_512 512 size_schedules_7168_512
noncomputable def schedules_6144_2048 : List Schedule := schedules_6144_1024 ++ schedules_7168_1024
theorem size_schedules_6144_2048 : schedules_6144_2048.length = 2048 := by simp only [schedules_6144_2048, List.length_append, size_schedules_6144_1024, size_schedules_7168_1024]
noncomputable def idx_schedules_6144_2048 := FastIndex.append idx_schedules_6144_1024 idx_schedules_7168_1024 1024 size_schedules_6144_1024
noncomputable def schedules_4096_4096 : List Schedule := schedules_4096_2048 ++ schedules_6144_2048
theorem size_schedules_4096_4096 : schedules_4096_4096.length = 4096 := by simp only [schedules_4096_4096, List.length_append, size_schedules_4096_2048, size_schedules_6144_2048]
noncomputable def idx_schedules_4096_4096 := FastIndex.append idx_schedules_4096_2048 idx_schedules_6144_2048 2048 size_schedules_4096_2048
noncomputable def schedules_0_8192 : List Schedule := schedules_0_4096 ++ schedules_4096_4096
theorem size_schedules_0_8192 : schedules_0_8192.length = 8192 := by simp only [schedules_0_8192, List.length_append, size_schedules_0_4096, size_schedules_4096_4096]
noncomputable def idx_schedules_0_8192 := FastIndex.append idx_schedules_0_4096 idx_schedules_4096_4096 4096 size_schedules_0_4096
theorem size_spokes8192 : spokes8192.length = 8 := rfl
noncomputable def idx_spokes8192 := FastIndex.chunk spokes8192
noncomputable def schedules_0_8200 : List Schedule := schedules_0_8192 ++ spokes8192
theorem size_schedules_0_8200 : schedules_0_8200.length = 8200 := by simp only [schedules_0_8200, List.length_append, size_schedules_0_8192, size_spokes8192]
noncomputable def idx_schedules_0_8200 := FastIndex.append idx_schedules_0_8192 idx_spokes8192 8192 size_schedules_0_8192
theorem eq_schedules : idx_schedules_0_8200.data = schedules := rfl
open FastIndex

noncomputable def cachePatch (i : Fin 8202) : Trace.Patch :=
  if i.val < 8200 then (idx_patches_0_8200.lookup i.val).getD Plane.Small.triangle
  else if i.val = 8200 then Plane.Small.triangle else Plane.Small.square

noncomputable def cacheSchedule (i : Fin 8202) : Schedule :=
  if i.val < 8200 then (idx_schedules_0_8200.lookup i.val).getD ((3,0),[])
  else if i.val = 8200 then ((3,0),[(3,1),(3,2)]) else ((4,0),[(4,1),(4,2),(4,3)])

theorem cachePatch_eq (i : Fin 8202) : cachePatch i = catalogue i := by
  unfold cachePatch catalogue
  by_cases h : i.val < 8200
  · simp only [h, ite_true, dite_true]
    rw [Index.agrees, eq_patches, List.getElem?_eq_getElem (AllD.count.symm ▸ h)]
    rfl
  · simp [h]

theorem cacheSchedule_eq (i : Fin 8202) : cacheSchedule i = schedule i := by
  unfold cacheSchedule schedule
  by_cases h : i.val < 8200
  · simp only [h, ite_true, dite_true]
    rw [Index.agrees, eq_schedules, List.getElem?_eq_getElem (schedule_count.symm ▸ h)]
    rfl
  · simp [h]

def checkedRow (i : Fin 8202) (p : Trace.Patch) (s : Schedule)
    (hp : cachePatch i = p) (hs : cacheSchedule i = s) : ProbeRow :=
  ⟨i,p,s,(cachePatch_eq i).symm.trans hp,(cacheSchedule_eq i).symm.trans hs⟩

end DFlat.Cartwheel.Cover
