import DFlat.Orientation.Proof00
import DFlat.Orientation.Proof01
import DFlat.Orientation.Proof02
import DFlat.Orientation.Proof03
import DFlat.Orientation.Proof04
import DFlat.Orientation.Proof05
import DFlat.Orientation.Proof06
import DFlat.Orientation.Proof07
import DFlat.Orientation.Proof08
import DFlat.Orientation.Proof09
import DFlat.Orientation.Proof10
import DFlat.Orientation.Proof11
import DFlat.Orientation.Proof12
import DFlat.Orientation.Proof13
import DFlat.Orientation.Proof14
import DFlat.Orientation.Proof15
import DFlat.Orientation.Proof16
import DFlat.Orientation.Proof17
import DFlat.Orientation.Proof18
import DFlat.Orientation.Proof19
import DFlat.Orientation.Proof20
import DFlat.Orientation.Proof21
import DFlat.Orientation.Proof22
import DFlat.Orientation.Proof23
import DFlat.Orientation.Proof24
import DFlat.Orientation.Proof25
import DFlat.Orientation.Proof26
import DFlat.Orientation.Proof27
import DFlat.Orientation.Proof28
import DFlat.Orientation.Proof29
import DFlat.Orientation.Proof30
import DFlat.Orientation.Proof31
import DFlat.Orientation.Proof32
import DFlat.Orientation.Proof33
import DFlat.Orientation.Proof34
import DFlat.Orientation.Proof35
import DFlat.Orientation.Proof36
import DFlat.Orientation.Proof37
import DFlat.Orientation.Proof38
import DFlat.Orientation.Proof39
import DFlat.Orientation.Proof40
import DFlat.Orientation.Proof41
import DFlat.Orientation.Proof42
import DFlat.Orientation.Proof43
import DFlat.Orientation.Proof44
import DFlat.Orientation.Proof45
import DFlat.Orientation.Proof46
import DFlat.Orientation.Proof47
import DFlat.Orientation.Proof48
import DFlat.Orientation.Proof49
import DFlat.Orientation.Proof50
import DFlat.Orientation.Proof51
import DFlat.Orientation.Proof52
import DFlat.Orientation.Proof53
import DFlat.Orientation.Proof54
import DFlat.Orientation.Proof55
import DFlat.Orientation.Proof56
import DFlat.Orientation.Proof57
import DFlat.Orientation.Proof58
import DFlat.Orientation.Proof59
import DFlat.Orientation.Proof60
import DFlat.Orientation.Proof61
import DFlat.Orientation.Proof62
import DFlat.Orientation.Proof63
import DFlat.Orientation.Proof64

namespace DFlat.Orientation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

open Structure AllD
theorem verified : Valid patches catalogueRows schedules := (combine (combine (combine (combine (combine (combine (combine (combine (combine valid0 valid32) (combine valid64 valid96)) (combine (combine valid128 valid160) (combine valid192 valid224))) (combine (combine (combine valid256 valid288) (combine valid320 valid352)) (combine (combine valid384 valid416) (combine valid448 valid480)))) (combine (combine (combine (combine valid512 valid544) (combine valid576 valid608)) (combine (combine valid640 valid672) (combine valid704 valid736))) (combine (combine (combine valid768 valid800) (combine valid832 valid864)) (combine (combine valid896 valid928) (combine valid960 valid992))))) (combine (combine (combine (combine (combine valid1024 valid1056) (combine valid1088 valid1120)) (combine (combine valid1152 valid1184) (combine valid1216 valid1248))) (combine (combine (combine valid1280 valid1312) (combine valid1344 valid1376)) (combine (combine valid1408 valid1440) (combine valid1472 valid1504)))) (combine (combine (combine (combine valid1536 valid1568) (combine valid1600 valid1632)) (combine (combine valid1664 valid1696) (combine valid1728 valid1760))) (combine (combine (combine valid1792 valid1824) (combine valid1856 valid1888)) (combine (combine valid1920 valid1952) (combine valid1984 valid2016)))))) (combine (combine (combine (combine (combine (combine valid2048 valid2080) (combine valid2112 valid2144)) (combine (combine valid2176 valid2208) (combine valid2240 valid2272))) (combine (combine (combine valid2304 valid2336) (combine valid2368 valid2400)) (combine (combine valid2432 valid2464) (combine valid2496 valid2528)))) (combine (combine (combine (combine valid2560 valid2592) (combine valid2624 valid2656)) (combine (combine valid2688 valid2720) (combine valid2752 valid2784))) (combine (combine (combine valid2816 valid2848) (combine valid2880 valid2912)) (combine (combine valid2944 valid2976) (combine valid3008 valid3040))))) (combine (combine (combine (combine (combine valid3072 valid3104) (combine valid3136 valid3168)) (combine (combine valid3200 valid3232) (combine valid3264 valid3296))) (combine (combine (combine valid3328 valid3360) (combine valid3392 valid3424)) (combine (combine valid3456 valid3488) (combine valid3520 valid3552)))) (combine (combine (combine (combine valid3584 valid3616) (combine valid3648 valid3680)) (combine (combine valid3712 valid3744) (combine valid3776 valid3808))) (combine (combine (combine valid3840 valid3872) (combine valid3904 valid3936)) (combine (combine valid3968 valid4000) (combine valid4032 valid4064))))))) (combine (combine (combine (combine (combine (combine (combine valid4096 valid4128) (combine valid4160 valid4192)) (combine (combine valid4224 valid4256) (combine valid4288 valid4320))) (combine (combine (combine valid4352 valid4384) (combine valid4416 valid4448)) (combine (combine valid4480 valid4512) (combine valid4544 valid4576)))) (combine (combine (combine (combine valid4608 valid4640) (combine valid4672 valid4704)) (combine (combine valid4736 valid4768) (combine valid4800 valid4832))) (combine (combine (combine valid4864 valid4896) (combine valid4928 valid4960)) (combine (combine valid4992 valid5024) (combine valid5056 valid5088))))) (combine (combine (combine (combine (combine valid5120 valid5152) (combine valid5184 valid5216)) (combine (combine valid5248 valid5280) (combine valid5312 valid5344))) (combine (combine (combine valid5376 valid5408) (combine valid5440 valid5472)) (combine (combine valid5504 valid5536) (combine valid5568 valid5600)))) (combine (combine (combine (combine valid5632 valid5664) (combine valid5696 valid5728)) (combine (combine valid5760 valid5792) (combine valid5824 valid5856))) (combine (combine (combine valid5888 valid5920) (combine valid5952 valid5984)) (combine (combine valid6016 valid6048) (combine valid6080 valid6112)))))) (combine (combine (combine (combine (combine (combine valid6144 valid6176) (combine valid6208 valid6240)) (combine (combine valid6272 valid6304) (combine valid6336 valid6368))) (combine (combine (combine valid6400 valid6432) (combine valid6464 valid6496)) (combine (combine valid6528 valid6560) (combine valid6592 valid6624)))) (combine (combine (combine (combine valid6656 valid6688) (combine valid6720 valid6752)) (combine (combine valid6784 valid6816) (combine valid6848 valid6880))) (combine (combine (combine valid6912 valid6944) (combine valid6976 valid7008)) (combine (combine valid7040 valid7072) (combine valid7104 valid7136))))) (combine (combine (combine (combine (combine valid7168 valid7200) (combine valid7232 valid7264)) (combine (combine valid7296 valid7328) (combine valid7360 valid7392))) (combine (combine (combine valid7424 valid7456) (combine valid7488 valid7520)) (combine (combine valid7552 valid7584) (combine valid7616 valid7648)))) (combine (combine (combine (combine valid7680 valid7712) (combine valid7744 valid7776)) (combine (combine valid7808 valid7840) (combine valid7872 valid7904))) (combine (combine (combine valid7936 valid7968) (combine valid8000 valid8032)) (combine (combine valid8064 valid8096) (combine valid8128 valid8160)))))))) valid8192)

end DFlat.Orientation
