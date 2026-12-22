import DFlat.CutVertex.Run0
import DFlat.CutVertex.Run1
import DFlat.CutVertex.Run2
import DFlat.CutVertex.Run3
import DFlat.CutVertex.Run4
import DFlat.CutVertex.Run5
import DFlat.CutVertex.Run6
import DFlat.CutVertex.Run7
import DFlat.CutVertex.Run8
import DFlat.CutVertex.Run9
import DFlat.CutVertex.Run10
import DFlat.CutVertex.Run11
import DFlat.CutVertex.Run12
import DFlat.CutVertex.Run13
import DFlat.CutVertex.Run14
import DFlat.CutVertex.Run15
import DFlat.CutVertex.Run16
import ConfigurationBranch

namespace DFlat.CutVertex
open DFlat.Orientation DFlat.AllD DFlat.Structure
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem all_checked : All patches catalogueRows := (append (append (append (append (append (append (append (append (append ok0 ok32) (append ok64 ok96)) (append (append ok128 ok160) (append ok192 ok224))) (append (append (append ok256 ok288) (append ok320 ok352)) (append (append ok384 ok416) (append ok448 ok480)))) (append (append (append (append ok512 ok544) (append ok576 ok608)) (append (append ok640 ok672) (append ok704 ok736))) (append (append (append ok768 ok800) (append ok832 ok864)) (append (append ok896 ok928) (append ok960 ok992))))) (append (append (append (append (append ok1024 ok1056) (append ok1088 ok1120)) (append (append ok1152 ok1184) (append ok1216 ok1248))) (append (append (append ok1280 ok1312) (append ok1344 ok1376)) (append (append ok1408 ok1440) (append ok1472 ok1504)))) (append (append (append (append ok1536 ok1568) (append ok1600 ok1632)) (append (append ok1664 ok1696) (append ok1728 ok1760))) (append (append (append ok1792 ok1824) (append ok1856 ok1888)) (append (append ok1920 ok1952) (append ok1984 ok2016)))))) (append (append (append (append (append (append ok2048 ok2080) (append ok2112 ok2144)) (append (append ok2176 ok2208) (append ok2240 ok2272))) (append (append (append ok2304 ok2336) (append ok2368 ok2400)) (append (append ok2432 ok2464) (append ok2496 ok2528)))) (append (append (append (append ok2560 ok2592) (append ok2624 ok2656)) (append (append ok2688 ok2720) (append ok2752 ok2784))) (append (append (append ok2816 ok2848) (append ok2880 ok2912)) (append (append ok2944 ok2976) (append ok3008 ok3040))))) (append (append (append (append (append ok3072 ok3104) (append ok3136 ok3168)) (append (append ok3200 ok3232) (append ok3264 ok3296))) (append (append (append ok3328 ok3360) (append ok3392 ok3424)) (append (append ok3456 ok3488) (append ok3520 ok3552)))) (append (append (append (append ok3584 ok3616) (append ok3648 ok3680)) (append (append ok3712 ok3744) (append ok3776 ok3808))) (append (append (append ok3840 ok3872) (append ok3904 ok3936)) (append (append ok3968 ok4000) (append ok4032 ok4064))))))) (append (append (append (append (append (append (append ok4096 ok4128) (append ok4160 ok4192)) (append (append ok4224 ok4256) (append ok4288 ok4320))) (append (append (append ok4352 ok4384) (append ok4416 ok4448)) (append (append ok4480 ok4512) (append ok4544 ok4576)))) (append (append (append (append ok4608 ok4640) (append ok4672 ok4704)) (append (append ok4736 ok4768) (append ok4800 ok4832))) (append (append (append ok4864 ok4896) (append ok4928 ok4960)) (append (append ok4992 ok5024) (append ok5056 ok5088))))) (append (append (append (append (append ok5120 ok5152) (append ok5184 ok5216)) (append (append ok5248 ok5280) (append ok5312 ok5344))) (append (append (append ok5376 ok5408) (append ok5440 ok5472)) (append (append ok5504 ok5536) (append ok5568 ok5600)))) (append (append (append (append ok5632 ok5664) (append ok5696 ok5728)) (append (append ok5760 ok5792) (append ok5824 ok5856))) (append (append (append ok5888 ok5920) (append ok5952 ok5984)) (append (append ok6016 ok6048) (append ok6080 ok6112)))))) (append (append (append (append (append (append ok6144 ok6176) (append ok6208 ok6240)) (append (append ok6272 ok6304) (append ok6336 ok6368))) (append (append (append ok6400 ok6432) (append ok6464 ok6496)) (append (append ok6528 ok6560) (append ok6592 ok6624)))) (append (append (append (append ok6656 ok6688) (append ok6720 ok6752)) (append (append ok6784 ok6816) (append ok6848 ok6880))) (append (append (append ok6912 ok6944) (append ok6976 ok7008)) (append (append ok7040 ok7072) (append ok7104 ok7136))))) (append (append (append (append (append ok7168 ok7200) (append ok7232 ok7264)) (append (append ok7296 ok7328) (append ok7360 ok7392))) (append (append (append ok7424 ok7456) (append ok7488 ok7520)) (append (append ok7552 ok7584) (append ok7616 ok7648)))) (append (append (append (append ok7680 ok7712) (append ok7744 ok7776)) (append (append ok7808 ok7840) (append ok7872 ok7904))) (append (append (append ok7936 ok7968) (append ok8000 ok8032)) (append (append ok8064 ok8096) (append ok8128 ok8160)))))))) ok8192)

theorem checked (i : Fin 8202) : verified (catalogue i) (rows i) = true := by
  unfold catalogue rows
  by_cases h : i.val < 8200
  · simp only [dite_eq_left h]
    exact all_checked.one _ _ _
  simp only [dite_eq_right h]
  split <;> decide +kernel

#print axioms checked
end DFlat.CutVertex
