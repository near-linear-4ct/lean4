import PairHull
import QuickPair0
import QuickPair10
import QuickPair20
import QuickPair30
import QuickPair40
import QuickPair50
import QuickPair60
import QuickPair70
import QuickPair80
import QuickPair90
import QuickPair100
import QuickPair110
import QuickPair120
import QuickPair130
import QuickPair140
import QuickPair150
import QuickPair160
import QuickPair170
import QuickPair180
import QuickPair190
import QuickPair200
import QuickPair210
import QuickPair220
import QuickPair230
import QuickPair240
import QuickPair250
import QuickPair260
import QuickPair270
namespace DFlat.Flat
open Pair
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
noncomputable def common : List Input := upper0 ++ upper10 ++ upper20 ++ upper30 ++ upper40 ++ upper50 ++ upper60 ++ upper70 ++ upper80 ++ upper90 ++ upper100 ++ upper110 ++ upper120 ++ upper130 ++ upper140 ++ upper150 ++ upper160 ++ upper170 ++ upper180 ++ upper190 ++ upper200 ++ upper210 ++ upper220 ++ upper230 ++ upper240 ++ upper250 ++ upper260 ++ upper270
 theorem common_ok : ∀ p ∈ common, PairBlocked p := paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (paste (proven0) proven10) proven20) proven30) proven40) proven50) proven60) proven70) proven80) proven90) proven100) proven110) proven120) proven130) proven140) proven150) proven160) proven170) proven180) proven190) proven200) proven210) proven220) proven230) proven240) proven250) proven260) proven270
end DFlat.Flat
