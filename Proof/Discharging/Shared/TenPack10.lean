import Remaining
import TenBound
import TenCert10_0
import TenCert10_1
import TenCert10_2
import TenCert10_3
import TenCert10_4
import TenCert10_5
import TenCert10_6
import TenCert10_7
import TenCert10_8
import TenCert10_9
import TenCert10_10
import TenCert10_11
import TenCert10_12
import TenCert10_13
import TenCert10_14
import TenCert10_15
import TenCert10_16
import TenCert10_17
import TenCert10_18
import TenCert10_19
import TenCert10_20
import TenCert10_21
import TenCert10_22
import TenCert10_23
import TenCert10_24
import TenCert10_25
import TenCert10_26
import TenCert10_27
import TenCert10_28
import TenCert10_29
import TenCert10_30

namespace DFlat.Structure
open Plane Rules Rules.Wheel Cartwheel
set_option maxHeartbeats 0
set_option maxRecDepth 300000

variable {n e f : Nat} {G : Plane.Rotation n e f} {x : Fin (n+1)}

theorem ten_from_safe
    (a0 : asks10_0.length = pack10_0.length ∧
      ∀ p ∈ pack10_0.zip asks10_0, Safe p.1 p.2)
    (a1 : asks10_1.length = pack10_1.length ∧
      ∀ p ∈ pack10_1.zip asks10_1, Safe p.1 p.2)
    (a2 : asks10_2.length = pack10_2.length ∧
      ∀ p ∈ pack10_2.zip asks10_2, Safe p.1 p.2)
    (a3 : asks10_3.length = pack10_3.length ∧
      ∀ p ∈ pack10_3.zip asks10_3, Safe p.1 p.2)
    (a4 : asks10_4.length = pack10_4.length ∧
      ∀ p ∈ pack10_4.zip asks10_4, Safe p.1 p.2)
    (a5 : asks10_5.length = pack10_5.length ∧
      ∀ p ∈ pack10_5.zip asks10_5, Safe p.1 p.2)
    (a6 : asks10_6.length = pack10_6.length ∧
      ∀ p ∈ pack10_6.zip asks10_6, Safe p.1 p.2)
    (a7 : asks10_7.length = pack10_7.length ∧
      ∀ p ∈ pack10_7.zip asks10_7, Safe p.1 p.2)
    (a8 : asks10_8.length = pack10_8.length ∧
      ∀ p ∈ pack10_8.zip asks10_8, Safe p.1 p.2)
    (a9 : asks10_9.length = pack10_9.length ∧
      ∀ p ∈ pack10_9.zip asks10_9, Safe p.1 p.2)
    (a10 : asks10_10.length = pack10_10.length ∧
      ∀ p ∈ pack10_10.zip asks10_10, Safe p.1 p.2)
    (a11 : asks10_11.length = pack10_11.length ∧
      ∀ p ∈ pack10_11.zip asks10_11, Safe p.1 p.2)
    (a12 : asks10_12.length = pack10_12.length ∧
      ∀ p ∈ pack10_12.zip asks10_12, Safe p.1 p.2)
    (a13 : asks10_13.length = pack10_13.length ∧
      ∀ p ∈ pack10_13.zip asks10_13, Safe p.1 p.2)
    (a14 : asks10_14.length = pack10_14.length ∧
      ∀ p ∈ pack10_14.zip asks10_14, Safe p.1 p.2)
    (a15 : asks10_15.length = pack10_15.length ∧
      ∀ p ∈ pack10_15.zip asks10_15, Safe p.1 p.2)
    (a16 : asks10_16.length = pack10_16.length ∧
      ∀ p ∈ pack10_16.zip asks10_16, Safe p.1 p.2)
    (a17 : asks10_17.length = pack10_17.length ∧
      ∀ p ∈ pack10_17.zip asks10_17, Safe p.1 p.2)
    (a18 : asks10_18.length = pack10_18.length ∧
      ∀ p ∈ pack10_18.zip asks10_18, Safe p.1 p.2)
    (a19 : asks10_19.length = pack10_19.length ∧
      ∀ p ∈ pack10_19.zip asks10_19, Safe p.1 p.2)
    (a20 : asks10_20.length = pack10_20.length ∧
      ∀ p ∈ pack10_20.zip asks10_20, Safe p.1 p.2)
    (a21 : asks10_21.length = pack10_21.length ∧
      ∀ p ∈ pack10_21.zip asks10_21, Safe p.1 p.2)
    (a22 : asks10_22.length = pack10_22.length ∧
      ∀ p ∈ pack10_22.zip asks10_22, Safe p.1 p.2)
    (a23 : asks10_23.length = pack10_23.length ∧
      ∀ p ∈ pack10_23.zip asks10_23, Safe p.1 p.2)
    (a24 : asks10_24.length = pack10_24.length ∧
      ∀ p ∈ pack10_24.zip asks10_24, Safe p.1 p.2)
    (a25 : asks10_25.length = pack10_25.length ∧
      ∀ p ∈ pack10_25.zip asks10_25, Safe p.1 p.2)
    (a26 : asks10_26.length = pack10_26.length ∧
      ∀ p ∈ pack10_26.zip asks10_26, Safe p.1 p.2)
    (a27 : asks10_27.length = pack10_27.length ∧
      ∀ p ∈ pack10_27.zip asks10_27, Safe p.1 p.2)
    (a28 : asks10_28.length = pack10_28.length ∧
      ∀ p ∈ pack10_28.zip asks10_28, Safe p.1 p.2)
    (a29 : asks10_29.length = pack10_29.length ∧
      ∀ p ∈ pack10_29.zip asks10_29, Safe p.1 p.2)
    (a30 : asks10_30.length = pack10_30.length ∧
      ∀ p ∈ pack10_30.zip asks10_30, Safe p.1 p.2)
    (t : G.Triangulated)
    (deg : t.graph.degree x = 10) (pos : 0 ≤ t.graph.finalCharge (phi t) x) :
    found G (t.graph.Ball x 2) := by
  have hits : ∀ w ∈ packs10.flatten, Tree.Excluded w :=
    (Tree.packCons (Tree.pack a0 certified10_0)
    (Tree.packCons (Tree.pack a1 certified10_1)
    (Tree.packCons (Tree.pack a2 certified10_2)
    (Tree.packCons (Tree.pack a3 certified10_3)
    (Tree.packCons (Tree.pack a4 certified10_4)
    (Tree.packCons (Tree.pack a5 certified10_5)
    (Tree.packCons (Tree.pack a6 certified10_6)
    (Tree.packCons (Tree.pack a7 certified10_7)
    (Tree.packCons (Tree.pack a8 certified10_8)
    (Tree.packCons (Tree.pack a9 certified10_9)
    (Tree.packCons (Tree.pack a10 certified10_10)
    (Tree.packCons (Tree.pack a11 certified10_11)
    (Tree.packCons (Tree.pack a12 certified10_12)
    (Tree.packCons (Tree.pack a13 certified10_13)
    (Tree.packCons (Tree.pack a14 certified10_14)
    (Tree.packCons (Tree.pack a15 certified10_15)
    (Tree.packCons (Tree.pack a16 certified10_16)
    (Tree.packCons (Tree.pack a17 certified10_17)
    (Tree.packCons (Tree.pack a18 certified10_18)
    (Tree.packCons (Tree.pack a19 certified10_19)
    (Tree.packCons (Tree.pack a20 certified10_20)
    (Tree.packCons (Tree.pack a21 certified10_21)
    (Tree.packCons (Tree.pack a22 certified10_22)
    (Tree.packCons (Tree.pack a23 certified10_23)
    (Tree.packCons (Tree.pack a24 certified10_24)
    (Tree.packCons (Tree.pack a25 certified10_25)
    (Tree.packCons (Tree.pack a26 certified10_26)
    (Tree.packCons (Tree.pack a27 certified10_27)
    (Tree.packCons (Tree.pack a28 certified10_28)
    (Tree.packCons (Tree.pack a29 certified10_29)
    (Tree.packCons (Tree.pack a30 certified10_30)
    Tree.packNil)))))))))))))))))))))))))))))))
  apply Classical.byContradiction
  intro no
  obtain ⟨v,⟨root,pm,spin⟩,group,mg,m⟩ := at_pack t (.inr rfl) deg pos no
  have mem : (rim 10).map (stamp t ∘ v) ∈ packs10.flatten :=
    List.mem_flatten.mpr ⟨group,mg,m⟩
  exact no (hits _ mem n e f 10 t (.inr rfl) deg root pm spin rfl pos)

#print axioms ten_from_safe
end DFlat.Structure
