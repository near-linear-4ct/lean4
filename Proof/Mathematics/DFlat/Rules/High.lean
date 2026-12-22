import DFlat.Rules.Marks00
import DFlat.Rules.Marks01
import DFlat.Rules.Marks02
import DFlat.Rules.Marks03
import DFlat.Rules.Marks04
import DFlat.Rules.Marks05
import DFlat.Rules.Marks06
import DFlat.Rules.Marks07
import DFlat.Rules.Marks08
import DFlat.Rules.Marks09
import DFlat.Rules.Marks10
import DFlat.Rules.Marks11
import DFlat.Rules.Glue00
import DFlat.Rules.Glue01
import DFlat.Rules.Glue02
import DFlat.Rules.Glue03
import DFlat.Rules.Glue04
import DFlat.Rules.Glue05
import DFlat.Rules.Glue06
import DFlat.Rules.Glue07
import DFlat.Rules.Glue08
import DFlat.Rules.Glue09
import DFlat.Rules.Glue10
import DFlat.Rules.Glue11
import DFlat.Rules.Glue12
import DFlat.Rules.Glue13
import DFlat.Rules.Glue14
import DFlat.Rules.Glue15
import DFlat.Rules.Glue16

namespace DFlat.Rules
open Structure Plane Propagation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

def targets : List PC := [pc36,pc52,pc64,pc70,pc73,pc96,pc104,pc110,pc113,pc128,pc134,pc137,pc146,pc149,pc155,pc162,pc196,pc228,pc244,pc276,pc292,pc324,pc340,pc356,pc396,pc404,pc420,pc452,pc468,pc484,pc500,pc563,pc603,pc635,pc795,pc813,pc821,pc825,pc827,pc828,pc865,pc883,pc891,pc895,pc897,pc898,pc919,pc991,pc1031,pc1039,pc1083,pc1123,pc1131,pc1207,pc1227,pc1255,pc1263,pc1267,pc1269,pc1270,pc1291,pc1299,pc1303,pc1305,pc1306,pc1339,pc1359,pc1387,pc1395,pc1399,pc1401,pc1402,pc1423,pc1431,pc1435,pc1437,pc1438,pc1455,pc1488,pc1520,pc1553,pc1585]

private theorem hit : search codes targets 84 6 [] candidates = true := by decide +kernel

def HasCopy (h : M.Triangulated) (u v : Fin (n+1)) :=
  ∃ (p : PC) (F : Nat → Fin (n+1)) (i : Fin 8202) (m : Copy),
    i.val ∈ used ∧ EmbeddedCopy h p u v F catalogue standard i m

private theorem single {p : PC} (a : Ready catalogue p)
    (b : Live h u v p → ∃ F, Glued h p u v F) (active : Live h u v p) : HasCopy h u v := by
  obtain ⟨F,q⟩ := b active
  exact ⟨p,F,a n e f M h u v F q⟩

private theorem eitherSource (active : Live h u v pc162) : HasCopy h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact single h ready162 (fun a => glue162 h a d) active
  · exact single h ready163 (fun a => glue163 h a (by omega)) active

private theorem assemble {p : PC} {ps : List PC}
    (a : Live h u v p → HasCopy h u v)
    (b : ∀ q ∈ ps, Live h u v q → HasCopy h u v) :
    ∀ q ∈ p::ps, Live h u v q → HasCopy h u v := by
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact a
  · exact b _ m

private theorem nilCases : ∀ q ∈ ([] : List PC), Live h u v q → HasCopy h u v := by simp

theorem mapped : ∀ q ∈ targets, Live h u v q → HasCopy h u v :=
  assemble h (single h ready36 (glue36 h)) (assemble h (single h ready52 (glue52 h)) (assemble h (single h ready64 (glue64 h)) (assemble h (single h ready70 (glue70 h)) (assemble h (single h ready73 (glue73 h)) (assemble h (single h ready96 (glue96 h)) (assemble h (single h ready104 (glue104 h)) (assemble h (single h ready110 (glue110 h)) (assemble h (single h ready113 (glue113 h)) (assemble h (single h ready128 (glue128 h)) (assemble h (single h ready134 (glue134 h)) (assemble h (single h ready137 (glue137 h)) (assemble h (single h ready146 (glue146 h)) (assemble h (single h ready149 (glue149 h)) (assemble h (single h ready155 (glue155 h)) (assemble h (eitherSource h) (assemble h (single h ready196 (glue196 h)) (assemble h (single h ready228 (glue228 h)) (assemble h (single h ready244 (glue244 h)) (assemble h (single h ready276 (glue276 h)) (assemble h (single h ready292 (glue292 h)) (assemble h (single h ready324 (glue324 h)) (assemble h (single h ready340 (glue340 h)) (assemble h (single h ready356 (glue356 h)) (assemble h (single h ready396 (glue396 h)) (assemble h (single h ready404 (glue404 h)) (assemble h (single h ready420 (glue420 h)) (assemble h (single h ready452 (glue452 h)) (assemble h (single h ready468 (glue468 h)) (assemble h (single h ready484 (glue484 h)) (assemble h (single h ready500 (glue500 h)) (assemble h (single h ready563 (glue563 h)) (assemble h (single h ready603 (glue603 h)) (assemble h (single h ready635 (glue635 h)) (assemble h (single h ready795 (glue795 h)) (assemble h (single h ready813 (glue813 h)) (assemble h (single h ready821 (glue821 h)) (assemble h (single h ready825 (glue825 h)) (assemble h (single h ready827 (glue827 h)) (assemble h (single h ready828 (glue828 h)) (assemble h (single h ready865 (glue865 h)) (assemble h (single h ready883 (glue883 h)) (assemble h (single h ready891 (glue891 h)) (assemble h (single h ready895 (glue895 h)) (assemble h (single h ready897 (glue897 h)) (assemble h (single h ready898 (glue898 h)) (assemble h (single h ready919 (glue919 h)) (assemble h (single h ready991 (glue991 h)) (assemble h (single h ready1031 (glue1031 h)) (assemble h (single h ready1039 (glue1039 h)) (assemble h (single h ready1083 (glue1083 h)) (assemble h (single h ready1123 (glue1123 h)) (assemble h (single h ready1131 (glue1131 h)) (assemble h (single h ready1207 (glue1207 h)) (assemble h (single h ready1227 (glue1227 h)) (assemble h (single h ready1255 (glue1255 h)) (assemble h (single h ready1263 (glue1263 h)) (assemble h (single h ready1267 (glue1267 h)) (assemble h (single h ready1269 (glue1269 h)) (assemble h (single h ready1270 (glue1270 h)) (assemble h (single h ready1291 (glue1291 h)) (assemble h (single h ready1299 (glue1299 h)) (assemble h (single h ready1303 (glue1303 h)) (assemble h (single h ready1305 (glue1305 h)) (assemble h (single h ready1306 (glue1306 h)) (assemble h (single h ready1339 (glue1339 h)) (assemble h (single h ready1359 (glue1359 h)) (assemble h (single h ready1387 (glue1387 h)) (assemble h (single h ready1395 (glue1395 h)) (assemble h (single h ready1399 (glue1399 h)) (assemble h (single h ready1401 (glue1401 h)) (assemble h (single h ready1402 (glue1402 h)) (assemble h (single h ready1423 (glue1423 h)) (assemble h (single h ready1431 (glue1431 h)) (assemble h (single h ready1435 (glue1435 h)) (assemble h (single h ready1437 (glue1437 h)) (assemble h (single h ready1438 (glue1438 h)) (assemble h (single h ready1455 (glue1455 h)) (assemble h (single h ready1488 (glue1488 h)) (assemble h (single h ready1520 (glue1520 h)) (assemble h (single h ready1553 (glue1553 h)) (assemble h (single h ready1585 (glue1585 h)) (nilCases h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem high_copy (high : 5 < phi h u v) :
    ∃ (p : PC) (F : Nat → Fin (n+1)) (i : Fin 8202) (m : Copy),
      i.val ∈ used ∧ EmbeddedCopy h p u v F catalogue standard i m := by
  have enough : 5 < transfer rules (Applies (Rotation.frame h) u v) := by
    unfold phi at high
    omega
  have active : ∃ p ∈ targets, Live h u v p := by
    unfold Live
    rw [← projection] at enough ⊢
    exact exhaustive (Rotation.periodic h) (u := u) (v := v) (fun _ p => p)
      hit (by simp) (aligned tags) enough
  obtain ⟨p,m,k⟩ := active
  exact mapped h p m k

#print axioms high_copy
end DFlat.Rules
