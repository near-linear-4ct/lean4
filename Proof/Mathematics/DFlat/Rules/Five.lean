import DFlat.Rules.Almost00
import DFlat.Rules.Almost01
import DFlat.Rules.Almost02
import DFlat.Rules.Almost03
import DFlat.Rules.Almost04
import DFlat.Rules.Almost05
import DFlat.Rules.Almost06
import DFlat.Rules.Almost07
import DFlat.Rules.Almost08
import DFlat.Rules.Almost09
import DFlat.Rules.Almost10
import DFlat.Rules.Almost11
import DFlat.Rules.Almost12
import DFlat.Rules.Almost13
import DFlat.Rules.Almost14
import DFlat.Rules.Almost15
import DFlat.Rules.Almost16
import DFlat.Rules.Almost17
import DFlat.Rules.Almost18
import DFlat.Rules.Almost19
import DFlat.Rules.Almost20
import DFlat.Rules.Almost21
import DFlat.Rules.Almost22
import DFlat.Rules.Almost23
import DFlat.Rules.Almost24
import DFlat.Rules.Almost25
import DFlat.Rules.Almost26
import DFlat.Rules.Almost27
import DFlat.Rules.Almost28
import DFlat.Rules.Almost29
import DFlat.Rules.Almost30
import DFlat.Rules.Almost31
import DFlat.Rules.Almost32
import DFlat.Rules.Almost33
import DFlat.Rules.Join00
import DFlat.Rules.Join01
import DFlat.Rules.Join02
import DFlat.Rules.Join03
import DFlat.Rules.Join04
import DFlat.Rules.Join05
import DFlat.Rules.Join06
import DFlat.Rules.Join07
import DFlat.Rules.Join08
import DFlat.Rules.Join09
import DFlat.Rules.Join10
import DFlat.Rules.Join11
import DFlat.Rules.Join12
import DFlat.Rules.Join13
import DFlat.Rules.Join14
import DFlat.Rules.Join15
import DFlat.Rules.Join16
import DFlat.Rules.Join17
import DFlat.Rules.Join18
import DFlat.Rules.Join19
import DFlat.Rules.Join20
import DFlat.Rules.Join21
import DFlat.Rules.Join22
import DFlat.Rules.Join23
import DFlat.Rules.Join24
import DFlat.Rules.Join25
import DFlat.Rules.Join26
import DFlat.Rules.Join27
import DFlat.Rules.Join28
import DFlat.Rules.Join29
import DFlat.Rules.Join30
import DFlat.Rules.Join31
import DFlat.Rules.Join32
import DFlat.Rules.Join33
import DFlat.Rules.Join34
import DFlat.Rules.Join35
import DFlat.Rules.Join36
import DFlat.Rules.Join37
import DFlat.Rules.Join38
import DFlat.Rules.Join39
import DFlat.Rules.Join40
import DFlat.Rules.Join41
import DFlat.Rules.Join42
import DFlat.Rules.Join43
import DFlat.Rules.Join44
import DFlat.Rules.Join45

namespace DFlat.Rules
open Structure Plane Propagation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

def FiveOutcome (h : M.Triangulated) (u v : Fin (n+1)) :=
  (∃ (p : PC) (F : Nat → Fin (n+1)) (i : Fin 8202) (m : Copy),
      i.val ∈ used5 ∧ EmbeddedCopy h p u v F catalogue base i m) ∨
  (∃ p ∈ survivors, ∃ F, Glued h p u v F)

private theorem blocked {p : PC} (a : Ready5 catalogue p)
    (b : Live h u v p → ∃ F, Glued h p u v F) (active : Live h u v p) : FiveOutcome h u v := by
  obtain ⟨F,q⟩ := b active
  exact Or.inl ⟨p,F,a n e f M h u v F q⟩

private theorem leftOver {p : PC} (m : p ∈ survivors)
    (b : Live h u v p → ∃ F, Glued h p u v F) (active : Live h u v p) : FiveOutcome h u v :=
  Or.inr ⟨p,m,b active⟩

private theorem add {p : PC} {ps : List PC}
    (a : Live h u v p → FiveOutcome h u v)
    (b : ∀ q ∈ ps, Live h u v q → FiveOutcome h u v) :
    ∀ q ∈ p::ps, Live h u v q → FiveOutcome h u v := by
  intro q m
  rcases List.mem_cons.mp m with rfl|m
  · exact a
  · exact b _ m

private theorem noMore : ∀ q ∈ ([] : List PC), Live h u v q → FiveOutcome h u v := by simp

private theorem append {ps qs : List PC}
    (a : ∀ p ∈ ps, Live h u v p → FiveOutcome h u v)
    (b : ∀ q ∈ qs, Live h u v q → FiveOutcome h u v) :
    ∀ q ∈ ps ++ qs, Live h u v q → FiveOutcome h u v := by
  intro q m
  exact (List.mem_append.mp m).elim (a q) (b q)

private theorem split74 (active : Live h u v pc74) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (leftOver h (p := pc74) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))) (fun a => glue74 h a d)) active
  · exact (blocked h readyFive75 (fun a => glue75 h a (by omega))) active

private theorem split114 (active : Live h u v pc114) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (leftOver h (p := pc114) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))) (fun a => glue114 h a d)) active
  · exact (blocked h readyFive115 (fun a => glue115 h a (by omega))) active

private theorem split138 (active : Live h u v pc138) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (blocked h readyFive138 (fun a => glue138 h a d)) active
  · exact (blocked h readyFive139 (fun a => glue139 h a (by omega))) active

private theorem split150 (active : Live h u v pc150) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (blocked h readyFive150 (fun a => glue150 h a d)) active
  · exact (blocked h readyFive151 (fun a => glue151 h a (by omega))) active

private theorem split156 (active : Live h u v pc156) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_1 (active 1 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (blocked h readyFive156 (fun a => glue156 h a d)) active
  · exact (blocked h readyFive157 (fun a => glue157 h a (by omega))) active

private theorem split159 (active : Live h u v pc159) : FiveOutcome h u v := by
  obtain ⟨g,q⟩ := rule rule002_2 (active 2 (by decide)) rfl
  have du : 5 ≤ h.graph.degree (g 1) ∧ (6 = 0 ∨ h.graph.degree (g 1) ≤ 6) := q.degree 1
  rw [q.source] at du
  by_cases d : h.graph.degree u = 6
  · exact (blocked h readyFive159 (fun a => glue159 h a d)) active
  · exact (blocked h readyFive160 (fun a => glue160 h a (by omega))) active

private def bunch0 : List PC := [pc16,pc24,pc30,pc33,pc44,pc48,pc50,pc58,pc61,pc67,pc74,pc84,pc90,pc93,pc100]

private theorem proved0 : ∀ p ∈ bunch0, Live h u v p → FiveOutcome h u v :=
  add h (leftOver h (p := pc16) (List.mem_cons.mpr (.inl rfl)) (glue16 h)) (add h (leftOver h (p := pc24) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))) (glue24 h)) (add h (blocked h readyFive30 (glue30 h)) (add h (blocked h readyFive33 (glue33 h)) (add h (blocked h readyFive44 (glue44 h)) (add h (blocked h readyFive48 (glue48 h)) (add h (blocked h readyFive50 (glue50 h)) (add h (blocked h readyFive58 (glue58 h)) (add h (blocked h readyFive61 (glue61 h)) (add h (blocked h readyFive67 (glue67 h)) (add h (split74 h) (add h (blocked h readyFive84 (glue84 h)) (add h (blocked h readyFive90 (glue90 h)) (add h (blocked h readyFive93 (glue93 h)) (add h (blocked h readyFive100 (glue100 h)) (noMore h)))))))))))))))

private def bunch15 : List PC := [pc102,pc107,pc114,pc122,pc125,pc131,pc138,pc143,pc150,pc156,pc159,pc180,pc188,pc192,pc194]

private theorem proved15 : ∀ p ∈ bunch15, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive102 (glue102 h)) (add h (blocked h readyFive107 (glue107 h)) (add h (split114 h) (add h (blocked h readyFive122 (glue122 h)) (add h (blocked h readyFive125 (glue125 h)) (add h (blocked h readyFive131 (glue131 h)) (add h (split138 h) (add h (blocked h readyFive143 (glue143 h)) (add h (split150 h) (add h (split156 h) (add h (split159 h) (add h (blocked h readyFive180 (glue180 h)) (add h (blocked h readyFive188 (glue188 h)) (add h (blocked h readyFive192 (glue192 h)) (add h (blocked h readyFive194 (glue194 h)) (noMore h)))))))))))))))

private def bunch30 : List PC := [pc195,pc212,pc220,pc224,pc226,pc227,pc236,pc240,pc242,pc243,pc260,pc268,pc272,pc274,pc275]

private theorem proved30 : ∀ p ∈ bunch30, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive195 (glue195 h)) (add h (blocked h readyFive212 (glue212 h)) (add h (blocked h readyFive220 (glue220 h)) (add h (blocked h readyFive224 (glue224 h)) (add h (blocked h readyFive226 (glue226 h)) (add h (blocked h readyFive227 (glue227 h)) (add h (blocked h readyFive236 (glue236 h)) (add h (blocked h readyFive240 (glue240 h)) (add h (blocked h readyFive242 (glue242 h)) (add h (blocked h readyFive243 (glue243 h)) (add h (leftOver h (p := pc260) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))) (glue260 h)) (add h (blocked h readyFive268 (glue268 h)) (add h (blocked h readyFive272 (glue272 h)) (add h (blocked h readyFive274 (glue274 h)) (add h (blocked h readyFive275 (glue275 h)) (noMore h)))))))))))))))

private def bunch45 : List PC := [pc284,pc288,pc290,pc291,pc308,pc316,pc320,pc322,pc323,pc332,pc336,pc338,pc339,pc348,pc352]

private theorem proved45 : ∀ p ∈ bunch45, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive284 (glue284 h)) (add h (blocked h readyFive288 (glue288 h)) (add h (blocked h readyFive290 (glue290 h)) (add h (blocked h readyFive291 (glue291 h)) (add h (blocked h readyFive308 (glue308 h)) (add h (leftOver h (p := pc316) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))))) (glue316 h)) (add h (blocked h readyFive320 (glue320 h)) (add h (blocked h readyFive322 (glue322 h)) (add h (blocked h readyFive323 (glue323 h)) (add h (blocked h readyFive332 (glue332 h)) (add h (blocked h readyFive336 (glue336 h)) (add h (blocked h readyFive338 (glue338 h)) (add h (blocked h readyFive339 (glue339 h)) (add h (blocked h readyFive348 (glue348 h)) (add h (blocked h readyFive352 (glue352 h)) (noMore h)))))))))))))))

private def bunch60 : List PC := [pc354,pc355,pc372,pc380,pc388,pc392,pc394,pc395,pc400,pc402,pc403,pc412,pc416,pc418,pc419]

private theorem proved60 : ∀ p ∈ bunch60, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive354 (glue354 h)) (add h (blocked h readyFive355 (glue355 h)) (add h (blocked h readyFive372 (glue372 h)) (add h (blocked h readyFive380 (glue380 h)) (add h (blocked h readyFive388 (glue388 h)) (add h (blocked h readyFive392 (glue392 h)) (add h (blocked h readyFive394 (glue394 h)) (add h (blocked h readyFive395 (glue395 h)) (add h (blocked h readyFive400 (glue400 h)) (add h (blocked h readyFive402 (glue402 h)) (add h (blocked h readyFive403 (glue403 h)) (add h (blocked h readyFive412 (glue412 h)) (add h (blocked h readyFive416 (glue416 h)) (add h (blocked h readyFive418 (glue418 h)) (add h (blocked h readyFive419 (glue419 h)) (noMore h)))))))))))))))

private def bunch75 : List PC := [pc436,pc444,pc448,pc450,pc451,pc460,pc464,pc466,pc467,pc476,pc480,pc482,pc483,pc492,pc496]

private theorem proved75 : ∀ p ∈ bunch75, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive436 (glue436 h)) (add h (blocked h readyFive444 (glue444 h)) (add h (blocked h readyFive448 (glue448 h)) (add h (blocked h readyFive450 (glue450 h)) (add h (blocked h readyFive451 (glue451 h)) (add h (blocked h readyFive460 (glue460 h)) (add h (blocked h readyFive464 (glue464 h)) (add h (blocked h readyFive466 (glue466 h)) (add h (blocked h readyFive467 (glue467 h)) (add h (blocked h readyFive476 (glue476 h)) (add h (blocked h readyFive480 (glue480 h)) (add h (blocked h readyFive482 (glue482 h)) (add h (blocked h readyFive483 (glue483 h)) (add h (blocked h readyFive492 (glue492 h)) (add h (blocked h readyFive496 (glue496 h)) (noMore h)))))))))))))))

private def bunch90 : List PC := [pc498,pc499,pc531,pc547,pc555,pc559,pc561,pc562,pc587,pc595,pc599,pc601,pc602,pc619,pc627]

private theorem proved90 : ∀ p ∈ bunch90, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive498 (glue498 h)) (add h (blocked h readyFive499 (glue499 h)) (add h (blocked h readyFive531 (glue531 h)) (add h (blocked h readyFive547 (glue547 h)) (add h (blocked h readyFive555 (glue555 h)) (add h (blocked h readyFive559 (glue559 h)) (add h (blocked h readyFive561 (glue561 h)) (add h (blocked h readyFive562 (glue562 h)) (add h (blocked h readyFive587 (glue587 h)) (add h (blocked h readyFive595 (glue595 h)) (add h (blocked h readyFive599 (glue599 h)) (add h (blocked h readyFive601 (glue601 h)) (add h (blocked h readyFive602 (glue602 h)) (add h (blocked h readyFive619 (glue619 h)) (add h (blocked h readyFive627 (glue627 h)) (noMore h)))))))))))))))

private def bunch105 : List PC := [pc631,pc633,pc634,pc727,pc737,pc753,pc763,pc779,pc787,pc791,pc793,pc794,pc805,pc809,pc811]

private theorem proved105 : ∀ p ∈ bunch105, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive631 (glue631 h)) (add h (blocked h readyFive633 (glue633 h)) (add h (blocked h readyFive634 (glue634 h)) (add h (blocked h readyFive727 (glue727 h)) (add h (blocked h readyFive737 (glue737 h)) (add h (blocked h readyFive753 (glue753 h)) (add h (blocked h readyFive763 (glue763 h)) (add h (blocked h readyFive779 (glue779 h)) (add h (blocked h readyFive787 (glue787 h)) (add h (blocked h readyFive791 (glue791 h)) (add h (blocked h readyFive793 (glue793 h)) (add h (blocked h readyFive794 (glue794 h)) (add h (blocked h readyFive805 (glue805 h)) (add h (leftOver h (p := pc809) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))))))) (glue809 h)) (add h (blocked h readyFive811 (glue811 h)) (noMore h)))))))))))))))

private def bunch120 : List PC := [pc812,pc817,pc819,pc820,pc823,pc824,pc826,pc849,pc857,pc861,pc863,pc864,pc875,pc879,pc881]

private theorem proved120 : ∀ p ∈ bunch120, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive812 (glue812 h)) (add h (blocked h readyFive817 (glue817 h)) (add h (blocked h readyFive819 (glue819 h)) (add h (blocked h readyFive820 (glue820 h)) (add h (blocked h readyFive823 (glue823 h)) (add h (blocked h readyFive824 (glue824 h)) (add h (blocked h readyFive826 (glue826 h)) (add h (blocked h readyFive849 (glue849 h)) (add h (blocked h readyFive857 (glue857 h)) (add h (blocked h readyFive861 (glue861 h)) (add h (blocked h readyFive863 (glue863 h)) (add h (blocked h readyFive864 (glue864 h)) (add h (blocked h readyFive875 (glue875 h)) (add h (blocked h readyFive879 (glue879 h)) (add h (blocked h readyFive881 (glue881 h)) (noMore h)))))))))))))))

private def bunch135 : List PC := [pc882,pc887,pc889,pc890,pc893,pc894,pc896,pc911,pc915,pc917,pc918,pc935,pc951,pc975,pc983]

private theorem proved135 : ∀ p ∈ bunch135, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive882 (glue882 h)) (add h (blocked h readyFive887 (glue887 h)) (add h (leftOver h (p := pc889) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))))))))) (glue889 h)) (add h (blocked h readyFive890 (glue890 h)) (add h (blocked h readyFive893 (glue893 h)) (add h (blocked h readyFive894 (glue894 h)) (add h (blocked h readyFive896 (glue896 h)) (add h (blocked h readyFive911 (glue911 h)) (add h (blocked h readyFive915 (glue915 h)) (add h (blocked h readyFive917 (glue917 h)) (add h (blocked h readyFive918 (glue918 h)) (add h (blocked h readyFive935 (glue935 h)) (add h (blocked h readyFive951 (glue951 h)) (add h (blocked h readyFive975 (glue975 h)) (add h (blocked h readyFive983 (glue983 h)) (noMore h)))))))))))))))

private def bunch150 : List PC := [pc987,pc989,pc990,pc999,pc1007,pc1015,pc1023,pc1027,pc1029,pc1030,pc1035,pc1037,pc1038,pc1047,pc1067]

private theorem proved150 : ∀ p ∈ bunch150, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive987 (glue987 h)) (add h (blocked h readyFive989 (glue989 h)) (add h (blocked h readyFive990 (glue990 h)) (add h (blocked h readyFive999 (glue999 h)) (add h (blocked h readyFive1007 (glue1007 h)) (add h (blocked h readyFive1015 (glue1015 h)) (add h (blocked h readyFive1023 (glue1023 h)) (add h (blocked h readyFive1027 (glue1027 h)) (add h (blocked h readyFive1029 (glue1029 h)) (add h (blocked h readyFive1030 (glue1030 h)) (add h (blocked h readyFive1035 (glue1035 h)) (add h (blocked h readyFive1037 (glue1037 h)) (add h (blocked h readyFive1038 (glue1038 h)) (add h (blocked h readyFive1047 (glue1047 h)) (add h (blocked h readyFive1067 (glue1067 h)) (noMore h)))))))))))))))

private def bunch165 : List PC := [pc1075,pc1079,pc1081,pc1082,pc1091,pc1099,pc1107,pc1115,pc1119,pc1121,pc1122,pc1127,pc1129,pc1130,pc1139]

private theorem proved165 : ∀ p ∈ bunch165, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1075 (glue1075 h)) (add h (blocked h readyFive1079 (glue1079 h)) (add h (blocked h readyFive1081 (glue1081 h)) (add h (blocked h readyFive1082 (glue1082 h)) (add h (blocked h readyFive1091 (glue1091 h)) (add h (blocked h readyFive1099 (glue1099 h)) (add h (blocked h readyFive1107 (glue1107 h)) (add h (blocked h readyFive1115 (glue1115 h)) (add h (blocked h readyFive1119 (glue1119 h)) (add h (blocked h readyFive1121 (glue1121 h)) (add h (blocked h readyFive1122 (glue1122 h)) (add h (blocked h readyFive1127 (glue1127 h)) (add h (blocked h readyFive1129 (glue1129 h)) (add h (blocked h readyFive1130 (glue1130 h)) (add h (blocked h readyFive1139 (glue1139 h)) (noMore h)))))))))))))))

private def bunch180 : List PC := [pc1159,pc1175,pc1191,pc1199,pc1203,pc1205,pc1206,pc1219,pc1223,pc1225,pc1226,pc1239,pc1247,pc1251,pc1253]

private theorem proved180 : ∀ p ∈ bunch180, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1159 (glue1159 h)) (add h (blocked h readyFive1175 (glue1175 h)) (add h (blocked h readyFive1191 (glue1191 h)) (add h (blocked h readyFive1199 (glue1199 h)) (add h (blocked h readyFive1203 (glue1203 h)) (add h (blocked h readyFive1205 (glue1205 h)) (add h (blocked h readyFive1206 (glue1206 h)) (add h (blocked h readyFive1219 (glue1219 h)) (add h (blocked h readyFive1223 (glue1223 h)) (add h (blocked h readyFive1225 (glue1225 h)) (add h (blocked h readyFive1226 (glue1226 h)) (add h (blocked h readyFive1239 (glue1239 h)) (add h (blocked h readyFive1247 (glue1247 h)) (add h (blocked h readyFive1251 (glue1251 h)) (add h (blocked h readyFive1253 (glue1253 h)) (noMore h)))))))))))))))

private def bunch195 : List PC := [pc1254,pc1259,pc1261,pc1262,pc1265,pc1266,pc1268,pc1283,pc1287,pc1289,pc1290,pc1295,pc1297,pc1298,pc1301]

private theorem proved195 : ∀ p ∈ bunch195, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1254 (glue1254 h)) (add h (blocked h readyFive1259 (glue1259 h)) (add h (blocked h readyFive1261 (glue1261 h)) (add h (blocked h readyFive1262 (glue1262 h)) (add h (blocked h readyFive1265 (glue1265 h)) (add h (blocked h readyFive1266 (glue1266 h)) (add h (blocked h readyFive1268 (glue1268 h)) (add h (blocked h readyFive1283 (glue1283 h)) (add h (blocked h readyFive1287 (glue1287 h)) (add h (blocked h readyFive1289 (glue1289 h)) (add h (blocked h readyFive1290 (glue1290 h)) (add h (blocked h readyFive1295 (glue1295 h)) (add h (blocked h readyFive1297 (glue1297 h)) (add h (blocked h readyFive1298 (glue1298 h)) (add h (blocked h readyFive1301 (glue1301 h)) (noMore h)))))))))))))))

private def bunch210 : List PC := [pc1302,pc1304,pc1323,pc1331,pc1335,pc1337,pc1338,pc1351,pc1355,pc1357,pc1358,pc1371,pc1379,pc1383,pc1385]

private theorem proved210 : ∀ p ∈ bunch210, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1302 (glue1302 h)) (add h (blocked h readyFive1304 (glue1304 h)) (add h (blocked h readyFive1323 (glue1323 h)) (add h (blocked h readyFive1331 (glue1331 h)) (add h (blocked h readyFive1335 (glue1335 h)) (add h (blocked h readyFive1337 (glue1337 h)) (add h (blocked h readyFive1338 (glue1338 h)) (add h (blocked h readyFive1351 (glue1351 h)) (add h (blocked h readyFive1355 (glue1355 h)) (add h (blocked h readyFive1357 (glue1357 h)) (add h (blocked h readyFive1358 (glue1358 h)) (add h (blocked h readyFive1371 (glue1371 h)) (add h (blocked h readyFive1379 (glue1379 h)) (add h (blocked h readyFive1383 (glue1383 h)) (add h (blocked h readyFive1385 (glue1385 h)) (noMore h)))))))))))))))

private def bunch225 : List PC := [pc1386,pc1391,pc1393,pc1394,pc1397,pc1398,pc1400,pc1415,pc1419,pc1421,pc1422,pc1427,pc1429,pc1430,pc1433]

private theorem proved225 : ∀ p ∈ bunch225, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1386 (glue1386 h)) (add h (blocked h readyFive1391 (glue1391 h)) (add h (blocked h readyFive1393 (glue1393 h)) (add h (blocked h readyFive1394 (glue1394 h)) (add h (blocked h readyFive1397 (glue1397 h)) (add h (blocked h readyFive1398 (glue1398 h)) (add h (blocked h readyFive1400 (glue1400 h)) (add h (blocked h readyFive1415 (glue1415 h)) (add h (blocked h readyFive1419 (glue1419 h)) (add h (blocked h readyFive1421 (glue1421 h)) (add h (blocked h readyFive1422 (glue1422 h)) (add h (blocked h readyFive1427 (glue1427 h)) (add h (blocked h readyFive1429 (glue1429 h)) (add h (blocked h readyFive1430 (glue1430 h)) (add h (blocked h readyFive1433 (glue1433 h)) (noMore h)))))))))))))))

private def bunch240 : List PC := [pc1434,pc1436,pc1447,pc1451,pc1453,pc1454,pc1471,pc1480,pc1484,pc1486,pc1487,pc1496,pc1504,pc1512,pc1516]

private theorem proved240 : ∀ p ∈ bunch240, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1434 (glue1434 h)) (add h (blocked h readyFive1436 (glue1436 h)) (add h (blocked h readyFive1447 (glue1447 h)) (add h (blocked h readyFive1451 (glue1451 h)) (add h (blocked h readyFive1453 (glue1453 h)) (add h (blocked h readyFive1454 (glue1454 h)) (add h (blocked h readyFive1471 (glue1471 h)) (add h (blocked h readyFive1480 (glue1480 h)) (add h (blocked h readyFive1484 (glue1484 h)) (add h (blocked h readyFive1486 (glue1486 h)) (add h (blocked h readyFive1487 (glue1487 h)) (add h (blocked h readyFive1496 (glue1496 h)) (add h (blocked h readyFive1504 (glue1504 h)) (add h (blocked h readyFive1512 (glue1512 h)) (add h (blocked h readyFive1516 (glue1516 h)) (noMore h)))))))))))))))

private def bunch255 : List PC := [pc1518,pc1519,pc1536,pc1545,pc1549,pc1551,pc1552,pc1561,pc1569,pc1577,pc1581,pc1583,pc1584,pc1617,pc1639]

private theorem proved255 : ∀ p ∈ bunch255, Live h u v p → FiveOutcome h u v :=
  add h (blocked h readyFive1518 (glue1518 h)) (add h (blocked h readyFive1519 (glue1519 h)) (add h (blocked h readyFive1536 (glue1536 h)) (add h (blocked h readyFive1545 (glue1545 h)) (add h (blocked h readyFive1549 (glue1549 h)) (add h (blocked h readyFive1551 (glue1551 h)) (add h (blocked h readyFive1552 (glue1552 h)) (add h (blocked h readyFive1561 (glue1561 h)) (add h (blocked h readyFive1569 (glue1569 h)) (add h (blocked h readyFive1577 (glue1577 h)) (add h (blocked h readyFive1581 (glue1581 h)) (add h (blocked h readyFive1583 (glue1583 h)) (add h (blocked h readyFive1584 (glue1584 h)) (add h (leftOver h (p := pc1617) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))))))))))) (glue1617 h)) (add h (leftOver h (p := pc1639) (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))))))))))))))))))) (glue1639 h)) (noMore h)))))))))))))))

def fiveTargets : List PC := (bunch0 ++ (bunch15 ++ (bunch30 ++ (bunch45 ++ (bunch60 ++ (bunch75 ++ (bunch90 ++ (bunch105 ++ (bunch120 ++ (bunch135 ++ (bunch150 ++ (bunch165 ++ (bunch180 ++ (bunch195 ++ (bunch210 ++ (bunch225 ++ (bunch240 ++ (bunch255 ++ []))))))))))))))))))

theorem classified : ∀ p ∈ fiveTargets, Live h u v p → FiveOutcome h u v :=
  append h (proved0 h) (append h (proved15 h) (append h (proved30 h) (append h (proved45 h) (append h (proved60 h) (append h (proved75 h) (append h (proved90 h) (append h (proved105 h) (append h (proved120 h) (append h (proved135 h) (append h (proved150 h) (append h (proved165 h) (append h (proved180 h) (append h (proved195 h) (append h (proved210 h) (append h (proved225 h) (append h (proved240 h) (append h (proved255 h) (noMore h))))))))))))))))))

private theorem fiveCovered : search codes fiveTargets 84 5 [] candidates = true := by decide +kernel

theorem five_copy {u v : Fin (n+1)} (eq : phi h u v = 5) :
    (∃ (p : PC) (F : Nat → Fin (n+1)) (i : Fin 8202) (m : Copy),
      i.val ∈ used5 ∧ EmbeddedCopy h p u v F catalogue base i m) ∨
    (∃ p ∈ survivors, ∃ F, Glued h p u v F) := by
  have enough : 5 ≤ transfer rules (Applies (Rotation.frame h) u v) := by
    unfold phi at eq
    omega
  have active : ∃ p ∈ fiveTargets, Live h u v p := by
    unfold Live
    rw [← projection] at enough ⊢
    exact exhaustive (Rotation.periodic h) (u := u) (v := v) (fun _ p => p)
      fiveCovered (by simp) (aligned tags) enough
  obtain ⟨p,m,k⟩ := active
  exact classified h p m k

#print axioms five_copy
end DFlat.Rules
