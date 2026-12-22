import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1206 (active : Live h u v pc1206) :
    ∃ F, Glued h pc1206 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h14 h14 2 2 h14.target h14.target 7 0 rfl rfl
  have d7 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h15 h43 4 4 rfl e43_4 5 5 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_8 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_7 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t7_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t7_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t8_7 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t8_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f14 4), (f18 6), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1219 (active : Live h u v pc1219) :
    ∃ F, Glued h pc1219 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d3 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d4 := interval h22 h22 7 7 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h13 h22 3 3 rfl e22_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t8_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_3 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h22 5 7 6 rfl (by decide) (by decide) e22_5 rfl e22_6
  have t3_2 := transport h22 6 5 7 rfl (by decide) (by decide) e22_6 e22_5 rfl
  have t4_3 := transport h22 7 6 5 rfl (by decide) (by decide) rfl e22_6 e22_5
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f16 4), (f22 7), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1223 (active : Live h u v pc1223) :
    ∃ F, Glued h pc1223 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d2 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d6 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t4_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_8 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t8_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_5 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t4_1 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t5_1 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t1_3 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t1_2 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t1_4 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t2_4 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t2_1 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t3_2 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t7_9 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t9_6 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f18 4), (f18 5), (f18 6), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))) d6 (by decide), ⟨⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1225 (active : Live h u v pc1225) :
    ∃ F, Glued h pc1225 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d3 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d7 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_3 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t5_9 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t8_5 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t9_8 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f16 4), (f18 6), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1226 (active : Live h u v pc1226) :
    ∃ F, Glued h pc1226 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d3 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d4 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d6 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d7 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_8 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_7 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t7_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t7_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t8_7 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t8_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_3 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t4_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_9 t5_8 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f16 4), (f18 6), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1239 (active : Live h u v pc1239) :
    ∃ F, Glued h pc1239 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f26,h26⟩ := rule rule014_2 (active 26 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have e26_3 : f26 3 = (f16 3) := (Frame.forced (side h26 false 1 2 3 rfl (by decide) (by decide) h26.source h26.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e26_4 : f26 4 = (f16 4) := (Frame.forced (side h26 false 1 3 4 rfl (by decide) (by decide) h26.source e26_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e26_5 : f26 5 = (f16 5) := (Frame.forced (side h26 false 1 4 5 rfl (by decide) (by decide) h26.source e26_4) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e26_6 : f26 6 = (f15 5) := (align h15 h26 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h26 h16 3 3 e26_3 rfl 6 6 rfl rfl
  have d2 := interval h26 h16 4 4 e26_4 rfl 6 6 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h26 h26 7 7 rfl rfl 6 0 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d7 := interval h13 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t5_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_9 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t8_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t9_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_1 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_1 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t1_2 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t1_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t3_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t5_3 := transport h26 1 5 6 rfl (by decide) (by decide) h26.source e26_5 e26_6
  have t1_4 := transport h26 3 7 4 rfl (by decide) (by decide) e26_3 rfl e26_4
  have t2_1 := transport h26 4 3 7 rfl (by decide) (by decide) e26_4 e26_3 rfl
  have t3_9 := transport h26 5 6 1 rfl (by decide) (by decide) e26_5 e26_6 h26.source
  have t9_5 := transport h26 6 1 5 rfl (by decide) (by decide) e26_6 h26.source e26_5
  have t4_2 := transport h26 7 4 3 rfl (by decide) (by decide) rfl e26_4 e26_3
  have t7_8 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t8_10 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f16 3), (f16 4), (f16 5), (f26 7), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_5.edge t5_3.edge d5 (by decide), ⟨⟨t3_9.edge, t3_9⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
