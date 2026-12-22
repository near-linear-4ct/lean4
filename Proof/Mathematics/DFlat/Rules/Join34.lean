import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue1262 (active : Live h u v pc1262) :
    ∃ F, Glued h pc1262 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_3 : f34 3 = (f16 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_6 : f34 6 = (f16 4) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_7 : f34 7 = (f16 5) := (Frame.forced (side h34 false 1 6 7 rfl (by decide) (by decide) h34.source e34_6) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_5 : f34 5 = (f22 7) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6)).trans rfl
  have d1 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d2 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h22 h22 7 7 rfl rfl 5 5 rfl rfl
  have d4 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d5 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d7 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d8 := interval h15 h22 3 3 rfl e22_3 5 5 rfl rfl
  have d9 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t6_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_8 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t8_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t8_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_8 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_1 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_1 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t1_4 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t1_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t4_5 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t4_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t5_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_3 := transport h22 5 7 6 rfl (by decide) (by decide) e22_5 rfl e22_6
  have t4_1 := transport h22 6 5 7 rfl (by decide) (by decide) e22_6 e22_5 rfl
  have t3_4 := transport h22 7 6 5 rfl (by decide) (by decide) rfl e22_6 e22_5
  have t7_2 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t1_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t1_2 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t2_3 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t2_1 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t3_1 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t8_9 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t9_11 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t11_8 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t6_5 := close7 h (show h.graph.degree u = 7 by omega) t6_10 t6_9 t6_8 t6_7 t6_1 t6_4
  refine ⟨(fun i => ([u, (f16 3), (f34 4), (f22 7), (f16 4), (f16 5), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨((t6_5.rotate h).rotate h).edge, ((t6_5.rotate h).rotate h)⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t6_5.rotate h).edge, (t6_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))) d8 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1265 (active : Live h u v pc1265) :
    ∃ F, Glued h pc1265 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e34_3 : f34 3 = (f18 4) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e34_6 : f34 6 = (f18 5) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d2 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d5 := interval h34 h34 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d8 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d9 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t6_9 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t9_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t6_1 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t7_1 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t1_3 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t1_4 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t1_6 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t4_6 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t4_1 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t3_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_4 := transport h34 1 6 7 rfl (by decide) (by decide) h34.source e34_6 rfl
  have t7_2 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t1_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t1_2 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t2_3 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t2_1 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t3_1 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t4_5 := transport h34 6 7 1 rfl (by decide) (by decide) e34_6 rfl h34.source
  have t5_6 := transport h34 7 1 6 rfl (by decide) (by decide) rfl h34.source e34_6
  have t6_10 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t8_9 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t9_11 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t9_6 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t10_9 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t11_8 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t6_5 := close7 h (show h.graph.degree u = 7 by omega) t6_10 t6_9 t6_8 t6_7 t6_1 t6_4
  refine ⟨(fun i => ([u, (f18 4), (f34 4), (f18 6), (f18 5), (f34 7), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨((t6_5.rotate h).rotate h).edge, ((t6_5.rotate h).rotate h)⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t6_5.rotate h).edge, (t6_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))) d8 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1266 (active : Live h u v pc1266) :
    ∃ F, Glued h pc1266 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e43_3 : f43 3 = (f15 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_4 : f43 4 = (f15 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 false 4 1 5 rfl (by decide) (by decide) e43_4 h43.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e22_5 : f22 5 = (f18 4) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e34_3 : f34 3 = (f18 4) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e34_6 : f34 6 = (f18 5) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h18 h22 4 5 rfl e22_5 5 5 rfl rfl
  have d2 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d5 := interval h34 h34 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d7 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d8 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d9 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t6_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_8 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t8_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t8_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_8 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_7 := transport h18 1 2 4 rfl (by decide) (by decide) h18.source h18.target rfl
  have t6_1 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source rfl rfl
  have t7_1 := transport h18 2 4 1 rfl (by decide) (by decide) h18.target rfl h18.source
  have t1_3 := transport h18 4 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t1_4 := transport h18 4 5 1 rfl (by decide) (by decide) rfl rfl h18.source
  have t1_6 := transport h18 4 1 2 rfl (by decide) (by decide) rfl h18.source h18.target
  have t4_6 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source rfl
  have t4_1 := transport h18 5 4 6 rfl (by decide) (by decide) rfl rfl rfl
  have t3_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_4 := transport h34 1 6 7 rfl (by decide) (by decide) h34.source e34_6 rfl
  have t7_2 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t1_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t1_2 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t2_3 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t2_1 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t3_1 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t4_5 := transport h34 6 7 1 rfl (by decide) (by decide) e34_6 rfl h34.source
  have t5_6 := transport h34 7 1 6 rfl (by decide) (by decide) rfl h34.source e34_6
  have t8_9 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t9_11 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t11_8 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t6_5 := close7 h (show h.graph.degree u = 7 by omega) t6_10 t6_9 t6_8 t6_7 t6_1 t6_4
  refine ⟨(fun i => ([u, (f18 4), (f34 4), (f18 6), (f18 5), (f34 7), u, v, (f15 3), (f15 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨((t6_5.rotate h).rotate h).edge, ((t6_5.rotate h).rotate h)⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t6_5.rotate h).edge, (t6_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))) d8 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1268 (active : Live h u v pc1268) :
    ∃ F, Glued h pc1268 u v F := by
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_3 : f34 3 = (f16 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_6 : f34 6 = (f16 4) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_7 : f34 7 = (f16 5) := (Frame.forced (side h34 false 1 6 7 rfl (by decide) (by decide) h34.source e34_6) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_3 : f22 3 = (f18 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e43_3 : f43 3 = (f18 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have e43_4 : f43 4 = (f22 4) := (Frame.forced (side h43 true 1 3 4 rfl (by decide) (by decide) h43.source e43_3) (side h22 true 1 3 4 rfl (by decide) (by decide) h22.source e22_3)).trans rfl
  have d1 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d2 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d5 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h16 h16 1 1 h16.source h16.source 7 7 rfl rfl
  have d7 := interval h22 h16 2 2 h22.target h16.target 8 0 rfl rfl
  have d8 := interval h18 h18 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h22 h22 4 4 rfl rfl 5 5 rfl rfl
  have d10 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_1 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_1 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t1_4 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t1_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t4_5 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t4_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t5_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_8 := transport h18 1 3 2 rfl (by decide) (by decide) h18.source rfl h18.target
  have t7_6 := transport h18 2 1 3 rfl (by decide) (by decide) h18.target h18.source rfl
  have t8_7 := transport h18 3 2 1 rfl (by decide) (by decide) rfl h18.target h18.source
  have t1_3 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_1 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t3_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_9 := transport h22 1 4 3 rfl (by decide) (by decide) h22.source rfl e22_3
  have t8_6 := transport h22 3 1 4 rfl (by decide) (by decide) e22_3 h22.source rfl
  have t9_8 := transport h22 4 3 1 rfl (by decide) (by decide) rfl e22_3 h22.source
  have t7_2 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t1_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t1_2 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t2_3 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t2_1 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t3_1 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t6_10 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t8_9 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t9_11 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t9_6 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t10_9 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t11_8 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t6_5 := close7 h (show h.graph.degree u = 7 by omega) t6_10 t6_9 t6_8 t6_7 t6_1 t6_4
  refine ⟨(fun i => ([u, (f16 3), (f34 4), (f18 6), (f16 4), (f16 5), u, v, (f18 3), (f22 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨((t6_5.rotate h).rotate h).edge, ((t6_5.rotate h).rotate h)⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t6_5.rotate h).edge, (t6_5.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_5.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))) d8 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1283 (active : Live h u v pc1283) :
    ∃ F, Glued h pc1283 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e43_5 : f43 5 = (f15 5) := (Frame.forced (side h43 true 1 4 5 rfl (by decide) (by decide) h43.source e43_4) (side h15 true 1 4 5 rfl (by decide) (by decide) h15.source e15_4)).trans rfl
  have d1 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d2 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d3 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d6 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d7 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d8 := interval h13 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d9 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t6_9 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t6_8 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t7_6 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t8_7 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t8_6 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t9_8 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t6_7 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t6_1 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t7_1 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t1_4 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t1_6 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t4_6 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t6_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t9_6 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_5 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_3 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t7_2 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t1_7 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t2_1 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t2_7 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t3_2 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t3_7 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t5_3 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t8_9 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t9_11 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t11_8 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  refine ⟨(fun i => ([u, (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f13 3), (f13 4), (f15 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t7_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_7.edge, t2_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t7_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t7_5.edge, ⟨⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_10.edge, t6_10⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_1.edge, t6_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_3.edge, t7_3⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_1.edge, t7_1⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t7_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_6.edge t6_10.edge d6 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_8.edge))) d8 (by decide), ⟨⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1287 (active : Live h u v pc1287) :
    ∃ F, Glued h pc1287 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f40,h40⟩ := rule rule021_2 (active 40 (by decide +kernel)) rfl
  obtain ⟨f43,h43⟩ := rule rule023_1 (active 43 (by decide +kernel)) rfl
  have e43_3 : f43 3 = (f13 3) := (Frame.forced (side h43 true 1 2 3 rfl (by decide) (by decide) h43.source h43.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e43_4 : f43 4 = (f13 4) := (Frame.forced (side h43 false 3 1 4 rfl (by decide) (by decide) e43_3 h43.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e40_3 : f40 3 = (f14 3) := (Frame.forced (side h40 false 1 2 3 rfl (by decide) (by decide) h40.source h40.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e40_6 : f40 6 = (f14 4) := (Frame.forced (side h40 false 1 3 6 rfl (by decide) (by decide) h40.source e40_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h40 h14 3 3 e40_3 rfl 6 6 rfl rfl
  have d3 := interval h40 h40 4 4 rfl rfl 6 6 rfl rfl
  have d4 := interval h40 h40 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d6 := interval h40 h40 7 7 rfl rfl 6 0 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h13 h40 2 2 h13.target h40.target 7 7 rfl rfl
  have d9 := interval h13 h43 3 3 rfl e43_3 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h43 h43 5 5 rfl rfl 5 5 rfl rfl
  have d12 := interval h43 h43 6 6 rfl rfl 7 0 rfl rfl
  have t7_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t7_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t8_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_5 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_7 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t5_7 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t7_5 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t5_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t8_6 := transport h40 2 7 5 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_4 := transport h40 2 5 4 rfl (by decide) (by decide) h40.target rfl rfl
  have t8_3 := transport h40 2 4 3 rfl (by decide) (by decide) h40.target rfl e40_3
  have t2_8 := transport h40 3 2 4 rfl (by decide) (by decide) e40_3 h40.target rfl
  have t3_2 := transport h40 4 3 2 rfl (by decide) (by decide) rfl e40_3 h40.target
  have t3_8 := transport h40 4 2 5 rfl (by decide) (by decide) rfl h40.target rfl
  have t4_3 := transport h40 5 4 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t4_8 := transport h40 5 2 7 rfl (by decide) (by decide) rfl h40.target rfl
  have t6_4 := transport h40 7 5 2 rfl (by decide) (by decide) rfl rfl h40.target
  have t7_11 := transport h43 1 5 4 rfl (by decide) (by decide) h43.source rfl e43_4
  have t9_10 := transport h43 3 4 6 rfl (by decide) (by decide) e43_3 e43_4 rfl
  have t10_12 := transport h43 4 6 3 rfl (by decide) (by decide) e43_4 rfl e43_3
  have t10_7 := transport h43 4 1 5 rfl (by decide) (by decide) e43_4 h43.source rfl
  have t11_10 := transport h43 5 4 1 rfl (by decide) (by decide) rfl e43_4 h43.source
  have t12_9 := transport h43 6 3 4 rfl (by decide) (by decide) rfl e43_3 e43_4
  have t7_1 := close7 h (show h.graph.degree u = 7 by omega) t7_11 t7_10 t7_9 t7_8 t7_2 t7_5
  refine ⟨(fun i => ([u, (f16 5), (f14 3), (f40 4), (f40 5), (f14 4), (f40 7), u, v, (f13 3), (f13 4), (f43 5), (f43 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t8_7.edge t7_1.edge d7 (by decide), ⟨⟨((t7_1.rotate h).rotate h).edge, ((t7_1.rotate h).rotate h)⟩, ⟨t1_7.edge, t1_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t8_4.edge, ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t8_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_12.edge, t10_12⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t7_1.rotate h).edge, (t7_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t7_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_9.edge))) d9 (by decide), ⟨⟨t12_9.edge, t12_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
