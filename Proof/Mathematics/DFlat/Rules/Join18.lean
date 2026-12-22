import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue602 (active : Live h u v pc602) :
    ∃ F, Glued h pc602 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_3 : f21 3 = (f16 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_4 : f21 4 = (f16 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d5 := interval h21 h15 2 2 h21.target h15.target 8 0 rfl rfl
  have d6 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d7 := interval h16 h21 4 4 rfl e21_4 5 5 rfl rfl
  have d8 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d9 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_8 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t8_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t8_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_8 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_5 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t4_6 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_7 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_6 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t6_7 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t6_4 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t7_2 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t7_4 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t8_9 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t9_10 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t10_8 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_3 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t7_6 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t3_7 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t4_2 := close7 h (show h.graph.degree u = 7 by omega) t4_1 t4_9 t4_8 t4_5 t4_6 t4_7
  refine ⟨(fun i => ([u, (f15 5), (f16 5), (f18 6), u, v, (f16 3), (f16 4), (f15 3), (f15 4), (f17 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨(t4_2.rotate h).edge, (t4_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨((t4_2.rotate h).rotate h).edge, ((t4_2.rotate h).rotate h)⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_6.edge t6_3.edge d6 (by decide), ⟨⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_2.edge, t4_2⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_9.edge, t8_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_8.edge))) d8 (by decide), ⟨⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue619 (active : Live h u v pc619) :
    ∃ F, Glued h pc619 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d6 := interval h13 h22 3 3 rfl e22_3 5 5 rfl rfl
  have d7 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d9 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d10 := interval h22 h22 7 7 rfl rfl 5 5 rfl rfl
  have t4_7 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t7_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_5 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t4_8 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_9 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_8 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t8_9 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_4 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t9_2 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_4 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_7 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t7_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t8_10 := transport h22 5 7 6 rfl (by decide) (by decide) e22_5 rfl e22_6
  have t9_8 := transport h22 6 5 7 rfl (by decide) (by decide) e22_6 e22_5 rfl
  have t10_9 := transport h22 7 6 5 rfl (by decide) (by decide) rfl e22_6 e22_5
  have t4_2 := close7 h (show h.graph.degree u = 7 by omega) t4_1 t4_7 t4_6 t4_5 t4_8 t4_9
  refine ⟨(fun i => ([u, (f15 5), (f16 5), (f17 6), u, v, (f13 3), (f13 4), (f16 3), (f16 4), (f22 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_7.edge, t1_7⟩, ⟨(t4_2.rotate h).edge, (t4_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨((t4_2.rotate h).rotate h).edge, ((t4_2.rotate h).rotate h)⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))) d6 (by decide), ⟨⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_2.edge, t4_2⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_3.edge, t7_3⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t5_8.edge, ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_8.edge t8_9.edge d8 (by decide), ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue627 (active : Live h u v pc627) :
    ∃ F, Glued h pc627 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d5 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d6 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h16 h22 3 5 rfl e22_5 5 5 rfl rfl
  have d8 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t3_6 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_5 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t5_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t5_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t6_5 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t6_3 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_6 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t3_4 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t3_7 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t3_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_7 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t7_8 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t7_3 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t8_2 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_3 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_3 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t3_2 := close7 h (show h.graph.degree u = 7 by omega) t3_1 t3_6 t3_5 t3_4 t3_7 t3_8
  refine ⟨(fun i => ([u, (f15 5), (f16 5), u, v, (f13 3), (f13 4), (f16 3), (f16 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨(t3_2.rotate h).edge, (t3_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t3_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_3.edge t3_2.edge d3 (by decide), ⟨⟨((t3_2.rotate h).rotate h).edge, ((t3_2.rotate h).rotate h)⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_2.edge, t3_2⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_7.edge, t4_7⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t4_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_2.edge, t8_2⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue631 (active : Live h u v pc631) :
    ∃ F, Glued h pc631 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_5 : f22 5 = (f17 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e22_6 : f22 6 = (f18 5) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d5 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d6 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h22 h18 6 5 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t3_6 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_5 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t5_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t5_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t6_5 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t6_3 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_6 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t3_4 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t4_7 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t7_3 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t5_6 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t6_2 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t2_5 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t3_7 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t7_8 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t8_3 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  refine ⟨(fun i => ([u, (f15 5), (f17 6), u, v, (f13 3), (f13 4), (f17 3), (f18 5), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))) d5 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_7.edge, t4_7⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t4_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue633 (active : Live h u v pc633) :
    ∃ F, Glued h pc633 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e22_3 : f22 3 = (f13 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e22_4 : f22 4 = (f13 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d4 := interval h22 h13 2 2 h22.target h13.target 8 0 rfl rfl
  have d5 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d6 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t3_6 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t3_5 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t4_3 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t5_4 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t5_3 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t6_5 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t3_4 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t3_7 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t3_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_7 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t7_8 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t7_3 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t8_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_3 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_3 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t5_6 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t6_2 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t2_5 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  refine ⟨(fun i => ([u, (f16 5), (f17 6), u, v, (f13 3), (f13 4), (f16 3), (f16 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t4_3.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))) d3 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))) d5 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_8.edge, t3_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_7.edge, t4_7⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t4_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_3.edge, t8_3⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue634 (active : Live h u v pc634) :
    ∃ F, Glued h pc634 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f22,h22⟩ := rule rule012_2 (active 22 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e22_3 : f22 3 = (f15 3) := (Frame.forced (side h22 true 1 2 3 rfl (by decide) (by decide) h22.source h22.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e22_4 : f22 4 = (f15 4) := (Frame.forced (side h22 false 3 1 4 rfl (by decide) (by decide) e22_3 h22.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e22_5 : f22 5 = (f16 3) := (Frame.forced (side h22 false 1 2 5 rfl (by decide) (by decide) h22.source h22.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_6 : f22 6 = (f16 4) := (Frame.forced (side h22 false 1 5 6 rfl (by decide) (by decide) h22.source e22_5) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e22_7 : f22 7 = (f18 6) := (Frame.forced (side h22 true 5 6 7 rfl (by decide) (by decide) e22_5 e22_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d5 := interval h22 h15 2 2 h22.target h15.target 8 0 rfl rfl
  have d6 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h15 h22 4 4 rfl e22_4 5 5 rfl rfl
  have d8 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d9 := interval h22 h16 6 4 e22_6 rfl 6 6 rfl rfl
  have d10 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_7 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_6 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t6_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t6_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t7_6 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t7_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t1_7 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_5 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t4_8 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_9 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_8 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t8_9 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_4 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t9_2 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t9_4 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t2_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_7 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t7_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t8_10 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t9_8 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t10_9 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t4_2 := close7 h (show h.graph.degree u = 7 by omega) t4_1 t4_7 t4_6 t4_5 t4_8 t4_9
  refine ⟨(fun i => ([u, (f15 5), (f16 5), (f17 6), u, v, (f15 3), (f15 4), (f16 3), (f16 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_7.edge, t1_7⟩, ⟨(t4_2.rotate h).edge, (t4_2.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_2.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨((t4_2.rotate h).rotate h).edge, ((t4_2.rotate h).rotate h)⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))) d6 (by decide), ⟨⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_2.edge, t4_2⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_4.edge t4_7.edge d4 (by decide), ⟨⟨t7_3.edge, t7_3⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t5_8.edge, ⟨⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_8.edge t8_9.edge d8 (by decide), ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_4.edge, t9_4⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
