import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue917 (active : Live h u v pc917) :
    ∃ F, Glued h pc917 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e34_3 : f34 3 = (f17 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have e34_6 : f34 6 = (f18 5) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 rfl)).trans rfl
  have d1 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d2 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h33 h15 6 4 e33_6 rfl 6 6 rfl rfl
  have d5 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d7 := interval h33 h15 2 2 h33.target h15.target 8 0 rfl rfl
  have d8 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d10 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d11 := interval h34 h18 6 5 e34_6 rfl 6 6 rfl rfl
  have d12 := interval h34 h34 7 7 rfl rfl 5 5 rfl rfl
  have t6_5 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_4 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t6_1 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t7_6 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t1_7 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t1_6 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t4_1 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_6 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t5_4 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t6_7 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t7_8 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t8_6 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t1_4 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t4_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_1 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_8 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t8_10 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t8_11 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t11_6 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t11_8 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t10_11 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  have t7_1 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t1_3 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t1_2 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t2_7 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t2_1 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t3_2 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t6_11 := transport h34 1 6 7 rfl (by decide) (by decide) h34.source e34_6 rfl
  have t7_9 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t8_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t8_9 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t9_10 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t9_8 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t10_8 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t11_12 := transport h34 6 7 1 rfl (by decide) (by decide) e34_6 rfl h34.source
  have t12_6 := transport h34 7 1 6 rfl (by decide) (by decide) rfl h34.source e34_6
  have t6_12 := close7 h (show h.graph.degree u = 7 by omega) t6_5 t6_4 t6_1 t6_7 t6_8 t6_11
  refine ⟨(fun i => ([u, (f15 3), (f33 4), (f17 6), (f15 4), (f15 5), u, v, (f17 3), (f34 4), (f18 6), (f18 5), (f34 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_7.edge))), ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨(t6_12.rotate h).edge, (t6_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_12.edge, t6_12⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_1.edge, t7_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_6.edge, t11_6⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t7_6.edge t6_12.edge d6 (by decide), ⟨⟨((t6_12.rotate h).rotate h).edge, ((t6_12.rotate h).rotate h)⟩, ⟨t12_6.edge, t12_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue918 (active : Live h u v pc918) :
    ∃ F, Glued h pc918 u v F := by
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_3 : f34 3 = (f16 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_6 : f34 6 = (f16 4) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_7 : f34 7 = (f16 5) := (Frame.forced (side h34 false 1 6 7 rfl (by decide) (by decide) h34.source e34_6) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e33_3 : f33 3 = (f17 4) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e33_6 : f33 6 = (f17 5) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e34_5 : f34 5 = (f18 6) := (Frame.forced (side h34 true 3 6 5 rfl (by decide) (by decide) e34_3 e34_6) (side h18 true 4 5 6 rfl (by decide) (by decide) e18_4 e18_5)).trans rfl
  have d1 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d2 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h33 h17 6 5 e33_6 rfl 6 6 rfl rfl
  have d5 := interval h33 h33 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h16 h16 1 1 h16.source h16.source 7 7 rfl rfl
  have d7 := interval h33 h16 2 2 h33.target h16.target 8 0 rfl rfl
  have d8 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d9 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d10 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d11 := interval h34 h16 6 4 e34_6 rfl 6 6 rfl rfl
  have d12 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have t6_7 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t6_8 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_11 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_8 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t8_11 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t8_6 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t11_12 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t11_6 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t12_6 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_4 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t6_1 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t7_6 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t1_7 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t1_6 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t1_4 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t4_3 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t4_1 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t3_1 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_10 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t11_8 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t10_11 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_5 := transport h33 1 7 6 rfl (by decide) (by decide) h33.source rfl e33_6
  have t7_1 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t1_3 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t1_2 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t2_7 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t2_1 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t3_2 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t4_6 := transport h33 6 1 7 rfl (by decide) (by decide) e33_6 h33.source rfl
  have t5_4 := transport h33 7 6 1 rfl (by decide) (by decide) rfl e33_6 h33.source
  have t7_9 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t8_7 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t8_9 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl e34_5
  have t9_10 := transport h34 4 5 3 rfl (by decide) (by decide) rfl e34_5 e34_3
  have t9_8 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t10_8 := transport h34 5 3 4 rfl (by decide) (by decide) e34_5 e34_3 rfl
  have t6_12 := close7 h (show h.graph.degree u = 7 by omega) t6_5 t6_4 t6_1 t6_7 t6_8 t6_11
  refine ⟨(fun i => ([u, (f17 4), (f33 4), (f17 6), (f17 5), (f33 7), u, v, (f16 3), (f34 4), (f18 6), (f16 4), (f16 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, trivial⟩⟩,
    ⟨d2, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_7.edge))), ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_6.edge t6_4.edge d6 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t7_6.edge t6_5.edge d6 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨(t6_12.rotate h).edge, (t6_12.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t6_12.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_11.edge, t6_11⟩, ⟨t6_12.edge, t6_12⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_1.edge, t7_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_11.edge, t8_11⟩, trivial⟩⟩,
    ⟨d9, one h t7_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_8.edge t8_11.edge d8 (by decide), ⟨⟨t11_12.edge, t11_12⟩, ⟨t11_6.edge, t11_6⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, two h t7_6.edge t6_12.edge d6 (by decide), ⟨⟨((t6_12.rotate h).rotate h).edge, ((t6_12.rotate h).rotate h)⟩, ⟨t12_6.edge, t12_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue935 (active : Live h u v pc935) :
    ∃ F, Glued h pc935 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f34,h34⟩ := rule rule018_2 (active 34 (by decide +kernel)) rfl
  obtain ⟨f35,h35⟩ := rule rule019_1 (active 35 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e35_3 : f35 3 = (f13 3) := (Frame.forced (side h35 true 1 2 3 rfl (by decide) (by decide) h35.source h35.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e35_4 : f35 4 = (f13 4) := (Frame.forced (side h35 false 3 1 4 rfl (by decide) (by decide) e35_3 h35.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_3 : f34 3 = (f16 3) := (Frame.forced (side h34 false 1 2 3 rfl (by decide) (by decide) h34.source h34.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e34_6 : f34 6 = (f16 4) := (Frame.forced (side h34 false 1 3 6 rfl (by decide) (by decide) h34.source e34_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e34_7 : f34 7 = (f16 5) := (Frame.forced (side h34 false 1 6 7 rfl (by decide) (by decide) h34.source e34_6) (side h16 false 1 4 5 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e35_7 : f35 7 = (f16 4) := (align h35 h16 5 2 7 4 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have e35_6 : f35 6 = (f16 5) := (align h35 h16 4 3 6 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h13.source ▸ h13.exact 1 7 rfl rfl (by decide))).trans rfl
  have d1 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h34 h34 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h34 h34 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h34 h16 6 4 e34_6 rfl 6 6 rfl rfl
  have d6 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d7 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d8 := interval h34 h13 2 2 h34.target h13.target 8 0 rfl rfl
  have d9 := interval h35 h13 3 3 e35_3 rfl 6 6 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h35 h35 5 5 rfl rfl 6 6 rfl rfl
  have t7_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t7_9 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t8_7 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t9_8 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t9_7 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_9 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t7_8 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t7_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t7_5 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t8_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_5 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_7 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t5_6 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t5_7 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_7 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t9_10 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t10_1 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t1_9 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t8_3 := transport h34 2 4 3 rfl (by decide) (by decide) h34.target rfl e34_3
  have t2_8 := transport h34 3 2 4 rfl (by decide) (by decide) e34_3 h34.target rfl
  have t2_3 := transport h34 3 4 5 rfl (by decide) (by decide) e34_3 rfl rfl
  have t2_4 := transport h34 3 5 6 rfl (by decide) (by decide) e34_3 rfl e34_6
  have t3_4 := transport h34 4 5 3 rfl (by decide) (by decide) rfl rfl e34_3
  have t3_2 := transport h34 4 3 2 rfl (by decide) (by decide) rfl e34_3 h34.target
  have t4_5 := transport h34 5 6 3 rfl (by decide) (by decide) rfl e34_6 e34_3
  have t4_2 := transport h34 5 3 4 rfl (by decide) (by decide) rfl e34_3 rfl
  have t5_2 := transport h34 6 3 5 rfl (by decide) (by decide) e34_6 e34_3 rfl
  have t7_6 := transport h35 1 6 5 rfl (by decide) (by decide) h35.source e35_6 rfl
  have t7_11 := transport h35 1 5 4 rfl (by decide) (by decide) h35.source rfl e35_4
  have t10_7 := transport h35 4 1 5 rfl (by decide) (by decide) e35_4 h35.source rfl
  have t11_10 := transport h35 5 4 1 rfl (by decide) (by decide) rfl e35_4 h35.source
  have t11_7 := transport h35 5 1 6 rfl (by decide) (by decide) rfl h35.source e35_6
  have t6_11 := transport h35 6 5 1 rfl (by decide) (by decide) e35_6 rfl h35.source
  refine ⟨(fun i => ([u, (f17 6), (f16 3), (f34 4), (f34 5), (f16 4), (f16 5), u, v, (f13 3), (f13 4), (f35 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))) d9 (by decide), ⟨⟨t1_9.edge, t1_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t8_2.edge, ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_8.edge, t2_8⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_5.edge, t2_5⟩, trivial⟩⟩,
    ⟨d3, one h t8_3.edge, ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t8_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t8_2.edge t2_5.edge d2 (by decide), ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_2.edge, t5_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t8_7.edge t7_6.edge d7 (by decide), ⟨⟨t6_11.edge, t6_11⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t8_7.edge, ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_11.edge, t7_11⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, .self 2, ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_2.edge, t8_2⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨t9_10.edge, t9_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t8_7.edge t7_10.edge d7 (by decide), ⟨⟨t10_1.edge, t10_1⟩, ⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t8_7.edge t7_11.edge d7 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_7.edge, t11_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue951 (active : Live h u v pc951) :
    ∃ F, Glued h pc951 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  obtain ⟨f36,h36⟩ := rule rule019_2 (active 36 (by decide +kernel)) rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e36_3 : f36 3 = (f14 3) := (Frame.forced (side h36 false 1 2 3 rfl (by decide) (by decide) h36.source h36.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e36_4 : f36 4 = (f14 4) := (Frame.forced (side h36 false 1 3 4 rfl (by decide) (by decide) h36.source e36_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e36_7 : f36 7 = (f15 4) := (align h15 h36 2 5 4 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have e36_6 : f36 6 = (f15 5) := (align h15 h36 3 4 5 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 7 from h14.source ▸ h14.exact 1 7 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d3 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h33 h33 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h33 h14 2 2 h33.target h14.target 8 0 rfl rfl
  have d7 := interval h36 h14 3 3 e36_3 rfl 6 6 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h36 h36 5 5 rfl rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h33 h15 6 4 e33_6 rfl 6 6 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_11 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_2 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t2_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t2_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_2 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t11_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_11 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t7_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_2 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t2_11 := transport h33 3 6 5 rfl (by decide) (by decide) e33_3 e33_6 rfl
  have t2_4 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 rfl rfl
  have t2_3 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t3_6 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t3_2 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 rfl
  have t4_3 := transport h33 5 4 3 rfl (by decide) (by decide) rfl rfl e33_3
  have t4_2 := transport h33 5 3 6 rfl (by decide) (by decide) rfl e33_3 e33_6
  have t11_4 := transport h33 6 5 3 rfl (by decide) (by decide) e33_6 rfl e33_3
  have t5_8 := transport h36 1 4 5 rfl (by decide) (by decide) h36.source e36_4 rfl
  have t5_9 := transport h36 1 5 6 rfl (by decide) (by decide) h36.source rfl e36_6
  have t8_9 := transport h36 4 5 1 rfl (by decide) (by decide) e36_4 rfl h36.source
  have t9_10 := transport h36 5 6 1 rfl (by decide) (by decide) rfl e36_6 h36.source
  have t9_5 := transport h36 5 1 4 rfl (by decide) (by decide) rfl h36.source e36_4
  have t10_5 := transport h36 6 1 5 rfl (by decide) (by decide) e36_6 h36.source rfl
  refine ⟨(fun i => ([u, (f18 6), (f15 3), (f33 4), (f33 5), u, v, (f14 3), (f14 4), (f36 5), (f15 5), (f15 4)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_7.edge t7_1.edge d7 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_11.edge, t2_11⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_8.edge, t5_8⟩, ⟨t5_9.edge, t5_9⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_11.edge, t5_11⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_2.edge, t6_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_1.edge, t7_1⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_5.edge t5_9.edge d5 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_5.edge, t9_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_11.edge, t10_11⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t6_5.edge t5_11.edge d5 (by decide), ⟨⟨t11_4.edge, t11_4⟩, ⟨t11_2.edge, t11_2⟩, ⟨t11_5.edge, t11_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue975 (active : Live h u v pc975) :
    ∃ F, Glued h pc975 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d7 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d8 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d9 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t5_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t10_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t5_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t3_4 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t4_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_7 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t6_8 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t6_9 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_8 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t8_9 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t8_6 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t9_11 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_6 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t11_6 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  have t5_4 := close7 h (show h.graph.degree u = 7 by omega) t5_1 t5_10 t5_7 t5_6 t5_2 t5_3
  refine ⟨(fun i => ([u, (f15 5), (f14 3), (f14 4), (f16 5), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_10.edge, t1_10⟩, ⟨(t5_4.rotate h).edge, (t5_4.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_4.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_5.edge, t2_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_5.edge t5_4.edge d5 (by decide), ⟨⟨((t5_4.rotate h).rotate h).edge, ((t5_4.rotate h).rotate h)⟩, ⟨t4_5.edge, t4_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_4.edge, t5_4⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_9.edge, t6_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue983 (active : Live h u v pc983) :
    ∃ F, Glued h pc983 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f39,h39⟩ := rule rule021_1 (active 39 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e39_3 : f39 3 = (f13 3) := (Frame.forced (side h39 true 1 2 3 rfl (by decide) (by decide) h39.source h39.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e39_6 : f39 6 = (f13 4) := (Frame.forced (side h39 false 3 1 6 rfl (by decide) (by decide) e39_3 h39.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have d1 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d4 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d6 := interval h13 h39 2 2 h13.target h39.target 7 7 rfl rfl
  have d7 := interval h39 h13 3 3 e39_3 rfl 6 6 rfl rfl
  have d8 := interval h39 h39 4 4 rfl rfl 6 6 rfl rfl
  have d9 := interval h39 h39 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d11 := interval h39 h39 7 7 rfl rfl 6 0 rfl rfl
  have t5_10 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t5_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t6_5 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_6 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_5 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t10_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_1 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t1_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_2 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t10_5 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t2_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t7_10 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t10_4 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t4_7 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t6_7 := transport h39 2 3 4 rfl (by decide) (by decide) h39.target e39_3 rfl
  have t6_8 := transport h39 2 4 5 rfl (by decide) (by decide) h39.target rfl rfl
  have t6_9 := transport h39 2 5 7 rfl (by decide) (by decide) h39.target rfl rfl
  have t7_8 := transport h39 3 4 2 rfl (by decide) (by decide) e39_3 rfl h39.target
  have t8_9 := transport h39 4 5 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t8_6 := transport h39 4 2 3 rfl (by decide) (by decide) rfl h39.target e39_3
  have t9_11 := transport h39 5 7 2 rfl (by decide) (by decide) rfl rfl h39.target
  have t9_6 := transport h39 5 2 4 rfl (by decide) (by decide) rfl h39.target rfl
  have t11_6 := transport h39 7 2 5 rfl (by decide) (by decide) rfl h39.target rfl
  refine ⟨(fun i => ([u, (f14 4), (f15 5), (f14 3), (f17 6), u, v, (f13 3), (f39 4), (f39 5), (f13 4), (f39 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_3.edge t3_1.edge d3 (by decide), ⟨⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_10.edge, t2_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_7.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))) d7 (by decide), ⟨⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_9.edge, t6_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_10.edge, t7_10⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_11.edge, t9_11⟩, ⟨t9_6.edge, t9_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_4.edge, t10_4⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_6.edge))), ⟨⟨t11_6.edge, t11_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_11.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
