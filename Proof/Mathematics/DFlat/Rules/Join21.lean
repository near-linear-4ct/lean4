import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue812 (active : Live h u v pc812) :
    ∃ F, Glued h pc812 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e17_3 : f17 3 = (f16 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_3 : f21 3 = (f16 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_4 : f21 4 = (f16 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h16 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h16 h21 4 4 rfl e21_4 5 5 rfl rfl
  have d4 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d5 := interval h21 h15 2 2 h21.target h15.target 8 0 rfl rfl
  have d6 := interval h15 h21 3 5 rfl e21_5 5 5 rfl rfl
  have d7 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t4_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_6 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t6_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t6_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_6 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_5 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t4_2 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t4_3 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_2 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t2_3 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t2_4 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t3_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_4 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t6_9 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t9_8 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t8_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t5_6 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t6_8 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t6_7 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t7_5 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t7_6 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t8_7 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t4_1 := close7 h (show h.graph.degree u = 7 by omega) t4_10 t4_9 t4_6 t4_5 t4_2 t4_3
  refine ⟨(fun i => ([u, (f16 5), (f16 3), (f16 4), u, v, (f15 3), (f33 4), (f17 6), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨((t4_1.rotate h).rotate h).edge, ((t4_1.rotate h).rotate h)⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_3.edge, t4_3⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨(t4_1.rotate h).edge, (t4_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue817 (active : Live h u v pc817) :
    ∃ F, Glued h pc817 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_5 : f33 5 = (f21 7) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h21 3 3 rfl e21_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d5 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d6 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h21 h21 7 7 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_6 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t6_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t6_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_6 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t6_9 := transport h21 5 6 7 rfl (by decide) (by decide) e21_5 e21_6 rfl
  have t9_8 := transport h21 6 7 5 rfl (by decide) (by decide) e21_6 rfl e21_5
  have t8_6 := transport h21 7 5 6 rfl (by decide) (by decide) rfl e21_5 e21_6
  have t5_6 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t6_8 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t6_7 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t7_5 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t7_6 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t8_7 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  refine ⟨(fun i => ([u, (f18 6), (f14 3), (f14 4), u, v, (f15 3), (f33 4), (f21 7), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue819 (active : Live h u v pc819) :
    ∃ F, Glued h pc819 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_5 : f21 5 = (f18 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e33_3 : f33 3 = (f18 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target)).trans rfl
  have e33_6 : f33 6 = (f21 6) := (Frame.forced (side h33 true 1 3 6 rfl (by decide) (by decide) h33.source e33_3) (side h21 true 1 5 6 rfl (by decide) (by decide) h21.source e21_5)).trans rfl
  have e33_5 : f33 5 = (f21 7) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h14 h21 3 3 rfl e21_3 5 5 rfl rfl
  have d4 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d6 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d7 := interval h18 h18 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h21 7 7 rfl rfl 5 5 rfl rfl
  have d10 := interval h21 h21 6 6 rfl rfl 6 6 rfl rfl
  have d11 := interval h33 h33 7 7 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t5_3 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t6_3 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t3_4 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t3_5 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t4_5 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t5_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t4_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t5_7 := transport h18 1 3 2 rfl (by decide) (by decide) h18.source rfl h18.target
  have t6_5 := transport h18 2 1 3 rfl (by decide) (by decide) h18.target h18.source rfl
  have t7_6 := transport h18 3 2 1 rfl (by decide) (by decide) rfl h18.target h18.source
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t5_10 := transport h21 1 6 5 rfl (by decide) (by decide) h21.source rfl e21_5
  have t7_5 := transport h21 5 1 6 rfl (by decide) (by decide) e21_5 h21.source rfl
  have t7_10 := transport h21 5 6 7 rfl (by decide) (by decide) e21_5 rfl rfl
  have t10_9 := transport h21 6 7 5 rfl (by decide) (by decide) rfl rfl e21_5
  have t10_7 := transport h21 6 5 1 rfl (by decide) (by decide) rfl e21_5 h21.source
  have t9_7 := transport h21 7 5 6 rfl (by decide) (by decide) rfl e21_5 rfl
  have t5_11 := transport h33 1 7 6 rfl (by decide) (by decide) h33.source rfl e33_6
  have t6_7 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t7_9 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t7_8 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t8_6 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t8_7 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t9_8 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t10_5 := transport h33 6 1 7 rfl (by decide) (by decide) e33_6 h33.source rfl
  have t11_10 := transport h33 7 6 1 rfl (by decide) (by decide) rfl e33_6 h33.source
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_11 t5_10 t5_7 t5_6 t5_3 t5_4
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f14 3), (f14 4), u, v, (f18 3), (f33 4), (f21 7), (f21 6), (f33 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_11.edge, t5_11⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_4.edge, t5_4⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t6_5.edge t5_11.edge d5 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue820 (active : Live h u v pc820) :
    ∃ F, Glued h pc820 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f16 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e21_3 : f21 3 = (f16 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target)).trans rfl
  have e18_5 : f18 5 = (f16 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e21_4 : f21 4 = (f16 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source rfl)).trans rfl
  have e33_5 : f33 5 = (f21 7) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h21 3 3 rfl e21_3 5 5 rfl rfl
  have d4 := interval h16 h21 4 4 rfl e21_4 5 5 rfl rfl
  have d5 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d6 := interval h21 h15 2 2 h21.target h15.target 8 0 rfl rfl
  have d7 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d8 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h21 7 7 rfl rfl 5 5 rfl rfl
  have d10 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d11 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t5_11 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_10 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t5_7 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t6_5 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t7_6 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t7_5 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_7 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t10_5 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t11_10 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t5_6 := transport h16 1 2 3 rfl (by decide) (by decide) h16.source h16.target rfl
  have t5_3 := transport h16 1 3 4 rfl (by decide) (by decide) h16.source rfl rfl
  have t5_4 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source rfl rfl
  have t6_3 := transport h16 2 3 1 rfl (by decide) (by decide) h16.target rfl h16.source
  have t3_4 := transport h16 3 4 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t3_5 := transport h16 3 1 2 rfl (by decide) (by decide) rfl h16.source h16.target
  have t4_1 := transport h16 4 5 1 rfl (by decide) (by decide) rfl rfl h16.source
  have t4_5 := transport h16 4 1 3 rfl (by decide) (by decide) rfl h16.source rfl
  have t1_5 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source rfl
  have t3_2 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t4_3 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t2_4 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t7_10 := transport h21 5 6 7 rfl (by decide) (by decide) e21_5 e21_6 rfl
  have t10_9 := transport h21 6 7 5 rfl (by decide) (by decide) e21_6 rfl e21_5
  have t9_7 := transport h21 7 5 6 rfl (by decide) (by decide) rfl e21_5 e21_6
  have t6_7 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t7_9 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t7_8 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t8_6 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t8_7 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t9_8 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t5_1 := close7 h (show h.graph.degree u = 7 by omega) t5_11 t5_10 t5_7 t5_6 t5_3 t5_4
  refine ⟨(fun i => ([u, (f16 5), (f18 6), (f16 3), (f16 4), u, v, (f15 3), (f33 4), (f21 7), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨((t5_1.rotate h).rotate h).edge, ((t5_1.rotate h).rotate h)⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t6_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_11.edge, t5_11⟩, ⟨t5_10.edge, t5_10⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨t5_4.edge, t5_4⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t6_7.edge, ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_10.edge, t7_10⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_6.edge))), ⟨⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t6_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_5.edge t5_10.edge d5 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_7.edge, t10_7⟩, ⟨t10_5.edge, t10_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t6_5.edge t5_11.edge d5 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨(t5_1.rotate h).edge, (t5_1.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t5_1.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue823 (active : Live h u v pc823) :
    ∃ F, Glued h pc823 u v F := by
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e21_3 : f21 3 = (f14 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e21_4 : f21 4 = (f14 4) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_3 : f18 3 = (f17 4) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_5 : f21 5 = (f17 4) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e33_3 : f33 3 = (f17 4) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_6 : f21 6 = (f17 5) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e33_6 : f33 6 = (f17 5) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h17 false 4 1 5 rfl (by decide) (by decide) rfl h17.source)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d3 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d4 := interval h14 h14 1 1 h14.source h14.source 7 7 rfl rfl
  have d5 := interval h21 h14 2 2 h21.target h14.target 8 0 rfl rfl
  have d6 := interval h17 h18 4 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h17 6 5 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h33 h33 7 7 rfl rfl 5 5 rfl rfl
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_2 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_2 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t2_3 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t2_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t3_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_9 := transport h17 1 5 4 rfl (by decide) (by decide) h17.source rfl rfl
  have t4_6 := transport h17 1 4 2 rfl (by decide) (by decide) h17.source rfl h17.target
  have t5_4 := transport h17 2 1 4 rfl (by decide) (by decide) h17.target h17.source rfl
  have t6_5 := transport h17 4 2 1 rfl (by decide) (by decide) rfl h17.target h17.source
  have t6_4 := transport h17 4 1 5 rfl (by decide) (by decide) rfl h17.source rfl
  have t6_9 := transport h17 4 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t9_8 := transport h17 5 6 4 rfl (by decide) (by decide) rfl rfl rfl
  have t9_6 := transport h17 5 4 1 rfl (by decide) (by decide) rfl rfl h17.source
  have t8_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t1_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t4_10 := transport h33 1 7 6 rfl (by decide) (by decide) h33.source rfl e33_6
  have t5_6 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t6_8 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t6_7 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t7_5 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t7_6 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t8_7 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  have t9_4 := transport h33 6 1 7 rfl (by decide) (by decide) e33_6 h33.source rfl
  have t10_9 := transport h33 7 6 1 rfl (by decide) (by decide) rfl e33_6 h33.source
  refine ⟨(fun i => ([u, (f18 6), (f14 3), (f14 4), u, v, (f17 4), (f33 4), (f17 6), (f17 5), (f33 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue824 (active : Live h u v pc824) :
    ∃ F, Glued h pc824 u v F := by
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  obtain ⟨f21,h21⟩ := rule rule012_1 (active 21 (by decide +kernel)) rfl
  obtain ⟨f33,h33⟩ := rule rule018_1 (active 33 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f15 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e18_3 : f18 3 = (f15 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e21_5 : f21 5 = (f15 3) := (Frame.forced (side h21 true 1 2 5 rfl (by decide) (by decide) h21.source h21.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e33_3 : f33 3 = (f15 3) := (Frame.forced (side h33 true 1 2 3 rfl (by decide) (by decide) h33.source h33.target) (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target)).trans rfl
  have e17_5 : f17 5 = (f15 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e21_6 : f21 6 = (f15 4) := (Frame.forced (side h21 false 5 1 6 rfl (by decide) (by decide) e21_5 h21.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_6 : f33 6 = (f15 4) := (Frame.forced (side h33 false 3 1 6 rfl (by decide) (by decide) e33_3 h33.source) (side h15 false 3 1 4 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e33_7 : f33 7 = (f15 5) := (Frame.forced (side h33 false 6 1 7 rfl (by decide) (by decide) e33_6 h33.source) (side h15 false 4 1 5 rfl (by decide) (by decide) rfl h15.source)).trans rfl
  have e18_4 : f18 4 = (f17 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_3 : f21 3 = (f17 3) := (Frame.forced (side h21 false 1 2 3 rfl (by decide) (by decide) h21.source h21.target) (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target)).trans rfl
  have e21_7 : f21 7 = (f17 6) := (Frame.forced (side h21 false 5 6 7 rfl (by decide) (by decide) e21_5 e21_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have e33_5 : f33 5 = (f17 6) := (Frame.forced (side h33 false 3 6 5 rfl (by decide) (by decide) e33_3 e33_6) (side h17 false 4 5 6 rfl (by decide) (by decide) e17_4 e17_5)).trans rfl
  have e21_4 : f21 4 = (f18 5) := (Frame.forced (side h21 false 1 3 4 rfl (by decide) (by decide) h21.source e21_3) (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4)).trans rfl
  have d1 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have d2 := interval h17 h17 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h18 h21 5 4 rfl e21_4 5 5 rfl rfl
  have d4 := interval h15 h15 1 1 h15.source h15.source 7 7 rfl rfl
  have d5 := interval h21 h15 2 2 h21.target h15.target 8 0 rfl rfl
  have d6 := interval h15 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h33 h33 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h21 h15 6 4 e21_6 rfl 6 6 rfl rfl
  have d10 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have t4_10 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_9 := transport h15 1 4 3 rfl (by decide) (by decide) h15.source rfl rfl
  have t4_6 := transport h15 1 3 2 rfl (by decide) (by decide) h15.source rfl h15.target
  have t5_4 := transport h15 2 1 3 rfl (by decide) (by decide) h15.target h15.source rfl
  have t6_5 := transport h15 3 2 1 rfl (by decide) (by decide) rfl h15.target h15.source
  have t6_4 := transport h15 3 1 4 rfl (by decide) (by decide) rfl h15.source rfl
  have t9_6 := transport h15 4 3 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t9_4 := transport h15 4 1 5 rfl (by decide) (by decide) rfl h15.source rfl
  have t10_9 := transport h15 5 4 1 rfl (by decide) (by decide) rfl rfl h15.source
  have t4_5 := transport h17 1 2 3 rfl (by decide) (by decide) h17.source h17.target rfl
  have t5_2 := transport h17 2 3 1 rfl (by decide) (by decide) h17.target rfl h17.source
  have t2_4 := transport h17 3 1 2 rfl (by decide) (by decide) rfl h17.source h17.target
  have t6_9 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t9_8 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t8_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t4_2 := transport h18 1 4 5 rfl (by decide) (by decide) h18.source e18_4 rfl
  have t2_1 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl rfl
  have t2_3 := transport h18 4 5 1 rfl (by decide) (by decide) e18_4 rfl h18.source
  have t3_4 := transport h18 5 1 4 rfl (by decide) (by decide) rfl h18.source e18_4
  have t3_2 := transport h18 5 4 6 rfl (by decide) (by decide) rfl e18_4 rfl
  have t1_3 := transport h18 6 5 4 rfl (by decide) (by decide) rfl rfl e18_4
  have t5_6 := transport h33 2 3 4 rfl (by decide) (by decide) h33.target e33_3 rfl
  have t6_8 := transport h33 3 5 4 rfl (by decide) (by decide) e33_3 e33_5 rfl
  have t6_7 := transport h33 3 4 2 rfl (by decide) (by decide) e33_3 rfl h33.target
  have t7_5 := transport h33 4 2 3 rfl (by decide) (by decide) rfl h33.target e33_3
  have t7_6 := transport h33 4 3 5 rfl (by decide) (by decide) rfl e33_3 e33_5
  have t8_7 := transport h33 5 4 3 rfl (by decide) (by decide) e33_5 rfl e33_3
  refine ⟨(fun i => ([u, (f18 6), (f17 3), (f18 5), u, v, (f15 3), (f33 4), (f17 6), (f15 4), (f15 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_2.edge t2_1.edge d2 (by decide), ⟨⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t5_2.edge, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_2.edge t2_3.edge d2 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_10.edge, t4_10⟩, ⟨t4_9.edge, t4_9⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_4.edge t4_9.edge d4 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_6.edge, t9_6⟩, ⟨t9_4.edge, t9_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t5_4.edge t4_10.edge d4 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
