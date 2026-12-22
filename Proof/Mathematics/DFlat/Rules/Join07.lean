import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue236 (active : Live h u v pc236) :
    ∃ F, Glued h pc236 u v F := by
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 e5_4)).trans rfl
  have d1 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h7 h7 5 5 rfl rfl 5 6 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h3 1 1 h7.source h3.source 6 6 rfl rfl
  have d6 := interval h5 h3 2 2 h5.target h3.target 6 0 rfl rfl
  have d7 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_7 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t7_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t7_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t8_7 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t5_6 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t5_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t6_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_5 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_5 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t7_8 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t8_9 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl rfl
  have t1_3 := transport h7 3 5 4 rfl (by decide) (by decide) e7_3 rfl e7_4
  have t2_1 := transport h7 4 3 5 rfl (by decide) (by decide) e7_4 e7_3 rfl
  have t3_2 := transport h7 5 4 3 rfl (by decide) (by decide) rfl e7_4 e7_3
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) rfl e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl rfl e7_3
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f7 5), (f7 6), u, v, (f3 3), (f3 4), (f5 5), (f8 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue240 (active : Live h u v pc240) :
    ∃ F, Glued h pc240 u v F := by
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h3 1 1 h7.source h3.source 6 6 rfl rfl
  have d6 := interval h6 h3 2 2 h6.target h3.target 6 0 rfl rfl
  have d7 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h8 h8 5 5 rfl rfl 5 6 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_7 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t7_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t7_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t8_7 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t5_6 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t5_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t6_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_5 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_5 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t7_8 := transport h8 3 4 5 rfl (by decide) (by decide) e8_3 e8_4 rfl
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 rfl rfl
  have t8_9 := transport h8 4 5 3 rfl (by decide) (by decide) e8_4 rfl e8_3
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) rfl rfl e8_3
  have t9_7 := transport h8 5 3 4 rfl (by decide) (by decide) rfl e8_3 e8_4
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 rfl
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f6 5), (f7 6), u, v, (f3 3), (f3 4), (f8 5), (f8 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue242 (active : Live h u v pc242) :
    ∃ F, Glued h pc242 u v F := by
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 e5_4)).trans rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h6 h6 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h3 1 1 h7.source h3.source 6 6 rfl rfl
  have d6 := interval h5 h3 2 2 h5.target h3.target 6 0 rfl rfl
  have d7 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have t5_8 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_7 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t7_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t7_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t8_7 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t7_8 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t8_9 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t5_6 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t5_1 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t6_1 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t1_2 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t1_5 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t2_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  refine ⟨(fun i => ([u, (f6 3), (f6 4), (f6 5), (f7 6), u, v, (f3 3), (f3 4), (f5 5), (f8 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue243 (active : Live h u v pc243) :
    ∃ F, Glued h pc243 u v F := by
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h7 h4 1 1 h7.source h4.source 6 6 rfl rfl
  have d6 := interval h5 h4 2 2 h5.target h4.target 6 0 rfl rfl
  have d7 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d8 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d9 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t5_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t6_1 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t1_5 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t2_5 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t5_8 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t5_7 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t6_5 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t7_6 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t7_5 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t7_8 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t9_7 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t1_4 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t3_1 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t4_3 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t7_9 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t9_10 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t10_7 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  refine ⟨(fun i => ([u, (f4 3), (f4 4), (f6 5), (f7 6), u, v, (f5 3), (f5 4), (f5 5), (f8 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t6_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_5.edge, t1_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t6_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_1.edge, t6_1⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_9.edge, t7_9⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t6_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) t7_9.edge d7 (by decide), ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))) d7 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue260 (active : Live h u v pc260) :
    ∃ F, Glued h pc260 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d4 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d5 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d6 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d7 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d8 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t3_4 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t4_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_3 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t3_6 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t6_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t3_5 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t6_3 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t6_5 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t5_8 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t5_6 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t8_6 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t4_6 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t6_8 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t6_7 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t7_4 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t7_6 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t8_7 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  refine ⟨(fun i => ([u, (f1 3), (f4 4), u, v, (f5 4), (f2 3), (f9 5), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t4_1.edge, ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_5.edge, t3_5⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t4_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_6.edge, t5_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t4_6.edge, ⟨⟨t6_4.edge, t6_4⟩, ⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue268 (active : Live h u v pc268) :
    ∃ F, Glued h pc268 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  have e4_3 : f4 3 = (f1 3) := (Frame.forced (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source e4_3)).trans rfl
  have d1 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d5 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d6 := interval h9 h9 3 3 rfl rfl 6 6 rfl rfl
  have d7 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d8 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h9 h9 6 6 rfl rfl 5 6 rfl rfl
  have t4_5 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t5_1 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t1_4 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t4_7 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t7_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_1 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source e4_3 rfl
  have t1_2 := transport h4 3 4 1 rfl (by decide) (by decide) e4_3 rfl h4.source
  have t2_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source e4_3
  have t1_3 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t2_1 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t3_2 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t4_6 := transport h9 1 3 4 rfl (by decide) (by decide) h9.source rfl e9_4
  have t5_7 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t6_9 := transport h9 3 6 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t6_7 := transport h9 3 4 1 rfl (by decide) (by decide) rfl e9_4 h9.source
  have t7_4 := transport h9 4 1 3 rfl (by decide) (by decide) e9_4 h9.source rfl
  have t7_6 := transport h9 4 3 6 rfl (by decide) (by decide) e9_4 rfl rfl
  have t7_9 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 rfl rfl
  have t7_8 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t8_5 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t8_7 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 rfl
  have t9_8 := transport h9 6 5 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t9_7 := transport h9 6 4 3 rfl (by decide) (by decide) rfl e9_4 rfl
  refine ⟨(fun i => ([u, (f1 3), (f4 4), (f6 5), u, v, (f9 3), (f2 3), (f9 5), (f9 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t5_1.edge, ⟨⟨t1_3.edge, t1_3⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_1.edge t1_2.edge d1 (by decide), ⟨⟨t2_4.edge, t2_4⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_4.edge, t5_4⟩, ⟨t5_7.edge, t5_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t5_4.edge t4_6.edge d4 (by decide), ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_7.edge, t6_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, trivial⟩⟩,
    ⟨d8, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_5.edge))), ⟨⟨t8_5.edge, t8_5⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
