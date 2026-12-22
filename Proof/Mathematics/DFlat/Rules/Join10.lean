import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue332 (active : Live h u v pc332) :
    ∃ F, Glued h pc332 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 e5_4)).trans rfl
  have d1 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h1 1 1 h8.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h10 h10 3 3 rfl rfl 6 6 rfl rfl
  have d8 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h10 h10 6 6 rfl rfl 5 6 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_8 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t8_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_1 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t1_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t1_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t5_8 := transport h10 1 4 3 rfl (by decide) (by decide) h10.source e10_4 rfl
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t7_5 := transport h10 3 1 4 rfl (by decide) (by decide) rfl h10.source e10_4
  have t7_8 := transport h10 3 4 6 rfl (by decide) (by decide) rfl e10_4 rfl
  have t8_7 := transport h10 4 3 1 rfl (by decide) (by decide) e10_4 rfl h10.source
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl rfl
  have t8_10 := transport h10 4 6 3 rfl (by decide) (by decide) e10_4 rfl rfl
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_7 := transport h10 6 3 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) rfl e10_4 rfl
  refine ⟨(fun i => ([u, (f3 3), (f3 4), (f5 5), (f8 6), u, v, (f10 3), (f1 3), (f10 5), (f10 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))) d1 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue336 (active : Live h u v pc336) :
    ∃ F, Glued h pc336 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 rfl)).trans rfl
  have d1 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h8 h8 5 5 rfl rfl 5 6 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h1 1 1 h8.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d8 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_8 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t8_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_1 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t1_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t1_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t5_8 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t8_10 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t8_7 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t7_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t7_8 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t10_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t1_2 := transport h8 3 4 5 rfl (by decide) (by decide) e8_3 e8_4 rfl
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 rfl rfl
  have t2_3 := transport h8 4 5 3 rfl (by decide) (by decide) e8_4 rfl e8_3
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) rfl rfl e8_3
  have t3_1 := transport h8 5 3 4 rfl (by decide) (by decide) rfl e8_3 e8_4
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 rfl
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  refine ⟨(fun i => ([u, (f3 3), (f3 4), (f8 5), (f8 6), u, v, (f6 4), (f1 3), (f10 5), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))) d1 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue338 (active : Live h u v pc338) :
    ∃ F, Glued h pc338 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 rfl)).trans rfl
  have d1 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d2 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h1 1 1 h8.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d8 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_8 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t8_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t5_1 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t6_5 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t1_6 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t1_5 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t5_8 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t8_10 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t8_7 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t7_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t7_8 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t10_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  refine ⟨(fun i => ([u, (f5 3), (f5 4), (f5 5), (f8 6), u, v, (f6 4), (f1 3), (f10 5), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))) d1 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue339 (active : Live h u v pc339) :
    ∃ F, Glued h pc339 u v F := by
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 e5_4)).trans rfl
  have e10_4 : f10 4 = (f6 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h8 h3 1 1 h8.source h3.source 6 6 rfl rfl
  have d6 := interval h10 h3 2 2 h10.target h3.target 7 0 rfl rfl
  have d7 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d8 := interval h6 h10 3 4 rfl e10_4 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t5_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t5_1 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t6_5 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t1_6 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t1_5 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t5_6 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t5_8 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t6_8 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t8_10 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t8_5 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t7_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t7_8 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t10_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  refine ⟨(fun i => ([u, (f3 3), (f3 4), (f5 5), (f8 6), u, v, (f6 4), (f6 3), (f10 5), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_5.edge, t1_5⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t6_5.edge t5_2.edge d5 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))) d1 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_2.edge, t5_2⟩, ⟨t5_1.edge, t5_1⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue348 (active : Live h u v pc348) :
    ∃ F, Glued h pc348 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e9_3 : f9 3 = (f5 4) := (Frame.forced (side h9 true 1 4 3 rfl (by decide) (by decide) h9.source e9_4) (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3)).trans rfl
  have e9_6 : f9 6 = (f5 5) := (Frame.forced (side h9 false 4 3 6 rfl (by decide) (by decide) e9_4 e9_3) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 rfl)).trans rfl
  have d1 := interval h9 h5 3 4 e9_3 rfl 6 6 rfl rfl
  have d2 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d5 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h10 h10 3 3 rfl rfl 6 6 rfl rfl
  have d8 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h10 h10 6 6 rfl rfl 5 6 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_8 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t8_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t6_5 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t2_6 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t5_1 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t2_5 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t2_1 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t1_4 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t1_2 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t4_2 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t6_2 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t2_4 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 e9_6 rfl
  have t2_3 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t3_6 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t3_2 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 e9_6
  have t4_3 := transport h9 6 5 4 rfl (by decide) (by decide) e9_6 rfl e9_4
  have t5_8 := transport h10 1 4 3 rfl (by decide) (by decide) h10.source e10_4 rfl
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t7_5 := transport h10 3 1 4 rfl (by decide) (by decide) rfl h10.source e10_4
  have t7_8 := transport h10 3 4 6 rfl (by decide) (by decide) rfl e10_4 rfl
  have t8_7 := transport h10 4 3 1 rfl (by decide) (by decide) e10_4 rfl h10.source
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl rfl
  have t8_10 := transport h10 4 6 3 rfl (by decide) (by decide) e10_4 rfl rfl
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_7 := transport h10 6 3 4 rfl (by decide) (by decide) rfl rfl e10_4
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) rfl e10_4 rfl
  refine ⟨(fun i => ([u, (f5 4), (f2 3), (f9 5), (f5 5), u, v, (f10 3), (f1 3), (f10 5), (f10 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_2.edge, t6_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue352 (active : Live h u v pc352) :
    ∃ F, Glued h pc352 u v F := by
  obtain ⟨f1,h1⟩ := rule rule002_1 (active 1 (by decide +kernel)) rfl
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f9,h9⟩ := rule rule006_1 (active 9 (by decide +kernel)) rfl
  obtain ⟨f10,h10⟩ := rule rule006_2 (active 10 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f1 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e10_4 : f10 4 = (f1 3) := (Frame.forced (side h10 false 1 2 4 rfl (by decide) (by decide) h10.source h10.target) (side h1 false 1 2 3 rfl (by decide) (by decide) h1.source h1.target)).trans rfl
  have e9_4 : f9 4 = (f2 3) := (Frame.forced (side h9 true 1 2 4 rfl (by decide) (by decide) h9.source h9.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e10_3 : f10 3 = (f6 4) := (Frame.forced (side h10 false 1 4 3 rfl (by decide) (by decide) h10.source e10_4) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3)).trans rfl
  have e10_6 : f10 6 = (f6 5) := (Frame.forced (side h10 true 4 3 6 rfl (by decide) (by decide) e10_4 e10_3) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 rfl)).trans rfl
  have d1 := interval h9 h9 3 3 rfl rfl 6 6 rfl rfl
  have d2 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d3 := interval h9 h9 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h9 h9 6 6 rfl rfl 5 6 rfl rfl
  have d5 := interval h9 h1 1 1 h9.source h1.source 6 6 rfl rfl
  have d6 := interval h1 h1 2 2 h1.target h1.target 7 0 rfl rfl
  have d7 := interval h10 h6 3 4 e10_3 rfl 6 6 rfl rfl
  have d8 := interval h1 h1 3 3 rfl rfl 5 5 rfl rfl
  have d9 := interval h10 h10 5 5 rfl rfl 5 5 rfl rfl
  have d10 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t5_6 := transport h1 1 2 3 rfl (by decide) (by decide) h1.source h1.target rfl
  have t6_8 := transport h1 2 3 1 rfl (by decide) (by decide) h1.target rfl h1.source
  have t8_5 := transport h1 3 1 2 rfl (by decide) (by decide) rfl h1.source h1.target
  have t5_2 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t6_5 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t2_6 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t5_8 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source e6_3 rfl
  have t8_10 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl rfl
  have t8_7 := transport h6 3 4 1 rfl (by decide) (by decide) e6_3 rfl h6.source
  have t7_5 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source e6_3
  have t7_8 := transport h6 4 3 5 rfl (by decide) (by decide) rfl e6_3 rfl
  have t10_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl e6_3
  have t5_1 := transport h9 1 3 4 rfl (by decide) (by decide) h9.source rfl e9_4
  have t6_2 := transport h9 2 4 5 rfl (by decide) (by decide) h9.target e9_4 rfl
  have t1_4 := transport h9 3 6 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t1_2 := transport h9 3 4 1 rfl (by decide) (by decide) rfl e9_4 h9.source
  have t2_5 := transport h9 4 1 3 rfl (by decide) (by decide) e9_4 h9.source rfl
  have t2_1 := transport h9 4 3 6 rfl (by decide) (by decide) e9_4 rfl rfl
  have t2_4 := transport h9 4 6 5 rfl (by decide) (by decide) e9_4 rfl rfl
  have t2_3 := transport h9 4 5 2 rfl (by decide) (by decide) e9_4 rfl h9.target
  have t3_6 := transport h9 5 2 4 rfl (by decide) (by decide) rfl h9.target e9_4
  have t3_2 := transport h9 5 4 6 rfl (by decide) (by decide) rfl e9_4 rfl
  have t4_3 := transport h9 6 5 4 rfl (by decide) (by decide) rfl rfl e9_4
  have t4_2 := transport h9 6 4 3 rfl (by decide) (by decide) rfl e9_4 rfl
  have t6_9 := transport h10 2 5 4 rfl (by decide) (by decide) h10.target rfl e10_4
  have t8_6 := transport h10 4 2 5 rfl (by decide) (by decide) e10_4 h10.target rfl
  have t8_9 := transport h10 4 5 6 rfl (by decide) (by decide) e10_4 rfl e10_6
  have t9_10 := transport h10 5 6 4 rfl (by decide) (by decide) rfl e10_6 e10_4
  have t9_8 := transport h10 5 4 2 rfl (by decide) (by decide) rfl e10_4 h10.target
  have t10_8 := transport h10 6 4 5 rfl (by decide) (by decide) e10_6 e10_4 rfl
  refine ⟨(fun i => ([u, (f9 3), (f2 3), (f9 5), (f9 6), u, v, (f6 4), (f1 3), (f10 5), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t6_5.edge t5_1.edge d5 (by decide), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, one h t6_2.edge, ⟨⟨t2_6.edge, t2_6⟩, ⟨t2_5.edge, t2_5⟩, ⟨t2_1.edge, t2_1⟩, ⟨t2_4.edge, t2_4⟩, ⟨t2_3.edge, t2_3⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_2.edge, t3_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t6_2.edge t2_4.edge d2 (by decide), ⟨⟨t4_3.edge, t4_3⟩, ⟨t4_2.edge, t4_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t6_5.edge, ⟨⟨t5_1.edge, t5_1⟩, ⟨t5_2.edge, t5_2⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_8.edge, t5_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, .self 2, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_5.edge, t6_5⟩, ⟨t6_2.edge, t6_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t6_8.edge t8_7.edge d8 (by decide), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t6_8.edge, ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_5.edge, t8_5⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_10.edge, t8_10⟩, trivial⟩⟩,
    ⟨d9, one h t6_9.edge, ⟨⟨t9_10.edge, t9_10⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t6_9.edge t9_10.edge d9 (by decide), ⟨⟨t10_7.edge, t10_7⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_10.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
