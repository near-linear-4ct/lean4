import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue159 (active : Live h u v pc159) (du : h.graph.degree u = 6) :
    ∃ F, Glued h pc159 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 6 ≤ h.graph.degree u ∧ (6 = 0 ∨ h.graph.degree u ≤ 6) := by omega
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_6 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t6_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f4 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue160 (active : Live h u v pc160) (du : h.graph.degree u = 5) :
    ∃ F, Glued h pc160 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 : 5 ≤ h.graph.degree u ∧ (5 = 0 ∨ h.graph.degree u ≤ 5) := by omega
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_6 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t6_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t4_7 := close5 h (show h.graph.degree u = 5 by omega) t4_2 t4_1 t4_5 t4_6
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f4 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨(t4_7.rotate h).edge, (t4_7.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_7.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_7.edge, t4_7⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨((t4_7.rotate h).rotate h).edge, ((t4_7.rotate h).rotate h)⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue180 (active : Live h u v pc180) :
    ∃ F, Glued h pc180 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h7 h7 5 5 rfl rfl 5 6 rfl rfl
  have d9 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_6 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t6_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t6_9 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl rfl
  have t6_8 := transport h7 3 5 4 rfl (by decide) (by decide) e7_3 rfl e7_4
  have t7_6 := transport h7 4 3 5 rfl (by decide) (by decide) e7_4 e7_3 rfl
  have t8_7 := transport h7 5 4 3 rfl (by decide) (by decide) rfl e7_4 e7_3
  have t8_6 := transport h7 5 3 6 rfl (by decide) (by decide) rfl e7_3 rfl
  have t9_8 := transport h7 6 5 3 rfl (by decide) (by decide) rfl rfl e7_3
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f4 3), (f4 4), (f7 5), (f7 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue188 (active : Live h u v pc188) :
    ∃ F, Glued h pc188 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d4 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d5 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d6 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d8 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have t3_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t4_3 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_4 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t3_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_3 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t3_4 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t3_5 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t4_5 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t5_6 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t5_3 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t6_3 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t5_7 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t6_5 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t7_6 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t5_8 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t7_5 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t8_7 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  refine ⟨(fun i => ([u, (f2 3), (f3 4), u, v, (f4 3), (f4 4), (f6 5), (f7 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t4_5.edge, ⟨⟨t5_8.edge, t5_8⟩, ⟨t5_7.edge, t5_7⟩, ⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_5.edge t5_6.edge d5 (by decide), ⟨⟨t6_3.edge, t6_3⟩, ⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_5.edge t5_7.edge d5 (by decide), ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_5.edge, t7_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_5.edge t5_8.edge d5 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_8.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue192 (active : Live h u v pc192) :
    ∃ F, Glued h pc192 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  have e3_3 : f3 3 = (f2 3) := (Frame.forced (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 true 1 3 4 rfl (by decide) (by decide) h5.source e5_3) (side h3 true 1 3 4 rfl (by decide) (by decide) h3.source e3_3)).trans rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d7 := interval h6 h6 4 4 rfl rfl 5 6 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_2 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl e3_3
  have t1_4 := transport h3 3 1 4 rfl (by decide) (by decide) e3_3 h3.source rfl
  have t2_1 := transport h3 4 3 1 rfl (by decide) (by decide) rfl e3_3 h3.source
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t4_5 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t4_6 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t5_6 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t6_4 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t7_4 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t6_9 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t8_6 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t9_8 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  refine ⟨(fun i => ([u, (f2 3), (f3 4), (f5 5), u, v, (f6 3), (f6 4), (f6 5), (f7 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue194 (active : Live h u v pc194) :
    ∃ F, Glued h pc194 u v F := by
  obtain ⟨f2,h2⟩ := rule rule002_2 (active 2 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f2 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h2 true 1 2 3 rfl (by decide) (by decide) h2.source h2.target)).trans rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h2 h2 3 3 rfl rfl 5 5 rfl rfl
  have d2 := interval h5 h5 4 4 rfl rfl 5 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h7 h2 1 1 h7.source h2.source 6 6 rfl rfl
  have d5 := interval h2 h2 2 2 h2.target h2.target 7 0 rfl rfl
  have d6 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d7 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d8 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d9 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h2 1 3 2 rfl (by decide) (by decide) h2.source rfl h2.target
  have t5_4 := transport h2 2 1 3 rfl (by decide) (by decide) h2.target h2.source rfl
  have t1_5 := transport h2 3 2 1 rfl (by decide) (by decide) rfl h2.target h2.source
  have t4_5 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t4_6 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t5_6 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t6_7 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t6_4 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t7_4 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t4_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl e5_3
  have t1_4 := transport h5 3 1 4 rfl (by decide) (by decide) e5_3 h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl e5_3
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl e5_3 h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 rfl
  have t6_8 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t7_6 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t8_7 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t6_9 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t8_6 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t9_8 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  refine ⟨(fun i => ([u, (f2 3), (f5 4), (f5 5), u, v, (f4 3), (f4 4), (f6 5), (f7 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_4.edge, t1_4⟩, ⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_1.edge))) d1 (by decide), ⟨⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_9.edge, t6_9⟩, ⟨t6_8.edge, t6_8⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t5_6.edge t6_7.edge d6 (by decide), ⟨⟨t7_4.edge, t7_4⟩, ⟨t7_6.edge, t7_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_6.edge t6_8.edge d6 (by decide), ⟨⟨t8_7.edge, t8_7⟩, ⟨t8_6.edge, t8_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_6.edge t6_9.edge d6 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
