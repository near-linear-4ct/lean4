import DFlat.Rules.RimBoundEight
import DFlat.Rules.Close

namespace DFlat.Rules.Rim
open Plane Rotation Propagation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue46 (active : Live h u v pc46) :
    ∃ F, Glued h pc46 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have d1 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d2 := interval h5 h0 2 2 h5.target h0.target 6 0 rfl rfl
  have d3 := interval h3 h3 3 3 rfl rfl 5 6 rfl rfl
  have d4 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have t1_4 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t1_3 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t2_1 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t3_2 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t3_1 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t4_3 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t3_4 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t4_5 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t5_3 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  refine ⟨(fun i => ([u, u, v, (f3 3), (f3 4), (f5 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t2_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t2_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_3.edge))) d3 (by decide), ⟨⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue98 (active : Live h u v pc98) :
    ∃ F, Glued h pc98 u v F := by
  obtain ⟨f0,h0⟩ := rule rule001 (active 0 (by decide +kernel)) rfl
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have d1 := interval h0 h0 1 1 h0.source h0.source 5 5 rfl rfl
  have d2 := interval h6 h0 2 2 h6.target h0.target 6 0 rfl rfl
  have d3 := interval h4 h4 3 3 rfl rfl 5 6 rfl rfl
  have d4 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have t1_2 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t1_3 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t2_3 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t3_4 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t3_1 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t4_1 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t3_5 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t4_3 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t5_4 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  refine ⟨(fun i => ([u, u, v, (f4 3), (f4 4), (f6 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t2_3.edge, ⟨⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t2_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t2_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_5.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue185 (active : Live h u v pc185) :
    ∃ F, Glued h pc185 u v F := by
  obtain ⟨f4,h4⟩ := rule rule003_2 (active 4 (by decide +kernel)) rfl
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  have e6_3 : f6 3 = (f4 3) := (Frame.forced (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e7_3 : f7 3 = (f4 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h4 false 1 2 3 rfl (by decide) (by decide) h4.source h4.target)).trans rfl
  have e6_4 : f6 4 = (f4 4) := (Frame.forced (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source e6_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_4 : f7 4 = (f4 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h4 false 1 3 4 rfl (by decide) (by decide) h4.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) e6_3 e6_4)).trans rfl
  have d1 := interval h7 h4 1 1 h7.source h4.source 6 6 rfl rfl
  have d2 := interval h6 h4 2 2 h6.target h4.target 6 0 rfl rfl
  have d3 := interval h7 h4 3 3 e7_3 rfl 6 6 rfl rfl
  have d4 := interval h4 h4 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have t1_2 := transport h4 1 2 3 rfl (by decide) (by decide) h4.source h4.target rfl
  have t1_3 := transport h4 1 3 4 rfl (by decide) (by decide) h4.source rfl rfl
  have t2_3 := transport h4 2 3 1 rfl (by decide) (by decide) h4.target rfl h4.source
  have t3_4 := transport h4 3 4 1 rfl (by decide) (by decide) rfl rfl h4.source
  have t3_1 := transport h4 3 1 2 rfl (by decide) (by decide) rfl h4.source h4.target
  have t4_1 := transport h4 4 1 3 rfl (by decide) (by decide) rfl h4.source rfl
  have t3_5 := transport h6 3 5 4 rfl (by decide) (by decide) e6_3 rfl e6_4
  have t4_3 := transport h6 4 3 5 rfl (by decide) (by decide) e6_4 e6_3 rfl
  have t5_4 := transport h6 5 4 3 rfl (by decide) (by decide) rfl e6_4 e6_3
  have t3_6 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t5_3 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t6_5 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  refine ⟨(fun i => ([u, u, v, (f4 3), (f4 4), (f6 5), (f7 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t2_3.edge, ⟨⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t2_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t2_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t2_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_5.edge, t6_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue207 (active : Live h u v pc207) :
    ∃ F, Glued h pc207 u v F := by
  obtain ⟨f3,h3⟩ := rule rule003_1 (active 3 (by decide +kernel)) rfl
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  have e5_3 : f5 3 = (f3 3) := (Frame.forced (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e8_3 : f8 3 = (f3 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h3 true 1 2 3 rfl (by decide) (by decide) h3.source h3.target)).trans rfl
  have e5_4 : f5 4 = (f3 4) := (Frame.forced (side h5 false 3 1 4 rfl (by decide) (by decide) e5_3 h5.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_4 : f8 4 = (f3 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h3 false 3 1 4 rfl (by decide) (by decide) rfl h3.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) e5_3 e5_4)).trans rfl
  have d1 := interval h8 h3 1 1 h8.source h3.source 6 6 rfl rfl
  have d2 := interval h5 h3 2 2 h5.target h3.target 6 0 rfl rfl
  have d3 := interval h8 h3 3 3 e8_3 rfl 6 6 rfl rfl
  have d4 := interval h3 h3 4 4 rfl rfl 5 5 rfl rfl
  have d5 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have t1_4 := transport h3 1 4 3 rfl (by decide) (by decide) h3.source rfl rfl
  have t1_3 := transport h3 1 3 2 rfl (by decide) (by decide) h3.source rfl h3.target
  have t2_1 := transport h3 2 1 3 rfl (by decide) (by decide) h3.target h3.source rfl
  have t3_2 := transport h3 3 2 1 rfl (by decide) (by decide) rfl h3.target h3.source
  have t3_1 := transport h3 3 1 4 rfl (by decide) (by decide) rfl h3.source rfl
  have t4_3 := transport h3 4 3 1 rfl (by decide) (by decide) rfl rfl h3.source
  have t3_4 := transport h5 3 4 5 rfl (by decide) (by decide) e5_3 e5_4 rfl
  have t4_5 := transport h5 4 5 3 rfl (by decide) (by decide) e5_4 rfl e5_3
  have t5_3 := transport h5 5 3 4 rfl (by decide) (by decide) rfl e5_3 e5_4
  have t3_5 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t5_6 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t6_3 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  refine ⟨(fun i => ([u, u, v, (f3 3), (f3 4), (f5 5), (f8 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t2_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))), ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t2_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) t3_5.edge d3 (by decide), ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_2.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_3.edge))) d3 (by decide), ⟨⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue385 (active : Live h u v pc385) :
    ∃ F, Glued h pc385 u v F := by
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e11_3 : f11 3 = (f5 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e11_4 : f11 4 = (f5 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_5 : f11 5 = (f5 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) e8_3 e8_5)).trans rfl
  have d1 := interval h8 h5 1 1 h8.source h5.source 6 6 rfl rfl
  have d2 := interval h11 h5 2 2 h11.target h5.target 7 0 rfl rfl
  have d3 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d4 := interval h11 h5 4 4 e11_4 rfl 6 6 rfl rfl
  have d5 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d7 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have t1_4 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t1_3 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t2_1 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t3_2 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t3_1 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t3_4 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t4_5 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t4_3 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t5_3 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t3_5 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t5_6 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t6_3 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t2_3 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t3_7 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t3_6 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t6_7 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t7_2 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t7_3 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  refine ⟨(fun i => ([u, u, v, (f5 3), (f5 4), (f5 5), (f8 6), (f11 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t2_1.edge, ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t2_3.edge, ⟨⟨t3_7.edge, t3_7⟩, ⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_6.edge, t3_6⟩, trivial⟩⟩,
    ⟨d4, two h t2_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t2_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t2_3.edge t3_6.edge d3 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_2.edge))), ⟨⟨t7_2.edge, t7_2⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue445 (active : Live h u v pc445) :
    ∃ F, Glued h pc445 u v F := by
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e12_3 : f12 3 = (f6 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e12_4 : f12 4 = (f6 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_5 : f12 5 = (f6 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_6 : f12 6 = (f7 6) := (Frame.forced (side h12 true 3 5 6 rfl (by decide) (by decide) e12_3 e12_5) (side h7 true 3 5 6 rfl (by decide) (by decide) e7_3 e7_5)).trans rfl
  have d1 := interval h7 h6 1 1 h7.source h6.source 6 6 rfl rfl
  have d2 := interval h12 h6 2 2 h12.target h6.target 7 0 rfl rfl
  have d3 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d4 := interval h12 h6 4 4 e12_4 rfl 6 6 rfl rfl
  have d5 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d6 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d7 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t1_2 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t1_3 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t2_3 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t3_5 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t3_4 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t3_1 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t4_1 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t4_3 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t5_4 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t3_6 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t5_3 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t6_5 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t2_7 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t3_7 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl e12_6
  have t3_2 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t6_3 := transport h12 6 3 7 rfl (by decide) (by decide) e12_6 e12_3 rfl
  have t7_6 := transport h12 7 6 3 rfl (by decide) (by decide) rfl e12_6 e12_3
  have t7_3 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, u, v, (f6 3), (f6 4), (f6 5), (f7 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), ⟨⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, .self 2, ⟨⟨t2_7.edge, t2_7⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t2_3.edge, ⟨⟨t3_7.edge, t3_7⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_2.edge, t3_2⟩, trivial⟩⟩,
    ⟨d4, two h t2_3.edge t3_4.edge d3 (by decide), ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, two h t2_3.edge t3_5.edge d3 (by decide), ⟨⟨t5_4.edge, t5_4⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t2_7.edge t7_6.edge d7 (by decide), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t2_7.edge, ⟨⟨t7_6.edge, t7_6⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_7.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue1828 (active : Live h u v pc1828) :
    ∃ F, Glued h pc1828 u v F := by
  obtain ⟨f80,h80⟩ := rule rule042_1 (active 80 (by decide +kernel)) rfl
  obtain ⟨f81,h81⟩ := rule rule042_2 (active 81 (by decide +kernel)) rfl
  have e81_7 : f81 7 = (f80 5) := (align8 h80 h81 3 5 5 7 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 8 from h80.source ▸ h80.exact 1 8 rfl rfl (by decide))).symm.trans rfl
  have e81_6 : f81 6 = (f80 6) := (align8 h80 h81 4 4 6 6 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 8 from h80.source ▸ h80.exact 1 8 rfl rfl (by decide))).symm.trans rfl
  have e81_5 : f81 5 = (f80 7) := (align8 h80 h81 5 3 7 5 (by decide) (by decide) rfl rfl rfl (show h.graph.degree u = 8 from h80.source ▸ h80.exact 1 8 rfl rfl (by decide))).symm.trans rfl
  have d1 := interval h80 h80 3 3 rfl rfl 6 6 rfl rfl
  have d2 := interval h80 h80 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h80 h80 1 1 h80.source h80.source 8 8 rfl rfl
  have d4 := interval h80 h80 2 2 h80.target h80.target 7 0 rfl rfl
  have d5 := interval h81 h81 3 3 rfl rfl 6 6 rfl rfl
  have d6 := interval h81 h81 4 4 rfl rfl 5 5 rfl rfl
  have d7 := interval h80 h80 7 7 rfl rfl 5 5 rfl rfl
  have d8 := interval h80 h80 6 6 rfl rfl 5 5 rfl rfl
  have d9 := interval h80 h80 5 5 rfl rfl 5 5 rfl rfl
  have t3_7 := transport h80 1 7 6 rfl (by decide) (by decide) h80.source rfl rfl
  have t3_8 := transport h80 1 6 5 rfl (by decide) (by decide) h80.source rfl rfl
  have t3_9 := transport h80 1 5 4 rfl (by decide) (by decide) h80.source rfl rfl
  have t3_2 := transport h80 1 4 3 rfl (by decide) (by decide) h80.source rfl rfl
  have t3_1 := transport h80 1 3 2 rfl (by decide) (by decide) h80.source rfl h80.target
  have t4_3 := transport h80 2 1 3 rfl (by decide) (by decide) h80.target h80.source rfl
  have t1_4 := transport h80 3 2 1 rfl (by decide) (by decide) rfl h80.target h80.source
  have t1_3 := transport h80 3 1 4 rfl (by decide) (by decide) rfl h80.source rfl
  have t2_1 := transport h80 4 3 1 rfl (by decide) (by decide) rfl rfl h80.source
  have t2_3 := transport h80 4 1 5 rfl (by decide) (by decide) rfl h80.source rfl
  have t9_2 := transport h80 5 4 1 rfl (by decide) (by decide) rfl rfl h80.source
  have t9_3 := transport h80 5 1 6 rfl (by decide) (by decide) rfl h80.source rfl
  have t8_9 := transport h80 6 5 1 rfl (by decide) (by decide) rfl rfl h80.source
  have t8_3 := transport h80 6 1 7 rfl (by decide) (by decide) rfl h80.source rfl
  have t7_8 := transport h80 7 6 1 rfl (by decide) (by decide) rfl rfl h80.source
  have t3_4 := transport h81 1 2 3 rfl (by decide) (by decide) h81.source h81.target rfl
  have t3_5 := transport h81 1 3 4 rfl (by decide) (by decide) h81.source rfl rfl
  have t3_6 := transport h81 1 4 5 rfl (by decide) (by decide) h81.source rfl e81_5
  have t4_5 := transport h81 2 3 1 rfl (by decide) (by decide) h81.target rfl h81.source
  have t5_6 := transport h81 3 4 1 rfl (by decide) (by decide) rfl rfl h81.source
  have t5_3 := transport h81 3 1 2 rfl (by decide) (by decide) rfl h81.source h81.target
  have t6_7 := transport h81 4 5 1 rfl (by decide) (by decide) rfl e81_5 h81.source
  have t6_3 := transport h81 4 1 3 rfl (by decide) (by decide) rfl h81.source rfl
  have t7_3 := transport h81 5 1 4 rfl (by decide) (by decide) e81_5 h81.source rfl
  refine ⟨(fun i => ([u, (f80 3), (f80 4), u, v, (f81 3), (f81 4), (f80 7), (f80 6), (f80 5)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), ⟨⟨t1_4.edge, t1_4⟩, ⟨t1_3.edge, t1_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t4_3.edge t3_2.edge d3 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨t2_3.edge, t2_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, one h t4_3.edge, ⟨⟨t3_2.edge, t3_2⟩, ⟨t3_1.edge, t3_1⟩, ⟨t3_4.edge, t3_4⟩, ⟨t3_5.edge, t3_5⟩, ⟨t3_6.edge, t3_6⟩, ⟨t3_7.edge, t3_7⟩, ⟨t3_8.edge, t3_8⟩, ⟨t3_9.edge, t3_9⟩, trivial⟩⟩,
    ⟨d4, .self 2, ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_3.edge, t4_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h t4_5.edge, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_3.edge, t5_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, two h t4_5.edge t5_6.edge d5 (by decide), ⟨⟨t6_7.edge, t6_7⟩, ⟨t6_3.edge, t6_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, two h t4_3.edge t3_7.edge d3 (by decide), ⟨⟨t7_8.edge, t7_8⟩, ⟨t7_3.edge, t7_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t4_3.edge t3_8.edge d3 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_3.edge, t8_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t4_3.edge t3_9.edge d3 (by decide), ⟨⟨t9_2.edge, t9_2⟩, ⟨t9_3.edge, t9_3⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Rim
