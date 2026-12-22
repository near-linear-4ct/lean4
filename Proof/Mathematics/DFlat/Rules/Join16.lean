import DFlat.Rules.Close

namespace DFlat.Rules.Propagation
open Plane Rotation
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
variable {n e f : Nat} {M : Plane.Rotation n e f}
    {u v : Fin (n+1)} (h : M.Triangulated)

theorem glue498 (active : Live h u v pc498) :
    ∃ F, Glued h pc498 u v F := by
  obtain ⟨f5,h5⟩ := rule rule004_1 (active 5 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e8_3 : f8 3 = (f5 3) := (Frame.forced (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e11_3 : f11 3 = (f5 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h5 true 1 2 3 rfl (by decide) (by decide) h5.source h5.target)).trans rfl
  have e8_4 : f8 4 = (f5 4) := (Frame.forced (side h8 false 3 1 4 rfl (by decide) (by decide) e8_3 h8.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e11_4 : f11 4 = (f5 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h5 false 3 1 4 rfl (by decide) (by decide) rfl h5.source)).trans rfl
  have e8_5 : f8 5 = (f5 5) := (Frame.forced (side h8 false 3 4 5 rfl (by decide) (by decide) e8_3 e8_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_5 : f11 5 = (f5 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h5 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_3 : f12 3 = (f7 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target)).trans rfl
  have e12_4 : f12 4 = (f7 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source rfl)).trans rfl
  have e12_5 : f12 5 = (f7 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h7 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_6 : f12 6 = (f7 6) := (Frame.forced (side h12 false 5 3 6 rfl (by decide) (by decide) e12_5 e12_3) (side h7 false 5 3 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) e8_3 e8_5)).trans rfl
  have d1 := interval h8 h5 3 3 e8_3 rfl 6 6 rfl rfl
  have d2 := interval h11 h5 4 4 e11_4 rfl 6 6 rfl rfl
  have d3 := interval h5 h5 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h7 h5 1 1 h7.source h5.source 6 6 rfl rfl
  have d7 := interval h11 h5 2 2 h11.target h5.target 7 0 rfl rfl
  have d8 := interval h7 h7 3 3 rfl rfl 6 6 rfl rfl
  have d9 := interval h12 h7 4 4 e12_4 rfl 6 6 rfl rfl
  have d10 := interval h7 h7 5 5 rfl rfl 5 6 rfl rfl
  have d11 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d12 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t6_2 := transport h5 1 4 3 rfl (by decide) (by decide) h5.source rfl rfl
  have t6_1 := transport h5 1 3 2 rfl (by decide) (by decide) h5.source rfl h5.target
  have t7_6 := transport h5 2 1 3 rfl (by decide) (by decide) h5.target h5.source rfl
  have t1_7 := transport h5 3 2 1 rfl (by decide) (by decide) rfl h5.target h5.source
  have t1_6 := transport h5 3 1 4 rfl (by decide) (by decide) rfl h5.source rfl
  have t1_2 := transport h5 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h5 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h5 4 3 1 rfl (by decide) (by decide) rfl rfl h5.source
  have t3_1 := transport h5 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t6_7 := transport h7 1 2 3 rfl (by decide) (by decide) h7.source h7.target rfl
  have t6_8 := transport h7 1 3 4 rfl (by decide) (by decide) h7.source rfl rfl
  have t7_8 := transport h7 2 3 1 rfl (by decide) (by decide) h7.target rfl h7.source
  have t8_11 := transport h7 3 6 5 rfl (by decide) (by decide) rfl rfl rfl
  have t8_10 := transport h7 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h7 3 4 1 rfl (by decide) (by decide) rfl rfl h7.source
  have t8_6 := transport h7 3 1 2 rfl (by decide) (by decide) rfl h7.source h7.target
  have t9_6 := transport h7 4 1 3 rfl (by decide) (by decide) rfl h7.source rfl
  have t9_8 := transport h7 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t10_9 := transport h7 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t10_8 := transport h7 5 3 6 rfl (by decide) (by decide) rfl rfl rfl
  have t11_10 := transport h7 6 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) e8_3 e8_5 rfl
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) e8_5 rfl e8_3
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl e8_3 e8_5
  have t7_1 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t1_5 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t1_4 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t4_5 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t5_7 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t5_1 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  have t7_12 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t8_12 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl e12_6
  have t8_7 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t11_8 := transport h12 6 3 7 rfl (by decide) (by decide) e12_6 e12_3 rfl
  have t12_11 := transport h12 7 6 3 rfl (by decide) (by decide) rfl e12_6 e12_3
  have t12_8 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, (f5 3), (f5 4), (f5 5), (f8 6), (f11 7), u, v, (f7 3), (f7 4), (f7 5), (f7 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_1.edge, t7_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_12.edge, t8_12⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, two h t7_8.edge t8_9.edge d8 (by decide), ⟨⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_12.edge t12_11.edge d12 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_11.edge, t12_11⟩, ⟨t12_8.edge, t12_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue499 (active : Live h u v pc499) :
    ∃ F, Glued h pc499 u v F := by
  obtain ⟨f6,h6⟩ := rule rule004_2 (active 6 (by decide +kernel)) rfl
  obtain ⟨f7,h7⟩ := rule rule005_1 (active 7 (by decide +kernel)) rfl
  obtain ⟨f8,h8⟩ := rule rule005_2 (active 8 (by decide +kernel)) rfl
  obtain ⟨f11,h11⟩ := rule rule007_1 (active 11 (by decide +kernel)) rfl
  obtain ⟨f12,h12⟩ := rule rule007_2 (active 12 (by decide +kernel)) rfl
  have e7_3 : f7 3 = (f6 3) := (Frame.forced (side h7 false 1 2 3 rfl (by decide) (by decide) h7.source h7.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e12_3 : f12 3 = (f6 3) := (Frame.forced (side h12 false 1 2 3 rfl (by decide) (by decide) h12.source h12.target) (side h6 false 1 2 3 rfl (by decide) (by decide) h6.source h6.target)).trans rfl
  have e7_4 : f7 4 = (f6 4) := (Frame.forced (side h7 false 1 3 4 rfl (by decide) (by decide) h7.source e7_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e12_4 : f12 4 = (f6 4) := (Frame.forced (side h12 false 1 3 4 rfl (by decide) (by decide) h12.source e12_3) (side h6 false 1 3 4 rfl (by decide) (by decide) h6.source rfl)).trans rfl
  have e7_5 : f7 5 = (f6 5) := (Frame.forced (side h7 true 3 4 5 rfl (by decide) (by decide) e7_3 e7_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_5 : f12 5 = (f6 5) := (Frame.forced (side h12 true 3 4 5 rfl (by decide) (by decide) e12_3 e12_4) (side h6 true 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e12_6 : f12 6 = (f7 6) := (Frame.forced (side h12 true 3 5 6 rfl (by decide) (by decide) e12_3 e12_5) (side h7 true 3 5 6 rfl (by decide) (by decide) e7_3 e7_5)).trans rfl
  have e11_3 : f11 3 = (f8 3) := (Frame.forced (side h11 true 1 2 3 rfl (by decide) (by decide) h11.source h11.target) (side h8 true 1 2 3 rfl (by decide) (by decide) h8.source h8.target)).trans rfl
  have e11_4 : f11 4 = (f8 4) := (Frame.forced (side h11 false 3 1 4 rfl (by decide) (by decide) e11_3 h11.source) (side h8 false 3 1 4 rfl (by decide) (by decide) rfl h8.source)).trans rfl
  have e11_5 : f11 5 = (f8 5) := (Frame.forced (side h11 false 3 4 5 rfl (by decide) (by decide) e11_3 e11_4) (side h8 false 3 4 5 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have e11_6 : f11 6 = (f8 6) := (Frame.forced (side h11 false 3 5 6 rfl (by decide) (by decide) e11_3 e11_5) (side h8 false 3 5 6 rfl (by decide) (by decide) rfl rfl)).trans rfl
  have d1 := interval h8 h8 3 3 rfl rfl 6 6 rfl rfl
  have d2 := interval h11 h8 4 4 e11_4 rfl 6 6 rfl rfl
  have d3 := interval h8 h8 5 5 rfl rfl 5 6 rfl rfl
  have d4 := interval h8 h8 6 6 rfl rfl 5 5 rfl rfl
  have d5 := interval h11 h11 7 7 rfl rfl 5 5 rfl rfl
  have d6 := interval h7 h6 1 1 h7.source h6.source 6 6 rfl rfl
  have d7 := interval h11 h6 2 2 h11.target h6.target 7 0 rfl rfl
  have d8 := interval h7 h6 3 3 e7_3 rfl 6 6 rfl rfl
  have d9 := interval h12 h6 4 4 e12_4 rfl 6 6 rfl rfl
  have d10 := interval h6 h6 5 5 rfl rfl 5 5 rfl rfl
  have d11 := interval h7 h7 6 6 rfl rfl 5 5 rfl rfl
  have d12 := interval h12 h12 7 7 rfl rfl 5 5 rfl rfl
  have t6_7 := transport h6 1 2 3 rfl (by decide) (by decide) h6.source h6.target rfl
  have t6_8 := transport h6 1 3 4 rfl (by decide) (by decide) h6.source rfl rfl
  have t7_8 := transport h6 2 3 1 rfl (by decide) (by decide) h6.target rfl h6.source
  have t8_10 := transport h6 3 5 4 rfl (by decide) (by decide) rfl rfl rfl
  have t8_9 := transport h6 3 4 1 rfl (by decide) (by decide) rfl rfl h6.source
  have t8_6 := transport h6 3 1 2 rfl (by decide) (by decide) rfl h6.source h6.target
  have t9_6 := transport h6 4 1 3 rfl (by decide) (by decide) rfl h6.source rfl
  have t9_8 := transport h6 4 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t10_9 := transport h6 5 4 3 rfl (by decide) (by decide) rfl rfl rfl
  have t8_11 := transport h7 3 6 5 rfl (by decide) (by decide) e7_3 rfl e7_5
  have t10_8 := transport h7 5 3 6 rfl (by decide) (by decide) e7_5 e7_3 rfl
  have t11_10 := transport h7 6 5 3 rfl (by decide) (by decide) rfl e7_5 e7_3
  have t6_2 := transport h8 1 4 3 rfl (by decide) (by decide) h8.source rfl rfl
  have t6_1 := transport h8 1 3 2 rfl (by decide) (by decide) h8.source rfl h8.target
  have t7_6 := transport h8 2 1 3 rfl (by decide) (by decide) h8.target h8.source rfl
  have t1_7 := transport h8 3 2 1 rfl (by decide) (by decide) rfl h8.target h8.source
  have t1_6 := transport h8 3 1 4 rfl (by decide) (by decide) rfl h8.source rfl
  have t1_2 := transport h8 3 4 5 rfl (by decide) (by decide) rfl rfl rfl
  have t1_3 := transport h8 3 5 6 rfl (by decide) (by decide) rfl rfl rfl
  have t2_3 := transport h8 4 5 3 rfl (by decide) (by decide) rfl rfl rfl
  have t2_1 := transport h8 4 3 1 rfl (by decide) (by decide) rfl rfl h8.source
  have t3_4 := transport h8 5 6 3 rfl (by decide) (by decide) rfl rfl rfl
  have t3_1 := transport h8 5 3 4 rfl (by decide) (by decide) rfl rfl rfl
  have t4_1 := transport h8 6 3 5 rfl (by decide) (by decide) rfl rfl rfl
  have t7_1 := transport h11 2 3 7 rfl (by decide) (by decide) h11.target e11_3 rfl
  have t1_5 := transport h11 3 7 2 rfl (by decide) (by decide) e11_3 rfl h11.target
  have t1_4 := transport h11 3 6 7 rfl (by decide) (by decide) e11_3 e11_6 rfl
  have t4_5 := transport h11 6 7 3 rfl (by decide) (by decide) e11_6 rfl e11_3
  have t5_7 := transport h11 7 2 3 rfl (by decide) (by decide) rfl h11.target e11_3
  have t5_1 := transport h11 7 3 6 rfl (by decide) (by decide) rfl e11_3 e11_6
  have t7_12 := transport h12 2 7 3 rfl (by decide) (by decide) h12.target rfl e12_3
  have t8_12 := transport h12 3 7 6 rfl (by decide) (by decide) e12_3 rfl e12_6
  have t8_7 := transport h12 3 2 7 rfl (by decide) (by decide) e12_3 h12.target rfl
  have t11_8 := transport h12 6 3 7 rfl (by decide) (by decide) e12_6 e12_3 rfl
  have t12_11 := transport h12 7 6 3 rfl (by decide) (by decide) rfl e12_6 e12_3
  have t12_8 := transport h12 7 3 2 rfl (by decide) (by decide) rfl e12_3 h12.target
  refine ⟨(fun i => ([u, (f8 3), (f8 4), (f8 5), (f8 6), (f11 7), u, v, (f6 3), (f6 4), (f6 5), (f7 6), (f12 7)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, one h t7_1.edge, ⟨⟨t1_5.edge, t1_5⟩, ⟨t1_7.edge, t1_7⟩, ⟨t1_6.edge, t1_6⟩, ⟨t1_2.edge, t1_2⟩, ⟨t1_3.edge, t1_3⟩, ⟨t1_4.edge, t1_4⟩, trivial⟩⟩,
    ⟨d2, two h t7_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_1.edge, t2_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t7_1.edge t1_3.edge d1 (by decide), ⟨⟨t3_4.edge, t3_4⟩, ⟨t3_1.edge, t3_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, two h t7_1.edge t1_4.edge d1 (by decide), ⟨⟨t4_5.edge, t4_5⟩, ⟨t4_1.edge, t4_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_1.edge, t5_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t7_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_1.edge, t6_1⟩, ⟨t6_7.edge, t6_7⟩, ⟨t6_8.edge, t6_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, .self 2, ⟨⟨t7_12.edge, t7_12⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_6.edge, t7_6⟩, ⟨t7_1.edge, t7_1⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, one h t7_8.edge, ⟨⟨t8_12.edge, t8_12⟩, ⟨t8_11.edge, t8_11⟩, ⟨t8_10.edge, t8_10⟩, ⟨t8_9.edge, t8_9⟩, ⟨t8_6.edge, t8_6⟩, ⟨t8_7.edge, t8_7⟩, trivial⟩⟩,
    ⟨d9, two h t7_8.edge t8_9.edge d8 (by decide), ⟨⟨t9_6.edge, t9_6⟩, ⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t10_9.edge))), trivial⟩, trivial⟩⟩,
    ⟨d10, two h t7_8.edge t8_10.edge d8 (by decide), ⟨⟨t10_9.edge, t10_9⟩, ⟨t10_8.edge, t10_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t11_10.edge))), trivial⟩, trivial⟩⟩,
    ⟨d11, two h t7_12.edge t12_11.edge d12 (by decide), ⟨⟨t11_10.edge, t11_10⟩, ⟨t11_8.edge, t11_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t12_11.edge))), trivial⟩, trivial⟩⟩,
    ⟨d12, one h t7_12.edge, ⟨⟨t12_11.edge, t12_11⟩, ⟨t12_8.edge, t12_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_12.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue531 (active : Live h u v pc531) :
    ∃ F, Glued h pc531 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d7 := interval h13 h13 3 3 rfl rfl 5 6 rfl rfl
  have d8 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have t4_8 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_7 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t7_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t7_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t8_7 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_6 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_6 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t6_2 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t6_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t2_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t8_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_8 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_2 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t2_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t7_8 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t8_9 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t9_7 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t4_3 := close7 h (show h.graph.degree u = 7 by omega) t4_1 t4_8 t4_7 t4_5 t4_6 t4_2
  refine ⟨(fun i => ([u, (f15 5), (f14 4), (f16 5), u, v, (f14 3), (f13 3), (f13 4), (f17 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_8.edge, t1_8⟩, ⟨(t4_3.rotate h).edge, (t4_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_6.edge t6_2.edge d6 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_4.edge t4_3.edge d4 (by decide), ⟨⟨((t4_3.rotate h).rotate h).edge, ((t4_3.rotate h).rotate h)⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_3.edge, t4_3⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_6.edge, t5_6⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h t5_6.edge, ⟨⟨t6_2.edge, t6_2⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))), ⟨⟨t7_5.edge, t7_5⟩, ⟨t7_4.edge, t7_4⟩, ⟨t7_8.edge, t7_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_4.edge t4_8.edge d4 (by decide), ⟨⟨t8_9.edge, t8_9⟩, ⟨t8_7.edge, t8_7⟩, ⟨t8_4.edge, t8_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_7.edge))) d7 (by decide), ⟨⟨t9_7.edge, t9_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue547 (active : Live h u v pc547) :
    ∃ F, Glued h pc547 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d2 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d3 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h14 h14 3 3 rfl rfl 5 6 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t4_1 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t1_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_2 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t1_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t2_1 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t4_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t8_3 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t3_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  have t4_3 := close7 h (show h.graph.degree u = 7 by omega) t4_2 t4_1 t4_6 t4_5 t4_7 t4_8
  refine ⟨(fun i => ([u, (f13 4), (f15 5), (f16 5), u, v, (f13 3), (f14 3), (f14 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_6.edge, t1_6⟩, ⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_1.edge, t2_1⟩, ⟨(t4_3.rotate h).edge, (t4_3.rotate h)⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr ((t4_3.rotate h).rotate h).edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h t5_4.edge t4_3.edge d4 (by decide), ⟨⟨((t4_3.rotate h).rotate h).edge, ((t4_3.rotate h).rotate h)⟩, ⟨t3_4.edge, t3_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_1.edge, t4_1⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_8.edge, t4_8⟩, ⟨t4_3.edge, t4_3⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_3.edge, t8_3⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue555 (active : Live h u v pc555) :
    ∃ F, Glued h pc555 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f15,h15⟩ := rule rule009_1 (active 15 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  have e15_3 : f15 3 = (f13 3) := (Frame.forced (side h15 true 1 2 3 rfl (by decide) (by decide) h15.source h15.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e15_4 : f15 4 = (f13 4) := (Frame.forced (side h15 false 3 1 4 rfl (by decide) (by decide) e15_3 h15.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h15 h15 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t4_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_1 := transport h15 1 5 4 rfl (by decide) (by decide) h15.source rfl e15_4
  have t2_4 := transport h15 4 1 5 rfl (by decide) (by decide) e15_4 h15.source rfl
  have t1_2 := transport h15 5 4 1 rfl (by decide) (by decide) rfl e15_4 h15.source
  have t6_2 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t2_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  refine ⟨(fun i => ([u, (f15 5), (f13 4), (f17 6), u, v, (f13 3), (f14 3), (f14 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge t4_1.edge d4 (by decide), ⟨⟨t1_2.edge, t1_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨t2_4.edge, t2_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))) d6 (by decide), ⟨⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_1.edge, t4_1⟩, ⟨t4_2.edge, t4_2⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_2.edge, t6_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_4.edge, t8_4⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

theorem glue559 (active : Live h u v pc559) :
    ∃ F, Glued h pc559 u v F := by
  obtain ⟨f13,h13⟩ := rule rule008_1 (active 13 (by decide +kernel)) rfl
  obtain ⟨f14,h14⟩ := rule rule008_2 (active 14 (by decide +kernel)) rfl
  obtain ⟨f16,h16⟩ := rule rule009_2 (active 16 (by decide +kernel)) rfl
  obtain ⟨f17,h17⟩ := rule rule010_1 (active 17 (by decide +kernel)) rfl
  obtain ⟨f18,h18⟩ := rule rule010_2 (active 18 (by decide +kernel)) rfl
  have e17_4 : f17 4 = (f13 3) := (Frame.forced (side h17 true 1 2 4 rfl (by decide) (by decide) h17.source h17.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e18_3 : f18 3 = (f13 3) := (Frame.forced (side h18 true 1 2 3 rfl (by decide) (by decide) h18.source h18.target) (side h13 true 1 2 3 rfl (by decide) (by decide) h13.source h13.target)).trans rfl
  have e17_5 : f17 5 = (f13 4) := (Frame.forced (side h17 false 4 1 5 rfl (by decide) (by decide) e17_4 h17.source) (side h13 false 3 1 4 rfl (by decide) (by decide) rfl h13.source)).trans rfl
  have e16_3 : f16 3 = (f14 3) := (Frame.forced (side h16 false 1 2 3 rfl (by decide) (by decide) h16.source h16.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e17_3 : f17 3 = (f14 3) := (Frame.forced (side h17 false 1 2 3 rfl (by decide) (by decide) h17.source h17.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e18_4 : f18 4 = (f14 3) := (Frame.forced (side h18 false 1 2 4 rfl (by decide) (by decide) h18.source h18.target) (side h14 false 1 2 3 rfl (by decide) (by decide) h14.source h14.target)).trans rfl
  have e16_4 : f16 4 = (f14 4) := (Frame.forced (side h16 false 1 3 4 rfl (by decide) (by decide) h16.source e16_3) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have e18_5 : f18 5 = (f14 4) := (Frame.forced (side h18 false 1 4 5 rfl (by decide) (by decide) h18.source e18_4) (side h14 false 1 3 4 rfl (by decide) (by decide) h14.source rfl)).trans rfl
  have d1 := interval h16 h16 5 5 rfl rfl 5 5 rfl rfl
  have d2 := interval h13 h13 4 4 rfl rfl 5 5 rfl rfl
  have d3 := interval h17 h17 6 6 rfl rfl 5 5 rfl rfl
  have d4 := interval h13 h13 1 1 h13.source h13.source 7 7 rfl rfl
  have d5 := interval h13 h13 2 2 h13.target h13.target 7 0 rfl rfl
  have d6 := interval h13 h18 3 3 rfl e18_3 5 5 rfl rfl
  have d7 := interval h14 h17 3 3 rfl e17_3 5 5 rfl rfl
  have d8 := interval h14 h14 4 4 rfl rfl 5 5 rfl rfl
  have d9 := interval h18 h18 6 6 rfl rfl 5 5 rfl rfl
  have t4_2 := transport h13 1 4 3 rfl (by decide) (by decide) h13.source rfl rfl
  have t4_6 := transport h13 1 3 2 rfl (by decide) (by decide) h13.source rfl h13.target
  have t5_4 := transport h13 2 1 3 rfl (by decide) (by decide) h13.target h13.source rfl
  have t6_5 := transport h13 3 2 1 rfl (by decide) (by decide) rfl h13.target h13.source
  have t6_4 := transport h13 3 1 4 rfl (by decide) (by decide) rfl h13.source rfl
  have t2_6 := transport h13 4 3 1 rfl (by decide) (by decide) rfl rfl h13.source
  have t4_5 := transport h14 1 2 3 rfl (by decide) (by decide) h14.source h14.target rfl
  have t4_7 := transport h14 1 3 4 rfl (by decide) (by decide) h14.source rfl rfl
  have t5_7 := transport h14 2 3 1 rfl (by decide) (by decide) h14.target rfl h14.source
  have t7_8 := transport h14 3 4 1 rfl (by decide) (by decide) rfl rfl h14.source
  have t7_4 := transport h14 3 1 2 rfl (by decide) (by decide) rfl h14.source h14.target
  have t8_4 := transport h14 4 1 3 rfl (by decide) (by decide) rfl h14.source rfl
  have t4_8 := transport h16 1 4 5 rfl (by decide) (by decide) h16.source e16_4 rfl
  have t8_1 := transport h16 4 5 1 rfl (by decide) (by decide) e16_4 rfl h16.source
  have t1_4 := transport h16 5 1 4 rfl (by decide) (by decide) rfl h16.source e16_4
  have t6_2 := transport h17 4 5 6 rfl (by decide) (by decide) e17_4 e17_5 rfl
  have t2_3 := transport h17 5 6 4 rfl (by decide) (by decide) e17_5 rfl e17_4
  have t3_6 := transport h17 6 4 5 rfl (by decide) (by decide) rfl e17_4 e17_5
  have t7_9 := transport h18 4 6 5 rfl (by decide) (by decide) e18_4 rfl e18_5
  have t8_7 := transport h18 5 4 6 rfl (by decide) (by decide) e18_5 e18_4 rfl
  have t9_8 := transport h18 6 5 4 rfl (by decide) (by decide) rfl e18_5 e18_4
  refine ⟨(fun i => ([u, (f16 5), (f13 4), (f17 6), u, v, (f13 3), (f14 3), (f14 4), (f18 6)][i]?).getD u), certified rfl rfl ?_⟩
  exact ⟨⟨d1, two h t5_4.edge ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))) d4 (by decide), ⟨⟨t1_4.edge, t1_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t8_1.edge))), trivial⟩, trivial⟩⟩,
    ⟨d2, two h t5_4.edge t4_2.edge d4 (by decide), ⟨⟨t2_3.edge, t2_3⟩, ⟨t2_6.edge, t2_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t4_2.edge))), trivial⟩, trivial⟩⟩,
    ⟨d3, two h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))) ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))) d6 (by decide), ⟨⟨t3_6.edge, t3_6⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t2_3.edge))), trivial⟩, trivial⟩⟩,
    ⟨d4, one h t5_4.edge, ⟨⟨t4_2.edge, t4_2⟩, ⟨t4_6.edge, t4_6⟩, ⟨t4_5.edge, t4_5⟩, ⟨t4_7.edge, t4_7⟩, ⟨t4_8.edge, t4_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t1_4.edge))), trivial⟩, trivial⟩⟩,
    ⟨d5, .self 2, ⟨⟨t5_7.edge, t5_7⟩, ⟨t5_4.edge, t5_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), trivial⟩, trivial⟩⟩,
    ⟨d6, one h ((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t6_5.edge))), ⟨⟨t6_5.edge, t6_5⟩, ⟨t6_4.edge, t6_4⟩, ⟨t6_2.edge, t6_2⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t3_6.edge))), trivial⟩, trivial⟩⟩,
    ⟨d7, one h t5_7.edge, ⟨⟨t7_9.edge, t7_9⟩, ⟨t7_8.edge, t7_8⟩, ⟨t7_4.edge, t7_4⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t5_7.edge))), trivial⟩, trivial⟩⟩,
    ⟨d8, two h t5_7.edge t7_8.edge d7 (by decide), ⟨⟨t8_1.edge, t8_1⟩, ⟨t8_4.edge, t8_4⟩, ⟨t8_7.edge, t8_7⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t9_8.edge))), trivial⟩, trivial⟩⟩,
    ⟨d9, two h t5_7.edge t7_9.edge d7 (by decide), ⟨⟨t9_8.edge, t9_8⟩, ⟨((h.adjacency _ _).mp (h.graph.sym ((h.adjacency _ _).mpr t7_9.edge))), trivial⟩, trivial⟩⟩, trivial⟩

end DFlat.Rules.Propagation
