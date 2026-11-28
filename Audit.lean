import ErdosGyarfas.Problem
import ErdosGyarfas.Counterexample
import ErdosGyarfas.Structural
import ErdosGyarfas.Algebraic
import ErdosGyarfas.Round4Proof
import ErdosGyarfas.Round4Search
import ErdosGyarfas.Round5Proof
import ErdosGyarfas.Round5Search
import ErdosGyarfas.Round6Proof
import ErdosGyarfas.Round6Search
import ErdosGyarfas.Round7Proof
import ErdosGyarfas.Round7Search

-- ============================================================================
-- 1. Main Theorems: Treewidth ≤ 3 & ≤ 4, Pathwidth ≤ 3 & ≤ 4, TW ≤ 5 Girth & Triangle-Free
-- ============================================================================
#print axioms ErdosGyarfas.Round5Proof.WidthThree.four_eight_or_sixteen
#print axioms ErdosGyarfas.Round5Proof.erdos_gyarfas_of_treewidth_le_three
#print axioms ErdosGyarfas.Round5Proof.Obstruction.cubic_width_three_obstruction
#print axioms ErdosGyarfas.Round5Proof.Obstruction.deletion_not_width_two
#print axioms ErdosGyarfas.Round5Proof.four_or_eight_of_width_two_cubic_deletion
#print axioms ErdosGyarfas.Round5Proof.Elimination.no_width_two_of_min_degree_three

#print axioms ErdosGyarfas.Round6Proof.pathwidth_le_three_four_or_eight
#print axioms ErdosGyarfas.Round6Proof.pathwidth_three_square_free_witness
#print axioms ErdosGyarfas.Round6Proof.pathwidth_three_square_free_minimum_order
#print axioms ErdosGyarfas.Round6Proof.pathwidth_le_four_four_eight_or_sixteen
#print axioms ErdosGyarfas.Round6Proof.erdos_gyarfas_of_pathwidth_le_four
#print axioms ErdosGyarfas.Round6Proof.pathwidth_four_sharp
#print axioms ErdosGyarfas.Round6Proof.SharpFour.no_treewidth_three
#print axioms ErdosGyarfas.Round6Proof.MinorBound.width_of_minor
#print axioms ErdosGyarfas.Round6Proof.ApexBarrier.cubic_deletion_obstruction
#print axioms ErdosGyarfas.Round6Proof.ApexBarrier.no_pathwidth_four
#print axioms ErdosGyarfas.Round6Proof.PathDecomposition.eliminationOrder
#print axioms ErdosGyarfas.Round6Proof.ApexWidth.of_deletion

#print axioms ErdosGyarfas.Round6Search.four_or_eight_of_peeling_width_le_four
#print axioms ErdosGyarfas.Round6Search.three_port_obstruction_of_peeling_width_le_four
#print axioms ErdosGyarfas.Round6Search.WidthFourGirth.triangle_square_or_pentagon_of_width_four
#print axioms ErdosGyarfas.Round6Search.PetersenSharp.petersen_width_four_girth_five
#print axioms ErdosGyarfas.Round6Search.WidthFourGirth.triangle_square_or_octagon_of_width_four
#print axioms ErdosGyarfas.Round6Search.WidthFourGirth.four_or_eight_of_triangle_free_width_four

#print axioms ErdosGyarfas.Round7Proof.WidthFour.four_eight_sixteen_or_thirtytwo
#print axioms ErdosGyarfas.Round7Proof.erdos_gyarfas_of_treewidth_le_four
#print axioms ErdosGyarfas.Round7Proof.four_eight_sixteen_or_thirtytwo_of_apex_treewidth_three
#print axioms ErdosGyarfas.Round7Proof.four_eight_sixteen_or_thirtytwo_of_width_three_cubic_deletion
#print axioms ErdosGyarfas.Round7Proof.WidthFour.treewidth_four_sharp

#print axioms ErdosGyarfas.Round7Search.eliminationOrder_of_certificate
#print axioms ErdosGyarfas.Round7Search.certificate_iff_eliminationOrder
#print axioms ErdosGyarfas.Round7Search.Minimum105.width_four_sharpness_witness
#print axioms ErdosGyarfas.Round7Search.HeawoodSharp.heawood_width_five_girth_six
#print axioms ErdosGyarfas.Round7Search.TriangleFreeThirty.triangle_free_width_five_sharpness
#print axioms ErdosGyarfas.Round7Search.WidthFiveGirth.girth_le_six_of_width_five
#print axioms ErdosGyarfas.Round7Search.WidthFiveGirth.triangle_square_pentagon_or_hexagon_of_width_five
#print axioms ErdosGyarfas.Round7Search.triangle_four_eight_or_sixteen_of_width_five
#print axioms ErdosGyarfas.Round7Search.four_eight_or_sixteen_of_triangle_free_width_five

-- ============================================================================
-- 2. Global Minimal Counterexample Bounds & Exact Structural Reductions
-- ============================================================================
#print axioms ErdosGyarfas.Structural.exists_minimalCounterexample
#print axioms ErdosGyarfas.Structural.eleven_vertex_c4c8free_degree_sum
#print axioms ErdosGyarfas.Structural.eleven_vertex_bound_sharp
#print axioms ErdosGyarfas.Structural.MinimalCounterexample.edge_bound_of_twelve_le
#print axioms ErdosGyarfas.Structural.MinimalCounterexample.cubic_count_of_thirty_seven_le
#print axioms ErdosGyarfas.Structural.EdgeContraction.edge_on_power_succ_cycle
#print axioms ErdosGyarfas.Structural.conjecture_iff_nonbipartite
#print axioms ErdosGyarfas.Structural.conjecture_iff_one_port
#print axioms ErdosGyarfas.Structural.conjecture_iff_three_port_path
#print axioms ErdosGyarfas.Structural.opposite_two_ports_of_conjecture
#print axioms ErdosGyarfas.Structural.periodic_rectangle_criterion
#print axioms ErdosGyarfas.Structural.periodic_partial_matching_hasPower
#print axioms ErdosGyarfas.Round4Proof.SeriesParallelPorts.four_or_eight_of_cubic_deletion

-- ============================================================================
-- 3. Algebraic, Polynomial & Cycle-Space Theorems
-- ============================================================================
#print axioms ErdosGyarfas.Algebraic.exists_evenSubgraph_dyadic_at_rank
#print axioms ErdosGyarfas.Algebraic.exists_evenSubgraph_pow_two
#print axioms ErdosGyarfas.Algebraic.hasCycleOfLen_of_evenSubgraph_lt_twice_girth
#print axioms ErdosGyarfas.Algebraic.hasPowerCycle_of_girth_gt_rank_power
#print axioms ErdosGyarfas.Algebraic.markedCircuitCount_odd_iff_marked_circuit
#print axioms ErdosGyarfas.Algebraic.randomCut_trace_sum
#print axioms ErdosGyarfas.Algebraic.exists_marked_detour_iff_cycle
#print axioms ErdosGyarfas.Algebraic.hasSimpleDyadicCycle_of_local_capacity
#print axioms ErdosGyarfas.Algebraic.hasEight_of_local_subcubic
#print axioms ErdosGyarfas.Algebraic.hasEight_of_bipartite_local_capacity
#print axioms ErdosGyarfas.Algebraic.heawoodIncidence_deleteEdge_hasEight
#print axioms ErdosGyarfas.Algebraic.evenWeightCoeff_contract

-- ============================================================================
-- 4. Extremal Constructions, Girth Bounds & Conditional Reductions
-- ============================================================================
#print axioms ErdosGyarfas.Counterexample.iGraph_subgraph_has_C4_or_C8
#print axioms ErdosGyarfas.Counterexample.MixedExpansion.ten_gadgets_force_C64
#print axioms ErdosGyarfas.Counterexample.PortParity.cubic_three_ports_monochrome
#print axioms ErdosGyarfas.Counterexample.TutteCoxeter.nineteen_le_largeCount
#print axioms ErdosGyarfas.Counterexample.Periodic.voltage_cubic
#print axioms ErdosGyarfas.Counterexample.Periodic.voltage_has_C128
#print axioms ErdosGyarfas.Counterexample.disproof_of_onePort_avoiding_powers
#print axioms ErdosGyarfas.Counterexample.disproof_of_bipartite_twoPort_avoiding_powers
#print axioms ErdosGyarfas.Counterexample.disproof_of_singleEdge_subdivision
#print axioms ErdosGyarfas.Round4Search.cubic_peeling_four_prefix
#print axioms ErdosGyarfas.Round4Search.threePort_at_most_seven_square_or_two
#print axioms ErdosGyarfas.Round5Search.triangle_or_square_of_width_three
