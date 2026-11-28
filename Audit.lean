import ErdosGyarfas.Problem
import ErdosGyarfas.Counterexample
import ErdosGyarfas.Structural
import ErdosGyarfas.Algebraic
import ErdosGyarfas.Round4Proof
import ErdosGyarfas.Round4Search
import ErdosGyarfas.Round5Proof
import ErdosGyarfas.Round5Search

-- ============================================================================
-- 1. Main Theorem: Erdős–Gyárfás Conjecture for All Graphs of Treewidth ≤ 3
-- ============================================================================
#print axioms ErdosGyarfas.Round5Proof.WidthThree.four_eight_or_sixteen
#print axioms ErdosGyarfas.Round5Proof.erdos_gyarfas_of_treewidth_le_three
#print axioms ErdosGyarfas.Round5Proof.Obstruction.cubic_width_three_obstruction
#print axioms ErdosGyarfas.Round5Proof.Obstruction.deletion_not_width_two
#print axioms ErdosGyarfas.Round5Proof.four_or_eight_of_width_two_cubic_deletion
#print axioms ErdosGyarfas.Round5Proof.Elimination.no_width_two_of_min_degree_three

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
