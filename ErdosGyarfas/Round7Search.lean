import ErdosGyarfas.Round7SearchWitnessGraphs
import ErdosGyarfas.Round7SearchWitnessGirth
import ErdosGyarfas.Round7SearchWitnessAssembly

set_option Elab.async false
namespace ErdosGyarfas.Round7Search
open Round5Search

/-- In a nonempty graph of minimum degree three and treewidth at most five,
a triangle or a cycle of length four, eight or sixteen must occur. -/
theorem triangle_four_eight_or_sixteen_of_width_five {n} {G : SimpleGraphFin n}
    (order : EliminationCertificate G 5) (pos : 0<n) (minimum : ∀x,3≤G.degree x) :
    G.HasCycleOfLen 3 ∨ G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 :=
  Transfer.cycles_of_order (eliminationOrder_of_certificate order) pos minimum

/-- The bound sixteen is attained by the thirty-vertex cubic example. -/
theorem four_eight_or_sixteen_of_triangle_free_width_five {n} {G : SimpleGraphFin n}
    (order : EliminationCertificate G 5) (pos : 0<n) (minimum : ∀x,3≤G.degree x)
    (triangleFree : ¬G.HasCycleOfLen 3) :
    G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 :=
  (triangle_four_eight_or_sixteen_of_width_five order pos minimum).resolve_left triangleFree

end ErdosGyarfas.Round7Search
