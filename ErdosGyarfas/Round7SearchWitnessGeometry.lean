import ErdosGyarfas.Round7SearchWitnessGeometryA
import ErdosGyarfas.Round7SearchWitnessGeometryB
import ErdosGyarfas.Round7SearchWitnessGeometryC
import ErdosGyarfas.Round7SearchWitnessGeometryD
import ErdosGyarfas.Round7SearchWitnessGeometryE
import ErdosGyarfas.Round7SearchWitnessGeometryF
import ErdosGyarfas.Round7SearchWitnessGeometryG
import ErdosGyarfas.Round7SearchWitnessGeometryH
import ErdosGyarfas.Round7SearchWitnessGeometryI
namespace ErdosGyarfas.Round7Search.Geometry
theorem placement_cover (j : Fin 98) (p : Fin 33) (r : Fin 720) (hj : j.val≠0) (hp : p.val≠0) : Covers j.val p.val r := by
  by_cases h0 : j.val < 5
  · exact groupA _ _ (by omega) h0 (by omega) p.isLt r
  by_cases h1 : j.val < 12
  · exact groupB _ _ (by omega) h1 (by omega) p.isLt r
  by_cases h2 : j.val < 22
  · exact groupC _ _ (by omega) h2 (by omega) p.isLt r
  by_cases h3 : j.val < 35
  · exact groupD _ _ (by omega) h3 (by omega) p.isLt r
  by_cases h4 : j.val < 49
  · exact groupE _ _ (by omega) h4 (by omega) p.isLt r
  by_cases h5 : j.val < 63
  · exact groupF _ _ (by omega) h5 (by omega) p.isLt r
  by_cases h6 : j.val < 77
  · exact groupG _ _ (by omega) h6 (by omega) p.isLt r
  by_cases h7 : j.val < 90
  · exact groupH _ _ (by omega) h7 (by omega) p.isLt r
  exact groupI _ _ (by omega) j.isLt (by omega) p.isLt r
end ErdosGyarfas.Round7Search.Geometry
