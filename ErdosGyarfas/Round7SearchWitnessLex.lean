import ErdosGyarfas.Round7SearchWitnessModels
import ErdosGyarfas.Round7SearchWitnessGeometryPerm

namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models

def lexPlacement (r : Fin 720) : Placement :=
  ⟨Geometry.perm r,Geometry.invPerm r,fun h => (Geometry.perm_properties r _ h).1,
    fun h => (Geometry.perm_properties r _ h).2.1,fun h => (Geometry.perm_properties r _ h).2.2.1,
    fun h => (Geometry.perm_properties r _ h).2.2.2⟩

def ModelOutcome (m : Model) : Prop :=
  (∃ xs, goodCycle m xs=true) ∨ ∃ t : Fin 98, ∃ ren, goodIso 6 (keepFirst 6) m (Jshape t) ren=true

end ErdosGyarfas.Round7Search.Transfer
