import ErdosGyarfas.Round7TW4FirstGeometry
import ErdosGyarfas.Round7TW4FirstChecked
import ErdosGyarfas.Round7TW4ProfileBridge

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.FirstAttach
open FullCatalogue Renaming Decomposition AssemblyBase

/-- A first child realizes the single-face canonical profile of its four-terminal base. -/
theorem attach {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (f : Fin 5) (o : Fin 30638) (_nonempty : o≠0)
    (lhs : Realizes H C I shape5 (profile 0))
    (rhs : Realizes K (C ∘ remain f) J shape4 (oriented o))
    (cr4 : Clean (C ∘ remain f) J K) (cr : Clean C J K) :
    Hit (union H K) ∨ ∃ u q, Keeps 0 f u q ∧
      Realizes (union H K) (C ∘ label q) (fun z => I z ∨ J z) shape5 (profile u) :=
  first f o lhs rhs cr4 cr ((ProfileBridge.state_eq (FirstModel.tuple (baseOf o))).trans
    (FirstModel.state (b:=baseOf o) FirstModel.allRows))

end ErdosGyarfas.Round7Proof.WidthFour.FirstAttach
