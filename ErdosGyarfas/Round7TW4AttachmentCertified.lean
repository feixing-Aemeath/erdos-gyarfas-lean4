import ErdosGyarfas.Round7TW4AttachmentPositiveRanges
import ErdosGyarfas.Round7TW4AttachmentPositiveResult
import ErdosGyarfas.Round7TW4Part3SourceAll
import ErdosGyarfas.Round7TW4Part3PermAll
import ErdosGyarfas.Round7TW4Part3BaseAll
import ErdosGyarfas.Round7TW4Part3ScalarAll
import ErdosGyarfas.Round7TW4Part3DegAll
import ErdosGyarfas.Round7TW4ProfileBridge

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

open FullCatalogue Renaming Decomposition AssemblyBase

/-- Every positive attachment yields its catalogue state in the certified labeling. -/
theorem realizes {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (i : Nat) (hi : i<27008) (lhs : Realizes H C I shape5 (profile (parent i)))
    (rhs : Realizes K C J shape5 (faceLift (face i) (oriented (child i))))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    Keeps (parent i) (face i) (dest i) (inv (twist i)) ∧
      Realizes (union H K) (C ∘ label (inv (twist i))) (fun z => I z ∨ J z) shape5 (profile (dest i)) :=
  checked_realizes positive_range degreeOKAll sourceCheckAll baseCheckAll permCheckAll scalarOKAll
    ProfileBridge.mask_eq i hi lhs rhs cl cr away

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
