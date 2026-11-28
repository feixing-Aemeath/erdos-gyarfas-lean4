import ErdosGyarfas.Round7TW4Part3Neg0
import ErdosGyarfas.Round7TW4Part3Neg3072
import ErdosGyarfas.Round7TW4Part3Neg6144
import ErdosGyarfas.Round7TW4Part3Neg9216
import ErdosGyarfas.Round7TW4Part3Neg12288
import ErdosGyarfas.Round7TW4Part3Neg15360
import ErdosGyarfas.Round7TW4Part3Neg18432
import ErdosGyarfas.Round7TW4Part3Neg21504
import ErdosGyarfas.Round7TW4Part3Neg24576
import ErdosGyarfas.Round7TW4Part3Neg27648
import ErdosGyarfas.Round7TW4Part3Neg30720
import ErdosGyarfas.Round7TW4Part3Neg32873

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

theorem negative_all : Clash.Span negativeCheck 0 33308 :=
  (Clash.splitPage 18432 (Clash.splitPage 9216 (Clash.splitPage 3072 negativeChecked0 (Clash.splitPage 6144 negativeChecked3072 negativeChecked6144)) (Clash.splitPage 12288 negativeChecked9216 (Clash.splitPage 15360 negativeChecked12288 negativeChecked15360))) (Clash.splitPage 27648 (Clash.splitPage 21504 negativeChecked18432 (Clash.splitPage 24576 negativeChecked21504 negativeChecked24576)) (Clash.splitPage 30720 negativeChecked27648 (Clash.splitPage 32873 negativeChecked30720 negativeChecked32873))))

/-- Every certified third- or fourth-face conflict ranges over the original
parent and incoming child, independently of the ambient graph. -/
theorem cycleOfListedAttachment {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (i : Nat) (bounds : i<33308)
    (lhs : Realizes H C I shape5 (FullCatalogue.profile (negativeParent i)))
    (rhs : Realizes K C J shape5 (Renaming.faceLift (negativeFace i) (FullCatalogue.oriented (negativeChild i))))
    (cl : Decomposition.Clean C I H) (cr : Decomposition.Clean C J K) (away : Decomposition.Disjoint I J) :
    ∃ l, Clash.goodLength l ∧ (Decomposition.union H K).HasCycleOfLen l := by
  apply negative_sound i _ lhs rhs cl cr away
  exact negative_all i (Nat.zero_le _) bounds

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
