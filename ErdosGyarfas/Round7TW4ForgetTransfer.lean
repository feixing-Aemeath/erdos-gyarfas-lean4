import ErdosGyarfas.Round7TW4AssemblyBase
import ErdosGyarfas.Round7TW4ForgetIndex
import ErdosGyarfas.Round7TW4ForgetFast

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget

open Decomposition FullCatalogue Renaming Positive Fast

/-- A checked address gives an oriented output in the four remaining physical slots. -/
theorem positive_from_rows
    (complete : ∀ i : Fin 9879, PositiveSound (entry i.val)) : AssemblyBase.Forgets := by
  intro n H K C I J x m t _ survivor lhs rhs cl cr apart _
  obtain ⟨i,ti,xi,mi⟩ := Positive.find x m survivor
  subst t
  subst x
  subst m
  exact ⟨_,complete i lhs rhs cl cr apart⟩

end ErdosGyarfas.Round7Proof.WidthFour.Forget
