import ErdosGyarfas.Round7TW4ProfileEquality
import ErdosGyarfas.Round7TW4PartProfileRows0
import ErdosGyarfas.Round7TW4PartProfileRows17
import ErdosGyarfas.Round7TW4PartProfileRows31
import ErdosGyarfas.Round7TW4PartProfileRows49
import ErdosGyarfas.Round7TW4PartProfileRows65
import ErdosGyarfas.Round7TW4PartProfileRows78
import ErdosGyarfas.Round7TW4PartProfileRows94

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

private theorem allRows : Rows 0 111 := (joinRows 49 (joinRows 17 checked0to17 (joinRows 31 checked17to31 checked31to49)) (joinRows 78 (joinRows 65 checked49to65 checked65to78) (joinRows 94 checked78to94 checked94to111)))

/-- The eight critical bit columns are contained in the actual pool masks. -/
theorem mask_eq (t : Fin 8777) (h : Fin 111) : (profile t).mask h=(plain t).mask h :=
  of_features (fun _ => feature_in_plain (allRows h (Nat.zero_le _) h.isLt))

theorem state_eq (t : Fin 8777) : profile t=plain t := by
  have extS {x y : State 5 111} (d : ∀ i, x.deg i=y.deg i) (m : ∀ h, x.mask h=y.mask h) : x=y := by
    cases x; cases y; congr <;> first | exact funext d | exact funext m
  exact extS (fun _ => rfl) (mask_eq t)

end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
