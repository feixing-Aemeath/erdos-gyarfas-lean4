import ErdosGyarfas.Round7TW4PartFirst0
import ErdosGyarfas.Round7TW4PartFirst28416
import ErdosGyarfas.Round7TW4PartFirst39024
import ErdosGyarfas.Round7TW4PartFirst48576

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.FirstModel

open FullCatalogue Renaming Clash

/-- The complete single-face table, including every four-port base profile. -/
theorem allRows : Clash.Span test 0 56848 := (Clash.splitPage 39024 (Clash.splitPage 28416 range0to28416 range28416to39024) (Clash.splitPage 48576 range39024to48576 range48576to56848))

end ErdosGyarfas.Round7Proof.WidthFour.FirstModel
