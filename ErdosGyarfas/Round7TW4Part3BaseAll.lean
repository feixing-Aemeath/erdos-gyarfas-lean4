import ErdosGyarfas.Round7TW4Part3Base0
import ErdosGyarfas.Round7TW4Part3Base3072
import ErdosGyarfas.Round7TW4Part3Base11264
import ErdosGyarfas.Round7TW4Part3Base19456
import ErdosGyarfas.Round7TW4Part3Base27648
import ErdosGyarfas.Round7TW4Part3Base35840
import ErdosGyarfas.Round7TW4Part3Base44032

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

theorem baseCheckAll : Clash.Span baseCheck 0 48488 :=
  (Clash.splitPage 19456 (Clash.splitPage 3072 baseCheckRange0 (Clash.splitPage 11264 baseCheckRange3072 baseCheckRange11264)) (Clash.splitPage 35840 (Clash.splitPage 27648 baseCheckRange19456 baseCheckRange27648) (Clash.splitPage 44032 baseCheckRange35840 baseCheckRange44032)))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
