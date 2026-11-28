import ErdosGyarfas.Round7TW4Part3Perm0
import ErdosGyarfas.Round7TW4Part3Perm4096
import ErdosGyarfas.Round7TW4Part3Perm8192
import ErdosGyarfas.Round7TW4Part3Perm12288

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

theorem permCheckAll : Clash.Span permCheck 0 13320 :=
  (Clash.splitPage 8192 (Clash.splitPage 4096 permCheckRange0 permCheckRange4096) (Clash.splitPage 12288 permCheckRange8192 permCheckRange12288))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
