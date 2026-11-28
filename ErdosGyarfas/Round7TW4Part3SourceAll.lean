import ErdosGyarfas.Round7TW4Part3Source0
import ErdosGyarfas.Round7TW4Part3Source3072
import ErdosGyarfas.Round7TW4Part3Source6144
import ErdosGyarfas.Round7TW4Part3Source9216
import ErdosGyarfas.Round7TW4Part3Source12288

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

theorem sourceCheckAll : Clash.Span sourceCheck 0 13320 :=
  (Clash.splitPage 6144 (Clash.splitPage 3072 sourceCheckRange0 sourceCheckRange3072) (Clash.splitPage 9216 sourceCheckRange6144 (Clash.splitPage 12288 sourceCheckRange9216 sourceCheckRange12288)))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
