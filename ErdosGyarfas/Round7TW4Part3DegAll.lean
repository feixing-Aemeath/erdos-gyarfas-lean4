import ErdosGyarfas.Round7TW4Part3Deg0
import ErdosGyarfas.Round7TW4Part3Deg384
import ErdosGyarfas.Round7TW4Part3Deg2432
import ErdosGyarfas.Round7TW4Part3Deg4480
import ErdosGyarfas.Round7TW4Part3Deg6528
import ErdosGyarfas.Round7TW4Part3Deg8576
import ErdosGyarfas.Round7TW4Part3Deg10624
import ErdosGyarfas.Round7TW4Part3Deg12672
import ErdosGyarfas.Round7TW4Part3Deg14720
import ErdosGyarfas.Round7TW4Part3Deg16768
import ErdosGyarfas.Round7TW4Part3Deg18816
import ErdosGyarfas.Round7TW4Part3Deg20864
import ErdosGyarfas.Round7TW4Part3Deg22912
import ErdosGyarfas.Round7TW4Part3Deg24960

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

theorem degreeOKAll : Clash.Span degreeOK 0 27008 :=
  (Clash.splitPage 12672 (Clash.splitPage 4480 (Clash.splitPage 384 degreeOKRange0 (Clash.splitPage 2432 degreeOKRange384 degreeOKRange2432)) (Clash.splitPage 8576 (Clash.splitPage 6528 degreeOKRange4480 degreeOKRange6528) (Clash.splitPage 10624 degreeOKRange8576 degreeOKRange10624))) (Clash.splitPage 18816 (Clash.splitPage 14720 degreeOKRange12672 (Clash.splitPage 16768 degreeOKRange14720 degreeOKRange16768)) (Clash.splitPage 22912 (Clash.splitPage 20864 degreeOKRange18816 degreeOKRange20864) (Clash.splitPage 24960 degreeOKRange22912 degreeOKRange24960))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
