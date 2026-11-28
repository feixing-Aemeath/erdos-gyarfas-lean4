import ErdosGyarfas.Round7TW4Part3Pos0
import ErdosGyarfas.Round7TW4Part3Pos24
import ErdosGyarfas.Round7TW4Part3Pos408
import ErdosGyarfas.Round7TW4Part3Pos792
import ErdosGyarfas.Round7TW4Part3Pos1560
import ErdosGyarfas.Round7TW4Part3Pos2328
import ErdosGyarfas.Round7TW4Part3Pos3096
import ErdosGyarfas.Round7TW4Part3Pos3864
import ErdosGyarfas.Round7TW4Part3Pos4632
import ErdosGyarfas.Round7TW4Part3Pos5400
import ErdosGyarfas.Round7TW4Part3Pos6168
import ErdosGyarfas.Round7TW4Part3Pos6936
import ErdosGyarfas.Round7TW4Part3Pos7704
import ErdosGyarfas.Round7TW4Part3Pos8472
import ErdosGyarfas.Round7TW4Part3Pos9240
import ErdosGyarfas.Round7TW4Part3Pos10008
import ErdosGyarfas.Round7TW4Part3Pos10776
import ErdosGyarfas.Round7TW4Part3Pos11544
import ErdosGyarfas.Round7TW4Part3Pos12312
import ErdosGyarfas.Round7TW4Part3Pos13080
import ErdosGyarfas.Round7TW4Part3Pos13848
import ErdosGyarfas.Round7TW4Part3Pos14616
import ErdosGyarfas.Round7TW4Part3Pos15384
import ErdosGyarfas.Round7TW4Part3Pos16152
import ErdosGyarfas.Round7TW4Part3Pos16920
import ErdosGyarfas.Round7TW4Part3Pos17688
import ErdosGyarfas.Round7TW4Part3Pos18456
import ErdosGyarfas.Round7TW4Part3Pos19224
import ErdosGyarfas.Round7TW4Part3Pos19992
import ErdosGyarfas.Round7TW4Part3Pos20760
import ErdosGyarfas.Round7TW4Part3Pos21528
import ErdosGyarfas.Round7TW4Part3Pos22296
import ErdosGyarfas.Round7TW4Part3Pos23064
import ErdosGyarfas.Round7TW4Part3Pos23832
import ErdosGyarfas.Round7TW4Part3Pos24600
import ErdosGyarfas.Round7TW4Part3Pos25368
import ErdosGyarfas.Round7TW4Part3Pos26136
import ErdosGyarfas.Round7TW4Part3Pos26904

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

theorem positive_range : Range 0 27008 :=
  (merge 13080 (merge 5400 (merge 1560 (merge 408 (merge 24 positiveRange0 positiveRange24) (merge 792 positiveRange408 positiveRange792)) (merge 3096 (merge 2328 positiveRange1560 positiveRange2328) (merge 3864 positiveRange3096 (merge 4632 positiveRange3864 positiveRange4632)))) (merge 9240 (merge 6936 (merge 6168 positiveRange5400 positiveRange6168) (merge 7704 positiveRange6936 (merge 8472 positiveRange7704 positiveRange8472))) (merge 10776 (merge 10008 positiveRange9240 positiveRange10008) (merge 11544 positiveRange10776 (merge 12312 positiveRange11544 positiveRange12312))))) (merge 19992 (merge 16152 (merge 14616 (merge 13848 positiveRange13080 positiveRange13848) (merge 15384 positiveRange14616 positiveRange15384)) (merge 17688 (merge 16920 positiveRange16152 positiveRange16920) (merge 18456 positiveRange17688 (merge 19224 positiveRange18456 positiveRange19224)))) (merge 23832 (merge 21528 (merge 20760 positiveRange19992 positiveRange20760) (merge 22296 positiveRange21528 (merge 23064 positiveRange22296 positiveRange23064))) (merge 25368 (merge 24600 positiveRange23832 positiveRange24600) (merge 26136 positiveRange25368 (merge 26904 positiveRange26136 positiveRange26904))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
