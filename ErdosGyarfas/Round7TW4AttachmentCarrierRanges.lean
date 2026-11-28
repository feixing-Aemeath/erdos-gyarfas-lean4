import ErdosGyarfas.Round7TW4Part3Carrier0
import ErdosGyarfas.Round7TW4Part3Carrier1536
import ErdosGyarfas.Round7TW4Part3Carrier3072
import ErdosGyarfas.Round7TW4Part3Carrier4608
import ErdosGyarfas.Round7TW4Part3Carrier6144
import ErdosGyarfas.Round7TW4Part3Carrier7680
import ErdosGyarfas.Round7TW4Part3Carrier9216
import ErdosGyarfas.Round7TW4Part3Carrier10752
import ErdosGyarfas.Round7TW4Part3Carrier12288
import ErdosGyarfas.Round7TW4Part3Carrier13824
import ErdosGyarfas.Round7TW4Part3Carrier15360
import ErdosGyarfas.Round7TW4Part3Carrier16896
import ErdosGyarfas.Round7TW4Part3Carrier18432
import ErdosGyarfas.Round7TW4Part3Carrier19968
import ErdosGyarfas.Round7TW4Part3Carrier21504
import ErdosGyarfas.Round7TW4Part3Carrier23040
import ErdosGyarfas.Round7TW4Part3Carrier24576
import ErdosGyarfas.Round7TW4Part3Carrier26112
import ErdosGyarfas.Round7TW4Part3Carrier27648
import ErdosGyarfas.Round7TW4Part3Carrier29184

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

theorem carrierCheck_all : Clash.Span carrierCheck 0 30638 :=
  (Clash.splitPage 15360 (Clash.splitPage 7680 (Clash.splitPage 3072 (Clash.splitPage 1536 carrierCheckFrom0 carrierCheckFrom1536) (Clash.splitPage 4608 carrierCheckFrom3072 (Clash.splitPage 6144 carrierCheckFrom4608 carrierCheckFrom6144))) (Clash.splitPage 10752 (Clash.splitPage 9216 carrierCheckFrom7680 carrierCheckFrom9216) (Clash.splitPage 12288 carrierCheckFrom10752 (Clash.splitPage 13824 carrierCheckFrom12288 carrierCheckFrom13824)))) (Clash.splitPage 23040 (Clash.splitPage 18432 (Clash.splitPage 16896 carrierCheckFrom15360 carrierCheckFrom16896) (Clash.splitPage 19968 carrierCheckFrom18432 (Clash.splitPage 21504 carrierCheckFrom19968 carrierCheckFrom21504))) (Clash.splitPage 26112 (Clash.splitPage 24576 carrierCheckFrom23040 carrierCheckFrom24576) (Clash.splitPage 27648 carrierCheckFrom26112 (Clash.splitPage 29184 carrierCheckFrom27648 carrierCheckFrom29184)))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
