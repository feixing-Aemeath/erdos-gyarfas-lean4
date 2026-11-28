import ErdosGyarfas.Round7TW4Part3Neighbors0
import ErdosGyarfas.Round7TW4Part3Neighbors2880
import ErdosGyarfas.Round7TW4Part3Neighbors5760
import ErdosGyarfas.Round7TW4Part3Neighbors8640
import ErdosGyarfas.Round7TW4Part3Neighbors11520
import ErdosGyarfas.Round7TW4Part3Neighbors14400
import ErdosGyarfas.Round7TW4Part3Neighbors17280
import ErdosGyarfas.Round7TW4Part3Neighbors20160
import ErdosGyarfas.Round7TW4Part3Neighbors23040

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

theorem neighborsCheck_all : Clash.Span neighborsCheck 0 25120 :=
  (Clash.splitPage 11520 (Clash.splitPage 5760 (Clash.splitPage 2880 neighborsFrom0 neighborsFrom2880) (Clash.splitPage 8640 neighborsFrom5760 neighborsFrom8640)) (Clash.splitPage 17280 (Clash.splitPage 14400 neighborsFrom11520 neighborsFrom14400) (Clash.splitPage 20160 neighborsFrom17280 (Clash.splitPage 23040 neighborsFrom20160 neighborsFrom23040))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
