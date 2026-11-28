import ErdosGyarfas.Round7TW4Part3Cover5
import ErdosGyarfas.Round7TW4Part3Cover3077
import ErdosGyarfas.Round7TW4Part3Cover6149
import ErdosGyarfas.Round7TW4Part3Cover9221
import ErdosGyarfas.Round7TW4Part3Cover12293
import ErdosGyarfas.Round7TW4Part3Cover15365
import ErdosGyarfas.Round7TW4Part3Cover18437
import ErdosGyarfas.Round7TW4Part3Cover21509
import ErdosGyarfas.Round7TW4Part3Cover24581
import ErdosGyarfas.Round7TW4Part3Cover27653
import ErdosGyarfas.Round7TW4Part3Cover30725
import ErdosGyarfas.Round7TW4Part3Cover33797
import ErdosGyarfas.Round7TW4Part3Cover36869
import ErdosGyarfas.Round7TW4Part3Cover39941
import ErdosGyarfas.Round7TW4Part3CoverLast

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

theorem rowCoverage_all : Clash.Span rowCoverage 5 43880 :=
  (Clash.splitPage 21509 (Clash.splitPage 9221 (Clash.splitPage 3077 rowCoverageFrom5 (Clash.splitPage 6149 rowCoverageFrom3077 rowCoverageFrom6149)) (Clash.splitPage 15365 (Clash.splitPage 12293 rowCoverageFrom9221 rowCoverageFrom12293) (Clash.splitPage 18437 rowCoverageFrom15365 rowCoverageFrom18437))) (Clash.splitPage 33797 (Clash.splitPage 27653 (Clash.splitPage 24581 rowCoverageFrom21509 rowCoverageFrom24581) (Clash.splitPage 30725 rowCoverageFrom27653 rowCoverageFrom30725)) (Clash.splitPage 39941 (Clash.splitPage 36869 rowCoverageFrom33797 rowCoverageFrom36869) (Clash.splitPage 42595 rowCoverageFrom39941 rowCoverageFrom42595))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
