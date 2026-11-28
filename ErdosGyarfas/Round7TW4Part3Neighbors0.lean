import ErdosGyarfas.Round7TW4AttachmentNeighbors

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open Clash

private theorem ng0 : Clash.Span neighborsCheck 0 24 := Clash.byPage _ 0 24 (by decide +kernel)

private theorem ng24 : Clash.Span neighborsCheck 24 48 := Clash.byPage _ 24 24 (by decide +kernel)

private theorem ng48 : Clash.Span neighborsCheck 48 72 := Clash.byPage _ 48 24 (by decide +kernel)

private theorem ng72 : Clash.Span neighborsCheck 72 96 := Clash.byPage _ 72 24 (by decide +kernel)

private theorem ng96 : Clash.Span neighborsCheck 96 120 := Clash.byPage _ 96 24 (by decide +kernel)

private theorem ng120 : Clash.Span neighborsCheck 120 144 := Clash.byPage _ 120 24 (by decide +kernel)

private theorem ng144 : Clash.Span neighborsCheck 144 168 := Clash.byPage _ 144 24 (by decide +kernel)

private theorem ng168 : Clash.Span neighborsCheck 168 192 := Clash.byPage _ 168 24 (by decide +kernel)

private theorem ng192 : Clash.Span neighborsCheck 192 216 := Clash.byPage _ 192 24 (by decide +kernel)

private theorem ng216 : Clash.Span neighborsCheck 216 240 := Clash.byPage _ 216 24 (by decide +kernel)

private theorem ng240 : Clash.Span neighborsCheck 240 264 := Clash.byPage _ 240 24 (by decide +kernel)

private theorem ng264 : Clash.Span neighborsCheck 264 288 := Clash.byPage _ 264 24 (by decide +kernel)

private theorem ng288 : Clash.Span neighborsCheck 288 312 := Clash.byPage _ 288 24 (by decide +kernel)

private theorem ng312 : Clash.Span neighborsCheck 312 336 := Clash.byPage _ 312 24 (by decide +kernel)

private theorem ng336 : Clash.Span neighborsCheck 336 360 := Clash.byPage _ 336 24 (by decide +kernel)

private theorem ng360 : Clash.Span neighborsCheck 360 384 := Clash.byPage _ 360 24 (by decide +kernel)

private theorem ng384 : Clash.Span neighborsCheck 384 408 := Clash.byPage _ 384 24 (by decide +kernel)

private theorem ng408 : Clash.Span neighborsCheck 408 432 := Clash.byPage _ 408 24 (by decide +kernel)

private theorem ng432 : Clash.Span neighborsCheck 432 456 := Clash.byPage _ 432 24 (by decide +kernel)

private theorem ng456 : Clash.Span neighborsCheck 456 480 := Clash.byPage _ 456 24 (by decide +kernel)

private theorem ng480 : Clash.Span neighborsCheck 480 504 := Clash.byPage _ 480 24 (by decide +kernel)

private theorem ng504 : Clash.Span neighborsCheck 504 528 := Clash.byPage _ 504 24 (by decide +kernel)

private theorem ng528 : Clash.Span neighborsCheck 528 552 := Clash.byPage _ 528 24 (by decide +kernel)

private theorem ng552 : Clash.Span neighborsCheck 552 576 := Clash.byPage _ 552 24 (by decide +kernel)

private theorem ng576 : Clash.Span neighborsCheck 576 600 := Clash.byPage _ 576 24 (by decide +kernel)

private theorem ng600 : Clash.Span neighborsCheck 600 624 := Clash.byPage _ 600 24 (by decide +kernel)

private theorem ng624 : Clash.Span neighborsCheck 624 648 := Clash.byPage _ 624 24 (by decide +kernel)

private theorem ng648 : Clash.Span neighborsCheck 648 672 := Clash.byPage _ 648 24 (by decide +kernel)

private theorem ng672 : Clash.Span neighborsCheck 672 696 := Clash.byPage _ 672 24 (by decide +kernel)

private theorem ng696 : Clash.Span neighborsCheck 696 720 := Clash.byPage _ 696 24 (by decide +kernel)

private theorem ng720 : Clash.Span neighborsCheck 720 744 := Clash.byPage _ 720 24 (by decide +kernel)

private theorem ng744 : Clash.Span neighborsCheck 744 768 := Clash.byPage _ 744 24 (by decide +kernel)

private theorem ng768 : Clash.Span neighborsCheck 768 792 := Clash.byPage _ 768 24 (by decide +kernel)

private theorem ng792 : Clash.Span neighborsCheck 792 816 := Clash.byPage _ 792 24 (by decide +kernel)

private theorem ng816 : Clash.Span neighborsCheck 816 840 := Clash.byPage _ 816 24 (by decide +kernel)

private theorem ng840 : Clash.Span neighborsCheck 840 864 := Clash.byPage _ 840 24 (by decide +kernel)

private theorem ng864 : Clash.Span neighborsCheck 864 888 := Clash.byPage _ 864 24 (by decide +kernel)

private theorem ng888 : Clash.Span neighborsCheck 888 912 := Clash.byPage _ 888 24 (by decide +kernel)

private theorem ng912 : Clash.Span neighborsCheck 912 936 := Clash.byPage _ 912 24 (by decide +kernel)

private theorem ng936 : Clash.Span neighborsCheck 936 960 := Clash.byPage _ 936 24 (by decide +kernel)

private theorem ng960 : Clash.Span neighborsCheck 960 984 := Clash.byPage _ 960 24 (by decide +kernel)

private theorem ng984 : Clash.Span neighborsCheck 984 1008 := Clash.byPage _ 984 24 (by decide +kernel)

private theorem ng1008 : Clash.Span neighborsCheck 1008 1032 := Clash.byPage _ 1008 24 (by decide +kernel)

private theorem ng1032 : Clash.Span neighborsCheck 1032 1056 := Clash.byPage _ 1032 24 (by decide +kernel)

private theorem ng1056 : Clash.Span neighborsCheck 1056 1080 := Clash.byPage _ 1056 24 (by decide +kernel)

private theorem ng1080 : Clash.Span neighborsCheck 1080 1104 := Clash.byPage _ 1080 24 (by decide +kernel)

private theorem ng1104 : Clash.Span neighborsCheck 1104 1128 := Clash.byPage _ 1104 24 (by decide +kernel)

private theorem ng1128 : Clash.Span neighborsCheck 1128 1152 := Clash.byPage _ 1128 24 (by decide +kernel)

private theorem ng1152 : Clash.Span neighborsCheck 1152 1176 := Clash.byPage _ 1152 24 (by decide +kernel)

private theorem ng1176 : Clash.Span neighborsCheck 1176 1200 := Clash.byPage _ 1176 24 (by decide +kernel)

private theorem ng1200 : Clash.Span neighborsCheck 1200 1224 := Clash.byPage _ 1200 24 (by decide +kernel)

private theorem ng1224 : Clash.Span neighborsCheck 1224 1248 := Clash.byPage _ 1224 24 (by decide +kernel)

private theorem ng1248 : Clash.Span neighborsCheck 1248 1272 := Clash.byPage _ 1248 24 (by decide +kernel)

private theorem ng1272 : Clash.Span neighborsCheck 1272 1296 := Clash.byPage _ 1272 24 (by decide +kernel)

private theorem ng1296 : Clash.Span neighborsCheck 1296 1320 := Clash.byPage _ 1296 24 (by decide +kernel)

private theorem ng1320 : Clash.Span neighborsCheck 1320 1344 := Clash.byPage _ 1320 24 (by decide +kernel)

private theorem ng1344 : Clash.Span neighborsCheck 1344 1368 := Clash.byPage _ 1344 24 (by decide +kernel)

private theorem ng1368 : Clash.Span neighborsCheck 1368 1392 := Clash.byPage _ 1368 24 (by decide +kernel)

private theorem ng1392 : Clash.Span neighborsCheck 1392 1416 := Clash.byPage _ 1392 24 (by decide +kernel)

private theorem ng1416 : Clash.Span neighborsCheck 1416 1440 := Clash.byPage _ 1416 24 (by decide +kernel)

private theorem ng1440 : Clash.Span neighborsCheck 1440 1464 := Clash.byPage _ 1440 24 (by decide +kernel)

private theorem ng1464 : Clash.Span neighborsCheck 1464 1488 := Clash.byPage _ 1464 24 (by decide +kernel)

private theorem ng1488 : Clash.Span neighborsCheck 1488 1512 := Clash.byPage _ 1488 24 (by decide +kernel)

private theorem ng1512 : Clash.Span neighborsCheck 1512 1536 := Clash.byPage _ 1512 24 (by decide +kernel)

private theorem ng1536 : Clash.Span neighborsCheck 1536 1560 := Clash.byPage _ 1536 24 (by decide +kernel)

private theorem ng1560 : Clash.Span neighborsCheck 1560 1584 := Clash.byPage _ 1560 24 (by decide +kernel)

private theorem ng1584 : Clash.Span neighborsCheck 1584 1608 := Clash.byPage _ 1584 24 (by decide +kernel)

private theorem ng1608 : Clash.Span neighborsCheck 1608 1632 := Clash.byPage _ 1608 24 (by decide +kernel)

private theorem ng1632 : Clash.Span neighborsCheck 1632 1656 := Clash.byPage _ 1632 24 (by decide +kernel)

private theorem ng1656 : Clash.Span neighborsCheck 1656 1680 := Clash.byPage _ 1656 24 (by decide +kernel)

private theorem ng1680 : Clash.Span neighborsCheck 1680 1704 := Clash.byPage _ 1680 24 (by decide +kernel)

private theorem ng1704 : Clash.Span neighborsCheck 1704 1728 := Clash.byPage _ 1704 24 (by decide +kernel)

private theorem ng1728 : Clash.Span neighborsCheck 1728 1752 := Clash.byPage _ 1728 24 (by decide +kernel)

private theorem ng1752 : Clash.Span neighborsCheck 1752 1776 := Clash.byPage _ 1752 24 (by decide +kernel)

private theorem ng1776 : Clash.Span neighborsCheck 1776 1800 := Clash.byPage _ 1776 24 (by decide +kernel)

private theorem ng1800 : Clash.Span neighborsCheck 1800 1824 := Clash.byPage _ 1800 24 (by decide +kernel)

private theorem ng1824 : Clash.Span neighborsCheck 1824 1848 := Clash.byPage _ 1824 24 (by decide +kernel)

private theorem ng1848 : Clash.Span neighborsCheck 1848 1872 := Clash.byPage _ 1848 24 (by decide +kernel)

private theorem ng1872 : Clash.Span neighborsCheck 1872 1896 := Clash.byPage _ 1872 24 (by decide +kernel)

private theorem ng1896 : Clash.Span neighborsCheck 1896 1920 := Clash.byPage _ 1896 24 (by decide +kernel)

private theorem ng1920 : Clash.Span neighborsCheck 1920 1944 := Clash.byPage _ 1920 24 (by decide +kernel)

private theorem ng1944 : Clash.Span neighborsCheck 1944 1968 := Clash.byPage _ 1944 24 (by decide +kernel)

private theorem ng1968 : Clash.Span neighborsCheck 1968 1992 := Clash.byPage _ 1968 24 (by decide +kernel)

private theorem ng1992 : Clash.Span neighborsCheck 1992 2016 := Clash.byPage _ 1992 24 (by decide +kernel)

private theorem ng2016 : Clash.Span neighborsCheck 2016 2040 := Clash.byPage _ 2016 24 (by decide +kernel)

private theorem ng2040 : Clash.Span neighborsCheck 2040 2064 := Clash.byPage _ 2040 24 (by decide +kernel)

private theorem ng2064 : Clash.Span neighborsCheck 2064 2088 := Clash.byPage _ 2064 24 (by decide +kernel)

private theorem ng2088 : Clash.Span neighborsCheck 2088 2112 := Clash.byPage _ 2088 24 (by decide +kernel)

private theorem ng2112 : Clash.Span neighborsCheck 2112 2136 := Clash.byPage _ 2112 24 (by decide +kernel)

private theorem ng2136 : Clash.Span neighborsCheck 2136 2160 := Clash.byPage _ 2136 24 (by decide +kernel)

private theorem ng2160 : Clash.Span neighborsCheck 2160 2184 := Clash.byPage _ 2160 24 (by decide +kernel)

private theorem ng2184 : Clash.Span neighborsCheck 2184 2208 := Clash.byPage _ 2184 24 (by decide +kernel)

private theorem ng2208 : Clash.Span neighborsCheck 2208 2232 := Clash.byPage _ 2208 24 (by decide +kernel)

private theorem ng2232 : Clash.Span neighborsCheck 2232 2256 := Clash.byPage _ 2232 24 (by decide +kernel)

private theorem ng2256 : Clash.Span neighborsCheck 2256 2280 := Clash.byPage _ 2256 24 (by decide +kernel)

private theorem ng2280 : Clash.Span neighborsCheck 2280 2304 := Clash.byPage _ 2280 24 (by decide +kernel)

private theorem ng2304 : Clash.Span neighborsCheck 2304 2328 := Clash.byPage _ 2304 24 (by decide +kernel)

private theorem ng2328 : Clash.Span neighborsCheck 2328 2352 := Clash.byPage _ 2328 24 (by decide +kernel)

private theorem ng2352 : Clash.Span neighborsCheck 2352 2376 := Clash.byPage _ 2352 24 (by decide +kernel)

private theorem ng2376 : Clash.Span neighborsCheck 2376 2400 := Clash.byPage _ 2376 24 (by decide +kernel)

private theorem ng2400 : Clash.Span neighborsCheck 2400 2424 := Clash.byPage _ 2400 24 (by decide +kernel)

private theorem ng2424 : Clash.Span neighborsCheck 2424 2448 := Clash.byPage _ 2424 24 (by decide +kernel)

private theorem ng2448 : Clash.Span neighborsCheck 2448 2472 := Clash.byPage _ 2448 24 (by decide +kernel)

private theorem ng2472 : Clash.Span neighborsCheck 2472 2496 := Clash.byPage _ 2472 24 (by decide +kernel)

private theorem ng2496 : Clash.Span neighborsCheck 2496 2520 := Clash.byPage _ 2496 24 (by decide +kernel)

private theorem ng2520 : Clash.Span neighborsCheck 2520 2544 := Clash.byPage _ 2520 24 (by decide +kernel)

private theorem ng2544 : Clash.Span neighborsCheck 2544 2568 := Clash.byPage _ 2544 24 (by decide +kernel)

private theorem ng2568 : Clash.Span neighborsCheck 2568 2592 := Clash.byPage _ 2568 24 (by decide +kernel)

private theorem ng2592 : Clash.Span neighborsCheck 2592 2616 := Clash.byPage _ 2592 24 (by decide +kernel)

private theorem ng2616 : Clash.Span neighborsCheck 2616 2640 := Clash.byPage _ 2616 24 (by decide +kernel)

private theorem ng2640 : Clash.Span neighborsCheck 2640 2664 := Clash.byPage _ 2640 24 (by decide +kernel)

private theorem ng2664 : Clash.Span neighborsCheck 2664 2688 := Clash.byPage _ 2664 24 (by decide +kernel)

private theorem ng2688 : Clash.Span neighborsCheck 2688 2712 := Clash.byPage _ 2688 24 (by decide +kernel)

private theorem ng2712 : Clash.Span neighborsCheck 2712 2736 := Clash.byPage _ 2712 24 (by decide +kernel)

private theorem ng2736 : Clash.Span neighborsCheck 2736 2760 := Clash.byPage _ 2736 24 (by decide +kernel)

private theorem ng2760 : Clash.Span neighborsCheck 2760 2784 := Clash.byPage _ 2760 24 (by decide +kernel)

private theorem ng2784 : Clash.Span neighborsCheck 2784 2808 := Clash.byPage _ 2784 24 (by decide +kernel)

private theorem ng2808 : Clash.Span neighborsCheck 2808 2832 := Clash.byPage _ 2808 24 (by decide +kernel)

private theorem ng2832 : Clash.Span neighborsCheck 2832 2856 := Clash.byPage _ 2832 24 (by decide +kernel)

private theorem ng2856 : Clash.Span neighborsCheck 2856 2880 := Clash.byPage _ 2856 24 (by decide +kernel)

theorem neighborsFrom0 : Clash.Span neighborsCheck 0 2880 :=
  (Clash.splitPage 1440 (Clash.splitPage 720 (Clash.splitPage 360 (Clash.splitPage 168 (Clash.splitPage 72 (Clash.splitPage 24 ng0 (Clash.splitPage 48 ng24 ng48)) (Clash.splitPage 120 (Clash.splitPage 96 ng72 ng96) (Clash.splitPage 144 ng120 ng144))) (Clash.splitPage 264 (Clash.splitPage 216 (Clash.splitPage 192 ng168 ng192) (Clash.splitPage 240 ng216 ng240)) (Clash.splitPage 312 (Clash.splitPage 288 ng264 ng288) (Clash.splitPage 336 ng312 ng336)))) (Clash.splitPage 528 (Clash.splitPage 432 (Clash.splitPage 384 ng360 (Clash.splitPage 408 ng384 ng408)) (Clash.splitPage 480 (Clash.splitPage 456 ng432 ng456) (Clash.splitPage 504 ng480 ng504))) (Clash.splitPage 624 (Clash.splitPage 576 (Clash.splitPage 552 ng528 ng552) (Clash.splitPage 600 ng576 ng600)) (Clash.splitPage 672 (Clash.splitPage 648 ng624 ng648) (Clash.splitPage 696 ng672 ng696))))) (Clash.splitPage 1080 (Clash.splitPage 888 (Clash.splitPage 792 (Clash.splitPage 744 ng720 (Clash.splitPage 768 ng744 ng768)) (Clash.splitPage 840 (Clash.splitPage 816 ng792 ng816) (Clash.splitPage 864 ng840 ng864))) (Clash.splitPage 984 (Clash.splitPage 936 (Clash.splitPage 912 ng888 ng912) (Clash.splitPage 960 ng936 ng960)) (Clash.splitPage 1032 (Clash.splitPage 1008 ng984 ng1008) (Clash.splitPage 1056 ng1032 ng1056)))) (Clash.splitPage 1248 (Clash.splitPage 1152 (Clash.splitPage 1104 ng1080 (Clash.splitPage 1128 ng1104 ng1128)) (Clash.splitPage 1200 (Clash.splitPage 1176 ng1152 ng1176) (Clash.splitPage 1224 ng1200 ng1224))) (Clash.splitPage 1344 (Clash.splitPage 1296 (Clash.splitPage 1272 ng1248 ng1272) (Clash.splitPage 1320 ng1296 ng1320)) (Clash.splitPage 1392 (Clash.splitPage 1368 ng1344 ng1368) (Clash.splitPage 1416 ng1392 ng1416)))))) (Clash.splitPage 2160 (Clash.splitPage 1800 (Clash.splitPage 1608 (Clash.splitPage 1512 (Clash.splitPage 1464 ng1440 (Clash.splitPage 1488 ng1464 ng1488)) (Clash.splitPage 1560 (Clash.splitPage 1536 ng1512 ng1536) (Clash.splitPage 1584 ng1560 ng1584))) (Clash.splitPage 1704 (Clash.splitPage 1656 (Clash.splitPage 1632 ng1608 ng1632) (Clash.splitPage 1680 ng1656 ng1680)) (Clash.splitPage 1752 (Clash.splitPage 1728 ng1704 ng1728) (Clash.splitPage 1776 ng1752 ng1776)))) (Clash.splitPage 1968 (Clash.splitPage 1872 (Clash.splitPage 1824 ng1800 (Clash.splitPage 1848 ng1824 ng1848)) (Clash.splitPage 1920 (Clash.splitPage 1896 ng1872 ng1896) (Clash.splitPage 1944 ng1920 ng1944))) (Clash.splitPage 2064 (Clash.splitPage 2016 (Clash.splitPage 1992 ng1968 ng1992) (Clash.splitPage 2040 ng2016 ng2040)) (Clash.splitPage 2112 (Clash.splitPage 2088 ng2064 ng2088) (Clash.splitPage 2136 ng2112 ng2136))))) (Clash.splitPage 2520 (Clash.splitPage 2328 (Clash.splitPage 2232 (Clash.splitPage 2184 ng2160 (Clash.splitPage 2208 ng2184 ng2208)) (Clash.splitPage 2280 (Clash.splitPage 2256 ng2232 ng2256) (Clash.splitPage 2304 ng2280 ng2304))) (Clash.splitPage 2424 (Clash.splitPage 2376 (Clash.splitPage 2352 ng2328 ng2352) (Clash.splitPage 2400 ng2376 ng2400)) (Clash.splitPage 2472 (Clash.splitPage 2448 ng2424 ng2448) (Clash.splitPage 2496 ng2472 ng2496)))) (Clash.splitPage 2688 (Clash.splitPage 2592 (Clash.splitPage 2544 ng2520 (Clash.splitPage 2568 ng2544 ng2568)) (Clash.splitPage 2640 (Clash.splitPage 2616 ng2592 ng2616) (Clash.splitPage 2664 ng2640 ng2664))) (Clash.splitPage 2784 (Clash.splitPage 2736 (Clash.splitPage 2712 ng2688 ng2712) (Clash.splitPage 2760 ng2736 ng2760)) (Clash.splitPage 2832 (Clash.splitPage 2808 ng2784 ng2808) (Clash.splitPage 2856 ng2832 ng2856)))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
