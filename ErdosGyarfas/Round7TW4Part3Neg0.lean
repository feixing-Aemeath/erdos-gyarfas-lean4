import ErdosGyarfas.Round7TW4AttachmentData

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open FullCatalogue Renaming Decomposition

private theorem page0 : Clash.Span negativeCheck 0 24 := Clash.byPage _ 0 24 (by decide +kernel)

private theorem page24 : Clash.Span negativeCheck 24 48 := Clash.byPage _ 24 24 (by decide +kernel)

private theorem page48 : Clash.Span negativeCheck 48 72 := Clash.byPage _ 48 24 (by decide +kernel)

private theorem page72 : Clash.Span negativeCheck 72 96 := Clash.byPage _ 72 24 (by decide +kernel)

private theorem page96 : Clash.Span negativeCheck 96 120 := Clash.byPage _ 96 24 (by decide +kernel)

private theorem page120 : Clash.Span negativeCheck 120 144 := Clash.byPage _ 120 24 (by decide +kernel)

private theorem page144 : Clash.Span negativeCheck 144 168 := Clash.byPage _ 144 24 (by decide +kernel)

private theorem page168 : Clash.Span negativeCheck 168 192 := Clash.byPage _ 168 24 (by decide +kernel)

private theorem page192 : Clash.Span negativeCheck 192 216 := Clash.byPage _ 192 24 (by decide +kernel)

private theorem page216 : Clash.Span negativeCheck 216 240 := Clash.byPage _ 216 24 (by decide +kernel)

private theorem page240 : Clash.Span negativeCheck 240 264 := Clash.byPage _ 240 24 (by decide +kernel)

private theorem page264 : Clash.Span negativeCheck 264 288 := Clash.byPage _ 264 24 (by decide +kernel)

private theorem page288 : Clash.Span negativeCheck 288 312 := Clash.byPage _ 288 24 (by decide +kernel)

private theorem page312 : Clash.Span negativeCheck 312 336 := Clash.byPage _ 312 24 (by decide +kernel)

private theorem page336 : Clash.Span negativeCheck 336 360 := Clash.byPage _ 336 24 (by decide +kernel)

private theorem page360 : Clash.Span negativeCheck 360 384 := Clash.byPage _ 360 24 (by decide +kernel)

private theorem page384 : Clash.Span negativeCheck 384 408 := Clash.byPage _ 384 24 (by decide +kernel)

private theorem page408 : Clash.Span negativeCheck 408 432 := Clash.byPage _ 408 24 (by decide +kernel)

private theorem page432 : Clash.Span negativeCheck 432 456 := Clash.byPage _ 432 24 (by decide +kernel)

private theorem page456 : Clash.Span negativeCheck 456 480 := Clash.byPage _ 456 24 (by decide +kernel)

private theorem page480 : Clash.Span negativeCheck 480 504 := Clash.byPage _ 480 24 (by decide +kernel)

private theorem page504 : Clash.Span negativeCheck 504 528 := Clash.byPage _ 504 24 (by decide +kernel)

private theorem page528 : Clash.Span negativeCheck 528 552 := Clash.byPage _ 528 24 (by decide +kernel)

private theorem page552 : Clash.Span negativeCheck 552 576 := Clash.byPage _ 552 24 (by decide +kernel)

private theorem page576 : Clash.Span negativeCheck 576 600 := Clash.byPage _ 576 24 (by decide +kernel)

private theorem page600 : Clash.Span negativeCheck 600 624 := Clash.byPage _ 600 24 (by decide +kernel)

private theorem page624 : Clash.Span negativeCheck 624 648 := Clash.byPage _ 624 24 (by decide +kernel)

private theorem page648 : Clash.Span negativeCheck 648 672 := Clash.byPage _ 648 24 (by decide +kernel)

private theorem page672 : Clash.Span negativeCheck 672 696 := Clash.byPage _ 672 24 (by decide +kernel)

private theorem page696 : Clash.Span negativeCheck 696 720 := Clash.byPage _ 696 24 (by decide +kernel)

private theorem page720 : Clash.Span negativeCheck 720 744 := Clash.byPage _ 720 24 (by decide +kernel)

private theorem page744 : Clash.Span negativeCheck 744 768 := Clash.byPage _ 744 24 (by decide +kernel)

private theorem page768 : Clash.Span negativeCheck 768 792 := Clash.byPage _ 768 24 (by decide +kernel)

private theorem page792 : Clash.Span negativeCheck 792 816 := Clash.byPage _ 792 24 (by decide +kernel)

private theorem page816 : Clash.Span negativeCheck 816 840 := Clash.byPage _ 816 24 (by decide +kernel)

private theorem page840 : Clash.Span negativeCheck 840 864 := Clash.byPage _ 840 24 (by decide +kernel)

private theorem page864 : Clash.Span negativeCheck 864 888 := Clash.byPage _ 864 24 (by decide +kernel)

private theorem page888 : Clash.Span negativeCheck 888 912 := Clash.byPage _ 888 24 (by decide +kernel)

private theorem page912 : Clash.Span negativeCheck 912 936 := Clash.byPage _ 912 24 (by decide +kernel)

private theorem page936 : Clash.Span negativeCheck 936 960 := Clash.byPage _ 936 24 (by decide +kernel)

private theorem page960 : Clash.Span negativeCheck 960 984 := Clash.byPage _ 960 24 (by decide +kernel)

private theorem page984 : Clash.Span negativeCheck 984 1008 := Clash.byPage _ 984 24 (by decide +kernel)

private theorem page1008 : Clash.Span negativeCheck 1008 1032 := Clash.byPage _ 1008 24 (by decide +kernel)

private theorem page1032 : Clash.Span negativeCheck 1032 1056 := Clash.byPage _ 1032 24 (by decide +kernel)

private theorem page1056 : Clash.Span negativeCheck 1056 1080 := Clash.byPage _ 1056 24 (by decide +kernel)

private theorem page1080 : Clash.Span negativeCheck 1080 1104 := Clash.byPage _ 1080 24 (by decide +kernel)

private theorem page1104 : Clash.Span negativeCheck 1104 1128 := Clash.byPage _ 1104 24 (by decide +kernel)

private theorem page1128 : Clash.Span negativeCheck 1128 1152 := Clash.byPage _ 1128 24 (by decide +kernel)

private theorem page1152 : Clash.Span negativeCheck 1152 1176 := Clash.byPage _ 1152 24 (by decide +kernel)

private theorem page1176 : Clash.Span negativeCheck 1176 1200 := Clash.byPage _ 1176 24 (by decide +kernel)

private theorem page1200 : Clash.Span negativeCheck 1200 1224 := Clash.byPage _ 1200 24 (by decide +kernel)

private theorem page1224 : Clash.Span negativeCheck 1224 1248 := Clash.byPage _ 1224 24 (by decide +kernel)

private theorem page1248 : Clash.Span negativeCheck 1248 1272 := Clash.byPage _ 1248 24 (by decide +kernel)

private theorem page1272 : Clash.Span negativeCheck 1272 1296 := Clash.byPage _ 1272 24 (by decide +kernel)

private theorem page1296 : Clash.Span negativeCheck 1296 1320 := Clash.byPage _ 1296 24 (by decide +kernel)

private theorem page1320 : Clash.Span negativeCheck 1320 1344 := Clash.byPage _ 1320 24 (by decide +kernel)

private theorem page1344 : Clash.Span negativeCheck 1344 1368 := Clash.byPage _ 1344 24 (by decide +kernel)

private theorem page1368 : Clash.Span negativeCheck 1368 1392 := Clash.byPage _ 1368 24 (by decide +kernel)

private theorem page1392 : Clash.Span negativeCheck 1392 1416 := Clash.byPage _ 1392 24 (by decide +kernel)

private theorem page1416 : Clash.Span negativeCheck 1416 1440 := Clash.byPage _ 1416 24 (by decide +kernel)

private theorem page1440 : Clash.Span negativeCheck 1440 1464 := Clash.byPage _ 1440 24 (by decide +kernel)

private theorem page1464 : Clash.Span negativeCheck 1464 1488 := Clash.byPage _ 1464 24 (by decide +kernel)

private theorem page1488 : Clash.Span negativeCheck 1488 1512 := Clash.byPage _ 1488 24 (by decide +kernel)

private theorem page1512 : Clash.Span negativeCheck 1512 1536 := Clash.byPage _ 1512 24 (by decide +kernel)

private theorem page1536 : Clash.Span negativeCheck 1536 1560 := Clash.byPage _ 1536 24 (by decide +kernel)

private theorem page1560 : Clash.Span negativeCheck 1560 1584 := Clash.byPage _ 1560 24 (by decide +kernel)

private theorem page1584 : Clash.Span negativeCheck 1584 1608 := Clash.byPage _ 1584 24 (by decide +kernel)

private theorem page1608 : Clash.Span negativeCheck 1608 1632 := Clash.byPage _ 1608 24 (by decide +kernel)

private theorem page1632 : Clash.Span negativeCheck 1632 1656 := Clash.byPage _ 1632 24 (by decide +kernel)

private theorem page1656 : Clash.Span negativeCheck 1656 1680 := Clash.byPage _ 1656 24 (by decide +kernel)

private theorem page1680 : Clash.Span negativeCheck 1680 1704 := Clash.byPage _ 1680 24 (by decide +kernel)

private theorem page1704 : Clash.Span negativeCheck 1704 1728 := Clash.byPage _ 1704 24 (by decide +kernel)

private theorem page1728 : Clash.Span negativeCheck 1728 1752 := Clash.byPage _ 1728 24 (by decide +kernel)

private theorem page1752 : Clash.Span negativeCheck 1752 1776 := Clash.byPage _ 1752 24 (by decide +kernel)

private theorem page1776 : Clash.Span negativeCheck 1776 1800 := Clash.byPage _ 1776 24 (by decide +kernel)

private theorem page1800 : Clash.Span negativeCheck 1800 1824 := Clash.byPage _ 1800 24 (by decide +kernel)

private theorem page1824 : Clash.Span negativeCheck 1824 1848 := Clash.byPage _ 1824 24 (by decide +kernel)

private theorem page1848 : Clash.Span negativeCheck 1848 1872 := Clash.byPage _ 1848 24 (by decide +kernel)

private theorem page1872 : Clash.Span negativeCheck 1872 1896 := Clash.byPage _ 1872 24 (by decide +kernel)

private theorem page1896 : Clash.Span negativeCheck 1896 1920 := Clash.byPage _ 1896 24 (by decide +kernel)

private theorem page1920 : Clash.Span negativeCheck 1920 1944 := Clash.byPage _ 1920 24 (by decide +kernel)

private theorem page1944 : Clash.Span negativeCheck 1944 1968 := Clash.byPage _ 1944 24 (by decide +kernel)

private theorem page1968 : Clash.Span negativeCheck 1968 1992 := Clash.byPage _ 1968 24 (by decide +kernel)

private theorem page1992 : Clash.Span negativeCheck 1992 2016 := Clash.byPage _ 1992 24 (by decide +kernel)

private theorem page2016 : Clash.Span negativeCheck 2016 2040 := Clash.byPage _ 2016 24 (by decide +kernel)

private theorem page2040 : Clash.Span negativeCheck 2040 2064 := Clash.byPage _ 2040 24 (by decide +kernel)

private theorem page2064 : Clash.Span negativeCheck 2064 2088 := Clash.byPage _ 2064 24 (by decide +kernel)

private theorem page2088 : Clash.Span negativeCheck 2088 2112 := Clash.byPage _ 2088 24 (by decide +kernel)

private theorem page2112 : Clash.Span negativeCheck 2112 2136 := Clash.byPage _ 2112 24 (by decide +kernel)

private theorem page2136 : Clash.Span negativeCheck 2136 2160 := Clash.byPage _ 2136 24 (by decide +kernel)

private theorem page2160 : Clash.Span negativeCheck 2160 2184 := Clash.byPage _ 2160 24 (by decide +kernel)

private theorem page2184 : Clash.Span negativeCheck 2184 2208 := Clash.byPage _ 2184 24 (by decide +kernel)

private theorem page2208 : Clash.Span negativeCheck 2208 2232 := Clash.byPage _ 2208 24 (by decide +kernel)

private theorem page2232 : Clash.Span negativeCheck 2232 2256 := Clash.byPage _ 2232 24 (by decide +kernel)

private theorem page2256 : Clash.Span negativeCheck 2256 2280 := Clash.byPage _ 2256 24 (by decide +kernel)

private theorem page2280 : Clash.Span negativeCheck 2280 2304 := Clash.byPage _ 2280 24 (by decide +kernel)

private theorem page2304 : Clash.Span negativeCheck 2304 2328 := Clash.byPage _ 2304 24 (by decide +kernel)

private theorem page2328 : Clash.Span negativeCheck 2328 2352 := Clash.byPage _ 2328 24 (by decide +kernel)

private theorem page2352 : Clash.Span negativeCheck 2352 2376 := Clash.byPage _ 2352 24 (by decide +kernel)

private theorem page2376 : Clash.Span negativeCheck 2376 2400 := Clash.byPage _ 2376 24 (by decide +kernel)

private theorem page2400 : Clash.Span negativeCheck 2400 2424 := Clash.byPage _ 2400 24 (by decide +kernel)

private theorem page2424 : Clash.Span negativeCheck 2424 2448 := Clash.byPage _ 2424 24 (by decide +kernel)

private theorem page2448 : Clash.Span negativeCheck 2448 2472 := Clash.byPage _ 2448 24 (by decide +kernel)

private theorem page2472 : Clash.Span negativeCheck 2472 2496 := Clash.byPage _ 2472 24 (by decide +kernel)

private theorem page2496 : Clash.Span negativeCheck 2496 2520 := Clash.byPage _ 2496 24 (by decide +kernel)

private theorem page2520 : Clash.Span negativeCheck 2520 2544 := Clash.byPage _ 2520 24 (by decide +kernel)

private theorem page2544 : Clash.Span negativeCheck 2544 2568 := Clash.byPage _ 2544 24 (by decide +kernel)

private theorem page2568 : Clash.Span negativeCheck 2568 2592 := Clash.byPage _ 2568 24 (by decide +kernel)

private theorem page2592 : Clash.Span negativeCheck 2592 2616 := Clash.byPage _ 2592 24 (by decide +kernel)

private theorem page2616 : Clash.Span negativeCheck 2616 2640 := Clash.byPage _ 2616 24 (by decide +kernel)

private theorem page2640 : Clash.Span negativeCheck 2640 2664 := Clash.byPage _ 2640 24 (by decide +kernel)

private theorem page2664 : Clash.Span negativeCheck 2664 2688 := Clash.byPage _ 2664 24 (by decide +kernel)

private theorem page2688 : Clash.Span negativeCheck 2688 2712 := Clash.byPage _ 2688 24 (by decide +kernel)

private theorem page2712 : Clash.Span negativeCheck 2712 2736 := Clash.byPage _ 2712 24 (by decide +kernel)

private theorem page2736 : Clash.Span negativeCheck 2736 2760 := Clash.byPage _ 2736 24 (by decide +kernel)

private theorem page2760 : Clash.Span negativeCheck 2760 2784 := Clash.byPage _ 2760 24 (by decide +kernel)

private theorem page2784 : Clash.Span negativeCheck 2784 2808 := Clash.byPage _ 2784 24 (by decide +kernel)

private theorem page2808 : Clash.Span negativeCheck 2808 2832 := Clash.byPage _ 2808 24 (by decide +kernel)

private theorem page2832 : Clash.Span negativeCheck 2832 2856 := Clash.byPage _ 2832 24 (by decide +kernel)

private theorem page2856 : Clash.Span negativeCheck 2856 2880 := Clash.byPage _ 2856 24 (by decide +kernel)

private theorem page2880 : Clash.Span negativeCheck 2880 2904 := Clash.byPage _ 2880 24 (by decide +kernel)

private theorem page2904 : Clash.Span negativeCheck 2904 2928 := Clash.byPage _ 2904 24 (by decide +kernel)

private theorem page2928 : Clash.Span negativeCheck 2928 2952 := Clash.byPage _ 2928 24 (by decide +kernel)

private theorem page2952 : Clash.Span negativeCheck 2952 2976 := Clash.byPage _ 2952 24 (by decide +kernel)

private theorem page2976 : Clash.Span negativeCheck 2976 3000 := Clash.byPage _ 2976 24 (by decide +kernel)

private theorem page3000 : Clash.Span negativeCheck 3000 3024 := Clash.byPage _ 3000 24 (by decide +kernel)

private theorem page3024 : Clash.Span negativeCheck 3024 3048 := Clash.byPage _ 3024 24 (by decide +kernel)

private theorem page3048 : Clash.Span negativeCheck 3048 3072 := Clash.byPage _ 3048 24 (by decide +kernel)

theorem negativeChecked0 : Clash.Span negativeCheck 0 3072 :=
  (Clash.splitPage 1536 (Clash.splitPage 768 (Clash.splitPage 384 (Clash.splitPage 192 (Clash.splitPage 96 (Clash.splitPage 48 (Clash.splitPage 24 page0 page24) (Clash.splitPage 72 page48 page72)) (Clash.splitPage 144 (Clash.splitPage 120 page96 page120) (Clash.splitPage 168 page144 page168))) (Clash.splitPage 288 (Clash.splitPage 240 (Clash.splitPage 216 page192 page216) (Clash.splitPage 264 page240 page264)) (Clash.splitPage 336 (Clash.splitPage 312 page288 page312) (Clash.splitPage 360 page336 page360)))) (Clash.splitPage 576 (Clash.splitPage 480 (Clash.splitPage 432 (Clash.splitPage 408 page384 page408) (Clash.splitPage 456 page432 page456)) (Clash.splitPage 528 (Clash.splitPage 504 page480 page504) (Clash.splitPage 552 page528 page552))) (Clash.splitPage 672 (Clash.splitPage 624 (Clash.splitPage 600 page576 page600) (Clash.splitPage 648 page624 page648)) (Clash.splitPage 720 (Clash.splitPage 696 page672 page696) (Clash.splitPage 744 page720 page744))))) (Clash.splitPage 1152 (Clash.splitPage 960 (Clash.splitPage 864 (Clash.splitPage 816 (Clash.splitPage 792 page768 page792) (Clash.splitPage 840 page816 page840)) (Clash.splitPage 912 (Clash.splitPage 888 page864 page888) (Clash.splitPage 936 page912 page936))) (Clash.splitPage 1056 (Clash.splitPage 1008 (Clash.splitPage 984 page960 page984) (Clash.splitPage 1032 page1008 page1032)) (Clash.splitPage 1104 (Clash.splitPage 1080 page1056 page1080) (Clash.splitPage 1128 page1104 page1128)))) (Clash.splitPage 1344 (Clash.splitPage 1248 (Clash.splitPage 1200 (Clash.splitPage 1176 page1152 page1176) (Clash.splitPage 1224 page1200 page1224)) (Clash.splitPage 1296 (Clash.splitPage 1272 page1248 page1272) (Clash.splitPage 1320 page1296 page1320))) (Clash.splitPage 1440 (Clash.splitPage 1392 (Clash.splitPage 1368 page1344 page1368) (Clash.splitPage 1416 page1392 page1416)) (Clash.splitPage 1488 (Clash.splitPage 1464 page1440 page1464) (Clash.splitPage 1512 page1488 page1512)))))) (Clash.splitPage 2304 (Clash.splitPage 1920 (Clash.splitPage 1728 (Clash.splitPage 1632 (Clash.splitPage 1584 (Clash.splitPage 1560 page1536 page1560) (Clash.splitPage 1608 page1584 page1608)) (Clash.splitPage 1680 (Clash.splitPage 1656 page1632 page1656) (Clash.splitPage 1704 page1680 page1704))) (Clash.splitPage 1824 (Clash.splitPage 1776 (Clash.splitPage 1752 page1728 page1752) (Clash.splitPage 1800 page1776 page1800)) (Clash.splitPage 1872 (Clash.splitPage 1848 page1824 page1848) (Clash.splitPage 1896 page1872 page1896)))) (Clash.splitPage 2112 (Clash.splitPage 2016 (Clash.splitPage 1968 (Clash.splitPage 1944 page1920 page1944) (Clash.splitPage 1992 page1968 page1992)) (Clash.splitPage 2064 (Clash.splitPage 2040 page2016 page2040) (Clash.splitPage 2088 page2064 page2088))) (Clash.splitPage 2208 (Clash.splitPage 2160 (Clash.splitPage 2136 page2112 page2136) (Clash.splitPage 2184 page2160 page2184)) (Clash.splitPage 2256 (Clash.splitPage 2232 page2208 page2232) (Clash.splitPage 2280 page2256 page2280))))) (Clash.splitPage 2688 (Clash.splitPage 2496 (Clash.splitPage 2400 (Clash.splitPage 2352 (Clash.splitPage 2328 page2304 page2328) (Clash.splitPage 2376 page2352 page2376)) (Clash.splitPage 2448 (Clash.splitPage 2424 page2400 page2424) (Clash.splitPage 2472 page2448 page2472))) (Clash.splitPage 2592 (Clash.splitPage 2544 (Clash.splitPage 2520 page2496 page2520) (Clash.splitPage 2568 page2544 page2568)) (Clash.splitPage 2640 (Clash.splitPage 2616 page2592 page2616) (Clash.splitPage 2664 page2640 page2664)))) (Clash.splitPage 2880 (Clash.splitPage 2784 (Clash.splitPage 2736 (Clash.splitPage 2712 page2688 page2712) (Clash.splitPage 2760 page2736 page2760)) (Clash.splitPage 2832 (Clash.splitPage 2808 page2784 page2808) (Clash.splitPage 2856 page2832 page2856))) (Clash.splitPage 2976 (Clash.splitPage 2928 (Clash.splitPage 2904 page2880 page2904) (Clash.splitPage 2952 page2928 page2952)) (Clash.splitPage 3024 (Clash.splitPage 3000 page2976 page3000) (Clash.splitPage 3048 page3024 page3048)))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
