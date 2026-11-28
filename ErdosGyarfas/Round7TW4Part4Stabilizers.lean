import ErdosGyarfas.Round7TW4OrientationTables

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Orientation

open RootCatalogue FullCatalogue Clash Units

private theorem c0 : Span baseCheck 0 8 := byPage _ 0 8 (by decide +kernel)
private theorem c8 : Span baseCheck 8 16 := byPage _ 8 8 (by decide +kernel)
private theorem c16 : Span baseCheck 16 24 := byPage _ 16 8 (by decide +kernel)
private theorem c24 : Span baseCheck 24 32 := byPage _ 24 8 (by decide +kernel)
private theorem c32 : Span baseCheck 32 40 := byPage _ 32 8 (by decide +kernel)
private theorem c40 : Span baseCheck 40 48 := byPage _ 40 8 (by decide +kernel)
private theorem c48 : Span baseCheck 48 56 := byPage _ 48 8 (by decide +kernel)
private theorem c56 : Span baseCheck 56 64 := byPage _ 56 8 (by decide +kernel)
private theorem c64 : Span baseCheck 64 72 := byPage _ 64 8 (by decide +kernel)
private theorem c72 : Span baseCheck 72 80 := byPage _ 72 8 (by decide +kernel)
private theorem c80 : Span baseCheck 80 88 := byPage _ 80 8 (by decide +kernel)
private theorem c88 : Span baseCheck 88 96 := byPage _ 88 8 (by decide +kernel)
private theorem c96 : Span baseCheck 96 104 := byPage _ 96 8 (by decide +kernel)
private theorem c104 : Span baseCheck 104 112 := byPage _ 104 8 (by decide +kernel)
private theorem c112 : Span baseCheck 112 120 := byPage _ 112 8 (by decide +kernel)
private theorem c120 : Span baseCheck 120 128 := byPage _ 120 8 (by decide +kernel)
private theorem c128 : Span baseCheck 128 136 := byPage _ 128 8 (by decide +kernel)
private theorem c136 : Span baseCheck 136 144 := byPage _ 136 8 (by decide +kernel)
private theorem c144 : Span baseCheck 144 152 := byPage _ 144 8 (by decide +kernel)
private theorem c152 : Span baseCheck 152 160 := byPage _ 152 8 (by decide +kernel)
private theorem c160 : Span baseCheck 160 168 := byPage _ 160 8 (by decide +kernel)
private theorem c168 : Span baseCheck 168 176 := byPage _ 168 8 (by decide +kernel)
private theorem c176 : Span baseCheck 176 184 := byPage _ 176 8 (by decide +kernel)
private theorem c184 : Span baseCheck 184 192 := byPage _ 184 8 (by decide +kernel)
private theorem c192 : Span baseCheck 192 200 := byPage _ 192 8 (by decide +kernel)
private theorem c200 : Span baseCheck 200 208 := byPage _ 200 8 (by decide +kernel)
private theorem c208 : Span baseCheck 208 216 := byPage _ 208 8 (by decide +kernel)
private theorem c216 : Span baseCheck 216 224 := byPage _ 216 8 (by decide +kernel)
private theorem c224 : Span baseCheck 224 232 := byPage _ 224 8 (by decide +kernel)
private theorem c232 : Span baseCheck 232 240 := byPage _ 232 8 (by decide +kernel)
private theorem c240 : Span baseCheck 240 248 := byPage _ 240 8 (by decide +kernel)
private theorem c248 : Span baseCheck 248 256 := byPage _ 248 8 (by decide +kernel)
private theorem c256 : Span baseCheck 256 264 := byPage _ 256 8 (by decide +kernel)
private theorem c264 : Span baseCheck 264 272 := byPage _ 264 8 (by decide +kernel)
private theorem c272 : Span baseCheck 272 280 := byPage _ 272 8 (by decide +kernel)
private theorem c280 : Span baseCheck 280 288 := byPage _ 280 8 (by decide +kernel)
private theorem c288 : Span baseCheck 288 296 := byPage _ 288 8 (by decide +kernel)
private theorem c296 : Span baseCheck 296 304 := byPage _ 296 8 (by decide +kernel)
private theorem c304 : Span baseCheck 304 312 := byPage _ 304 8 (by decide +kernel)
private theorem c312 : Span baseCheck 312 320 := byPage _ 312 8 (by decide +kernel)
private theorem c320 : Span baseCheck 320 328 := byPage _ 320 8 (by decide +kernel)
private theorem c328 : Span baseCheck 328 336 := byPage _ 328 8 (by decide +kernel)
private theorem c336 : Span baseCheck 336 344 := byPage _ 336 8 (by decide +kernel)
private theorem c344 : Span baseCheck 344 352 := byPage _ 344 8 (by decide +kernel)
private theorem c352 : Span baseCheck 352 360 := byPage _ 352 8 (by decide +kernel)
private theorem c360 : Span baseCheck 360 368 := byPage _ 360 8 (by decide +kernel)
private theorem c368 : Span baseCheck 368 376 := byPage _ 368 8 (by decide +kernel)
private theorem c376 : Span baseCheck 376 384 := byPage _ 376 8 (by decide +kernel)
private theorem c384 : Span baseCheck 384 392 := byPage _ 384 8 (by decide +kernel)
private theorem c392 : Span baseCheck 392 400 := byPage _ 392 8 (by decide +kernel)
private theorem c400 : Span baseCheck 400 408 := byPage _ 400 8 (by decide +kernel)
private theorem c408 : Span baseCheck 408 416 := byPage _ 408 8 (by decide +kernel)
private theorem c416 : Span baseCheck 416 424 := byPage _ 416 8 (by decide +kernel)
private theorem c424 : Span baseCheck 424 432 := byPage _ 424 8 (by decide +kernel)
private theorem c432 : Span baseCheck 432 440 := byPage _ 432 8 (by decide +kernel)
private theorem c440 : Span baseCheck 440 448 := byPage _ 440 8 (by decide +kernel)
private theorem c448 : Span baseCheck 448 456 := byPage _ 448 8 (by decide +kernel)
private theorem c456 : Span baseCheck 456 464 := byPage _ 456 8 (by decide +kernel)
private theorem c464 : Span baseCheck 464 472 := byPage _ 464 8 (by decide +kernel)
private theorem c472 : Span baseCheck 472 480 := byPage _ 472 8 (by decide +kernel)
private theorem c480 : Span baseCheck 480 488 := byPage _ 480 8 (by decide +kernel)
private theorem c488 : Span baseCheck 488 496 := byPage _ 488 8 (by decide +kernel)
private theorem c496 : Span baseCheck 496 504 := byPage _ 496 8 (by decide +kernel)
private theorem c504 : Span baseCheck 504 512 := byPage _ 504 8 (by decide +kernel)
private theorem c512 : Span baseCheck 512 520 := byPage _ 512 8 (by decide +kernel)
private theorem c520 : Span baseCheck 520 528 := byPage _ 520 8 (by decide +kernel)
private theorem c528 : Span baseCheck 528 536 := byPage _ 528 8 (by decide +kernel)
private theorem c536 : Span baseCheck 536 544 := byPage _ 536 8 (by decide +kernel)
private theorem c544 : Span baseCheck 544 552 := byPage _ 544 8 (by decide +kernel)
private theorem c552 : Span baseCheck 552 560 := byPage _ 552 8 (by decide +kernel)
private theorem c560 : Span baseCheck 560 568 := byPage _ 560 8 (by decide +kernel)
private theorem c568 : Span baseCheck 568 576 := byPage _ 568 8 (by decide +kernel)
private theorem c576 : Span baseCheck 576 584 := byPage _ 576 8 (by decide +kernel)
private theorem c584 : Span baseCheck 584 592 := byPage _ 584 8 (by decide +kernel)
private theorem c592 : Span baseCheck 592 600 := byPage _ 592 8 (by decide +kernel)
private theorem c600 : Span baseCheck 600 608 := byPage _ 600 8 (by decide +kernel)
private theorem c608 : Span baseCheck 608 616 := byPage _ 608 8 (by decide +kernel)
private theorem c616 : Span baseCheck 616 624 := byPage _ 616 8 (by decide +kernel)
private theorem c624 : Span baseCheck 624 632 := byPage _ 624 8 (by decide +kernel)
private theorem c632 : Span baseCheck 632 640 := byPage _ 632 8 (by decide +kernel)
private theorem c640 : Span baseCheck 640 648 := byPage _ 640 8 (by decide +kernel)
private theorem c648 : Span baseCheck 648 656 := byPage _ 648 8 (by decide +kernel)
private theorem c656 : Span baseCheck 656 664 := byPage _ 656 8 (by decide +kernel)
private theorem c664 : Span baseCheck 664 672 := byPage _ 664 8 (by decide +kernel)
private theorem c672 : Span baseCheck 672 680 := byPage _ 672 8 (by decide +kernel)
private theorem c680 : Span baseCheck 680 688 := byPage _ 680 8 (by decide +kernel)
private theorem c688 : Span baseCheck 688 696 := byPage _ 688 8 (by decide +kernel)
private theorem c696 : Span baseCheck 696 704 := byPage _ 696 8 (by decide +kernel)
private theorem c704 : Span baseCheck 704 712 := byPage _ 704 8 (by decide +kernel)
private theorem c712 : Span baseCheck 712 720 := byPage _ 712 8 (by decide +kernel)
private theorem c720 : Span baseCheck 720 728 := byPage _ 720 8 (by decide +kernel)
private theorem c728 : Span baseCheck 728 736 := byPage _ 728 8 (by decide +kernel)
private theorem c736 : Span baseCheck 736 744 := byPage _ 736 8 (by decide +kernel)
private theorem c744 : Span baseCheck 744 752 := byPage _ 744 8 (by decide +kernel)
private theorem c752 : Span baseCheck 752 760 := byPage _ 752 8 (by decide +kernel)
private theorem c760 : Span baseCheck 760 768 := byPage _ 760 8 (by decide +kernel)
private theorem c768 : Span baseCheck 768 776 := byPage _ 768 8 (by decide +kernel)
private theorem c776 : Span baseCheck 776 784 := byPage _ 776 8 (by decide +kernel)
private theorem c784 : Span baseCheck 784 792 := byPage _ 784 8 (by decide +kernel)
private theorem c792 : Span baseCheck 792 800 := byPage _ 792 8 (by decide +kernel)
private theorem c800 : Span baseCheck 800 808 := byPage _ 800 8 (by decide +kernel)
private theorem c808 : Span baseCheck 808 816 := byPage _ 808 8 (by decide +kernel)
private theorem c816 : Span baseCheck 816 824 := byPage _ 816 8 (by decide +kernel)
private theorem c824 : Span baseCheck 824 832 := byPage _ 824 8 (by decide +kernel)
private theorem c832 : Span baseCheck 832 840 := byPage _ 832 8 (by decide +kernel)
private theorem c840 : Span baseCheck 840 848 := byPage _ 840 8 (by decide +kernel)
private theorem c848 : Span baseCheck 848 856 := byPage _ 848 8 (by decide +kernel)
private theorem c856 : Span baseCheck 856 864 := byPage _ 856 8 (by decide +kernel)
private theorem c864 : Span baseCheck 864 872 := byPage _ 864 8 (by decide +kernel)
private theorem c872 : Span baseCheck 872 880 := byPage _ 872 8 (by decide +kernel)
private theorem c880 : Span baseCheck 880 888 := byPage _ 880 8 (by decide +kernel)
private theorem c888 : Span baseCheck 888 896 := byPage _ 888 8 (by decide +kernel)
private theorem c896 : Span baseCheck 896 904 := byPage _ 896 8 (by decide +kernel)
private theorem c904 : Span baseCheck 904 912 := byPage _ 904 8 (by decide +kernel)
private theorem c912 : Span baseCheck 912 920 := byPage _ 912 8 (by decide +kernel)
private theorem c920 : Span baseCheck 920 928 := byPage _ 920 8 (by decide +kernel)
private theorem c928 : Span baseCheck 928 936 := byPage _ 928 8 (by decide +kernel)
private theorem c936 : Span baseCheck 936 944 := byPage _ 936 8 (by decide +kernel)
private theorem c944 : Span baseCheck 944 952 := byPage _ 944 8 (by decide +kernel)
private theorem c952 : Span baseCheck 952 960 := byPage _ 952 8 (by decide +kernel)
private theorem c960 : Span baseCheck 960 968 := byPage _ 960 8 (by decide +kernel)
private theorem c968 : Span baseCheck 968 976 := byPage _ 968 8 (by decide +kernel)
private theorem c976 : Span baseCheck 976 984 := byPage _ 976 8 (by decide +kernel)
private theorem c984 : Span baseCheck 984 992 := byPage _ 984 8 (by decide +kernel)
private theorem c992 : Span baseCheck 992 1000 := byPage _ 992 8 (by decide +kernel)
private theorem c1000 : Span baseCheck 1000 1008 := byPage _ 1000 8 (by decide +kernel)
private theorem c1008 : Span baseCheck 1008 1016 := byPage _ 1008 8 (by decide +kernel)
private theorem c1016 : Span baseCheck 1016 1024 := byPage _ 1016 8 (by decide +kernel)
private theorem c1024 : Span baseCheck 1024 1032 := byPage _ 1024 8 (by decide +kernel)
private theorem c1032 : Span baseCheck 1032 1040 := byPage _ 1032 8 (by decide +kernel)
private theorem c1040 : Span baseCheck 1040 1048 := byPage _ 1040 8 (by decide +kernel)
private theorem c1048 : Span baseCheck 1048 1056 := byPage _ 1048 8 (by decide +kernel)
private theorem c1056 : Span baseCheck 1056 1064 := byPage _ 1056 8 (by decide +kernel)
private theorem c1064 : Span baseCheck 1064 1072 := byPage _ 1064 8 (by decide +kernel)
private theorem c1072 : Span baseCheck 1072 1080 := byPage _ 1072 8 (by decide +kernel)
private theorem c1080 : Span baseCheck 1080 1088 := byPage _ 1080 8 (by decide +kernel)
private theorem c1088 : Span baseCheck 1088 1096 := byPage _ 1088 8 (by decide +kernel)
private theorem c1096 : Span baseCheck 1096 1104 := byPage _ 1096 8 (by decide +kernel)
private theorem c1104 : Span baseCheck 1104 1112 := byPage _ 1104 8 (by decide +kernel)
private theorem c1112 : Span baseCheck 1112 1120 := byPage _ 1112 8 (by decide +kernel)
private theorem c1120 : Span baseCheck 1120 1128 := byPage _ 1120 8 (by decide +kernel)
private theorem c1128 : Span baseCheck 1128 1136 := byPage _ 1128 8 (by decide +kernel)
private theorem c1136 : Span baseCheck 1136 1144 := byPage _ 1136 8 (by decide +kernel)
private theorem c1144 : Span baseCheck 1144 1152 := byPage _ 1144 8 (by decide +kernel)
private theorem c1152 : Span baseCheck 1152 1160 := byPage _ 1152 8 (by decide +kernel)
private theorem c1160 : Span baseCheck 1160 1168 := byPage _ 1160 8 (by decide +kernel)
private theorem c1168 : Span baseCheck 1168 1176 := byPage _ 1168 8 (by decide +kernel)
private theorem c1176 : Span baseCheck 1176 1184 := byPage _ 1176 8 (by decide +kernel)
private theorem c1184 : Span baseCheck 1184 1192 := byPage _ 1184 8 (by decide +kernel)
private theorem c1192 : Span baseCheck 1192 1200 := byPage _ 1192 8 (by decide +kernel)
private theorem c1200 : Span baseCheck 1200 1208 := byPage _ 1200 8 (by decide +kernel)
private theorem c1208 : Span baseCheck 1208 1216 := byPage _ 1208 8 (by decide +kernel)
private theorem c1216 : Span baseCheck 1216 1224 := byPage _ 1216 8 (by decide +kernel)
private theorem c1224 : Span baseCheck 1224 1232 := byPage _ 1224 8 (by decide +kernel)
private theorem c1232 : Span baseCheck 1232 1240 := byPage _ 1232 8 (by decide +kernel)
private theorem c1240 : Span baseCheck 1240 1248 := byPage _ 1240 8 (by decide +kernel)
private theorem c1248 : Span baseCheck 1248 1256 := byPage _ 1248 8 (by decide +kernel)
private theorem c1256 : Span baseCheck 1256 1264 := byPage _ 1256 8 (by decide +kernel)
private theorem c1264 : Span baseCheck 1264 1272 := byPage _ 1264 8 (by decide +kernel)
private theorem c1272 : Span baseCheck 1272 1280 := byPage _ 1272 8 (by decide +kernel)
private theorem c1280 : Span baseCheck 1280 1288 := byPage _ 1280 8 (by decide +kernel)
private theorem c1288 : Span baseCheck 1288 1296 := byPage _ 1288 8 (by decide +kernel)
private theorem c1296 : Span baseCheck 1296 1304 := byPage _ 1296 8 (by decide +kernel)
private theorem c1304 : Span baseCheck 1304 1312 := byPage _ 1304 8 (by decide +kernel)
private theorem c1312 : Span baseCheck 1312 1320 := byPage _ 1312 8 (by decide +kernel)
private theorem c1320 : Span baseCheck 1320 1328 := byPage _ 1320 8 (by decide +kernel)
private theorem c1328 : Span baseCheck 1328 1336 := byPage _ 1328 8 (by decide +kernel)
private theorem c1336 : Span baseCheck 1336 1344 := byPage _ 1336 8 (by decide +kernel)
private theorem c1344 : Span baseCheck 1344 1352 := byPage _ 1344 8 (by decide +kernel)
private theorem c1352 : Span baseCheck 1352 1360 := byPage _ 1352 8 (by decide +kernel)
private theorem c1360 : Span baseCheck 1360 1368 := byPage _ 1360 8 (by decide +kernel)
private theorem c1368 : Span baseCheck 1368 1376 := byPage _ 1368 8 (by decide +kernel)
private theorem c1376 : Span baseCheck 1376 1384 := byPage _ 1376 8 (by decide +kernel)
private theorem c1384 : Span baseCheck 1384 1392 := byPage _ 1384 8 (by decide +kernel)
private theorem c1392 : Span baseCheck 1392 1400 := byPage _ 1392 8 (by decide +kernel)
private theorem c1400 : Span baseCheck 1400 1408 := byPage _ 1400 8 (by decide +kernel)
private theorem c1408 : Span baseCheck 1408 1416 := byPage _ 1408 8 (by decide +kernel)
private theorem c1416 : Span baseCheck 1416 1424 := byPage _ 1416 8 (by decide +kernel)
private theorem c1424 : Span baseCheck 1424 1432 := byPage _ 1424 8 (by decide +kernel)
private theorem c1432 : Span baseCheck 1432 1440 := byPage _ 1432 8 (by decide +kernel)
private theorem c1440 : Span baseCheck 1440 1448 := byPage _ 1440 8 (by decide +kernel)
private theorem c1448 : Span baseCheck 1448 1456 := byPage _ 1448 8 (by decide +kernel)
private theorem c1456 : Span baseCheck 1456 1464 := byPage _ 1456 8 (by decide +kernel)
private theorem c1464 : Span baseCheck 1464 1472 := byPage _ 1464 8 (by decide +kernel)
private theorem c1472 : Span baseCheck 1472 1480 := byPage _ 1472 8 (by decide +kernel)
private theorem c1480 : Span baseCheck 1480 1488 := byPage _ 1480 8 (by decide +kernel)
private theorem c1488 : Span baseCheck 1488 1496 := byPage _ 1488 8 (by decide +kernel)
private theorem c1496 : Span baseCheck 1496 1504 := byPage _ 1496 8 (by decide +kernel)
private theorem c1504 : Span baseCheck 1504 1512 := byPage _ 1504 8 (by decide +kernel)
private theorem c1512 : Span baseCheck 1512 1520 := byPage _ 1512 8 (by decide +kernel)
private theorem c1520 : Span baseCheck 1520 1528 := byPage _ 1520 8 (by decide +kernel)
private theorem c1528 : Span baseCheck 1528 1536 := byPage _ 1528 8 (by decide +kernel)
private theorem c1536 : Span baseCheck 1536 1544 := byPage _ 1536 8 (by decide +kernel)
private theorem c1544 : Span baseCheck 1544 1552 := byPage _ 1544 8 (by decide +kernel)
private theorem c1552 : Span baseCheck 1552 1560 := byPage _ 1552 8 (by decide +kernel)
private theorem c1560 : Span baseCheck 1560 1568 := byPage _ 1560 8 (by decide +kernel)
private theorem c1568 : Span baseCheck 1568 1576 := byPage _ 1568 8 (by decide +kernel)
private theorem c1576 : Span baseCheck 1576 1584 := byPage _ 1576 8 (by decide +kernel)
private theorem c1584 : Span baseCheck 1584 1592 := byPage _ 1584 8 (by decide +kernel)
private theorem c1592 : Span baseCheck 1592 1600 := byPage _ 1592 8 (by decide +kernel)
private theorem c1600 : Span baseCheck 1600 1608 := byPage _ 1600 8 (by decide +kernel)
private theorem c1608 : Span baseCheck 1608 1616 := byPage _ 1608 8 (by decide +kernel)
private theorem c1616 : Span baseCheck 1616 1624 := byPage _ 1616 8 (by decide +kernel)
private theorem c1624 : Span baseCheck 1624 1632 := byPage _ 1624 8 (by decide +kernel)
private theorem c1632 : Span baseCheck 1632 1640 := byPage _ 1632 8 (by decide +kernel)
private theorem c1640 : Span baseCheck 1640 1648 := byPage _ 1640 8 (by decide +kernel)
private theorem c1648 : Span baseCheck 1648 1656 := byPage _ 1648 8 (by decide +kernel)
private theorem c1656 : Span baseCheck 1656 1664 := byPage _ 1656 8 (by decide +kernel)
private theorem c1664 : Span baseCheck 1664 1672 := byPage _ 1664 8 (by decide +kernel)
theorem cAll : Span baseCheck 0 1672 := (splitPage 832 (splitPage 416 (splitPage 208 (splitPage 104 (splitPage 48 (splitPage 24 (splitPage 8 c0 (splitPage 16 c8 c16)) (splitPage 32 c24 (splitPage 40 c32 c40))) (splitPage 72 (splitPage 56 c48 (splitPage 64 c56 c64)) (splitPage 88 (splitPage 80 c72 c80) (splitPage 96 c88 c96)))) (splitPage 152 (splitPage 128 (splitPage 112 c104 (splitPage 120 c112 c120)) (splitPage 136 c128 (splitPage 144 c136 c144))) (splitPage 176 (splitPage 160 c152 (splitPage 168 c160 c168)) (splitPage 192 (splitPage 184 c176 c184) (splitPage 200 c192 c200))))) (splitPage 312 (splitPage 256 (splitPage 232 (splitPage 216 c208 (splitPage 224 c216 c224)) (splitPage 240 c232 (splitPage 248 c240 c248))) (splitPage 280 (splitPage 264 c256 (splitPage 272 c264 c272)) (splitPage 296 (splitPage 288 c280 c288) (splitPage 304 c296 c304)))) (splitPage 360 (splitPage 336 (splitPage 320 c312 (splitPage 328 c320 c328)) (splitPage 344 c336 (splitPage 352 c344 c352))) (splitPage 384 (splitPage 368 c360 (splitPage 376 c368 c376)) (splitPage 400 (splitPage 392 c384 c392) (splitPage 408 c400 c408)))))) (splitPage 624 (splitPage 520 (splitPage 464 (splitPage 440 (splitPage 424 c416 (splitPage 432 c424 c432)) (splitPage 448 c440 (splitPage 456 c448 c456))) (splitPage 488 (splitPage 472 c464 (splitPage 480 c472 c480)) (splitPage 504 (splitPage 496 c488 c496) (splitPage 512 c504 c512)))) (splitPage 568 (splitPage 544 (splitPage 528 c520 (splitPage 536 c528 c536)) (splitPage 552 c544 (splitPage 560 c552 c560))) (splitPage 592 (splitPage 576 c568 (splitPage 584 c576 c584)) (splitPage 608 (splitPage 600 c592 c600) (splitPage 616 c608 c616))))) (splitPage 728 (splitPage 672 (splitPage 648 (splitPage 632 c624 (splitPage 640 c632 c640)) (splitPage 656 c648 (splitPage 664 c656 c664))) (splitPage 696 (splitPage 680 c672 (splitPage 688 c680 c688)) (splitPage 712 (splitPage 704 c696 c704) (splitPage 720 c712 c720)))) (splitPage 776 (splitPage 752 (splitPage 736 c728 (splitPage 744 c736 c744)) (splitPage 760 c752 (splitPage 768 c760 c768))) (splitPage 800 (splitPage 784 c776 (splitPage 792 c784 c792)) (splitPage 816 (splitPage 808 c800 c808) (splitPage 824 c816 c824))))))) (splitPage 1248 (splitPage 1040 (splitPage 936 (splitPage 880 (splitPage 856 (splitPage 840 c832 (splitPage 848 c840 c848)) (splitPage 864 c856 (splitPage 872 c864 c872))) (splitPage 904 (splitPage 888 c880 (splitPage 896 c888 c896)) (splitPage 920 (splitPage 912 c904 c912) (splitPage 928 c920 c928)))) (splitPage 984 (splitPage 960 (splitPage 944 c936 (splitPage 952 c944 c952)) (splitPage 968 c960 (splitPage 976 c968 c976))) (splitPage 1008 (splitPage 992 c984 (splitPage 1000 c992 c1000)) (splitPage 1024 (splitPage 1016 c1008 c1016) (splitPage 1032 c1024 c1032))))) (splitPage 1144 (splitPage 1088 (splitPage 1064 (splitPage 1048 c1040 (splitPage 1056 c1048 c1056)) (splitPage 1072 c1064 (splitPage 1080 c1072 c1080))) (splitPage 1112 (splitPage 1096 c1088 (splitPage 1104 c1096 c1104)) (splitPage 1128 (splitPage 1120 c1112 c1120) (splitPage 1136 c1128 c1136)))) (splitPage 1192 (splitPage 1168 (splitPage 1152 c1144 (splitPage 1160 c1152 c1160)) (splitPage 1176 c1168 (splitPage 1184 c1176 c1184))) (splitPage 1216 (splitPage 1200 c1192 (splitPage 1208 c1200 c1208)) (splitPage 1232 (splitPage 1224 c1216 c1224) (splitPage 1240 c1232 c1240)))))) (splitPage 1456 (splitPage 1352 (splitPage 1296 (splitPage 1272 (splitPage 1256 c1248 (splitPage 1264 c1256 c1264)) (splitPage 1280 c1272 (splitPage 1288 c1280 c1288))) (splitPage 1320 (splitPage 1304 c1296 (splitPage 1312 c1304 c1312)) (splitPage 1336 (splitPage 1328 c1320 c1328) (splitPage 1344 c1336 c1344)))) (splitPage 1400 (splitPage 1376 (splitPage 1360 c1352 (splitPage 1368 c1360 c1368)) (splitPage 1384 c1376 (splitPage 1392 c1384 c1392))) (splitPage 1424 (splitPage 1408 c1400 (splitPage 1416 c1408 c1416)) (splitPage 1440 (splitPage 1432 c1424 c1432) (splitPage 1448 c1440 c1448))))) (splitPage 1560 (splitPage 1504 (splitPage 1480 (splitPage 1464 c1456 (splitPage 1472 c1464 c1472)) (splitPage 1488 c1480 (splitPage 1496 c1488 c1496))) (splitPage 1528 (splitPage 1512 c1504 (splitPage 1520 c1512 c1520)) (splitPage 1544 (splitPage 1536 c1528 c1536) (splitPage 1552 c1544 c1552)))) (splitPage 1616 (splitPage 1584 (splitPage 1568 c1560 (splitPage 1576 c1568 c1576)) (splitPage 1600 (splitPage 1592 c1584 c1592) (splitPage 1608 c1600 c1608))) (splitPage 1640 (splitPage 1624 c1616 (splitPage 1632 c1624 c1632)) (splitPage 1656 (splitPage 1648 c1640 c1648) (splitPage 1664 c1656 c1664))))))))
private theorem mult0 : ∀ q, mCheck 0 q=true := by decide +kernel
private theorem mult1 : ∀ q, mCheck 1 q=true := by decide +kernel
private theorem mult2 : ∀ q, mCheck 2 q=true := by decide +kernel
private theorem mult3 : ∀ q, mCheck 3 q=true := by decide +kernel
private theorem mult4 : ∀ q, mCheck 4 q=true := by decide +kernel
private theorem mult5 : ∀ q, mCheck 5 q=true := by decide +kernel
private theorem mult6 : ∀ q, mCheck 6 q=true := by decide +kernel
private theorem mult7 : ∀ q, mCheck 7 q=true := by decide +kernel
private theorem mult8 : ∀ q, mCheck 8 q=true := by decide +kernel
private theorem mult9 : ∀ q, mCheck 9 q=true := by decide +kernel
private theorem mult10 : ∀ q, mCheck 10 q=true := by decide +kernel
private theorem mult11 : ∀ q, mCheck 11 q=true := by decide +kernel
private theorem mult12 : ∀ q, mCheck 12 q=true := by decide +kernel
private theorem mult13 : ∀ q, mCheck 13 q=true := by decide +kernel
private theorem mult14 : ∀ q, mCheck 14 q=true := by decide +kernel
private theorem mult15 : ∀ q, mCheck 15 q=true := by decide +kernel
private theorem mult16 : ∀ q, mCheck 16 q=true := by decide +kernel
private theorem mult17 : ∀ q, mCheck 17 q=true := by decide +kernel
private theorem mult18 : ∀ q, mCheck 18 q=true := by decide +kernel
private theorem mult19 : ∀ q, mCheck 19 q=true := by decide +kernel
private theorem mult20 : ∀ q, mCheck 20 q=true := by decide +kernel
private theorem mult21 : ∀ q, mCheck 21 q=true := by decide +kernel
private theorem mult22 : ∀ q, mCheck 22 q=true := by decide +kernel
private theorem mult23 : ∀ q, mCheck 23 q=true := by decide +kernel
theorem multAll (p q : Fin 24) : mCheck p q=true := by
  match p with
  | 0 => exact mult0 q
  | 1 => exact mult1 q
  | 2 => exact mult2 q
  | 3 => exact mult3 q
  | 4 => exact mult4 q
  | 5 => exact mult5 q
  | 6 => exact mult6 q
  | 7 => exact mult7 q
  | 8 => exact mult8 q
  | 9 => exact mult9 q
  | 10 => exact mult10 q
  | 11 => exact mult11 q
  | 12 => exact mult12 q
  | 13 => exact mult13 q
  | 14 => exact mult14 q
  | 15 => exact mult15 q
  | 16 => exact mult16 q
  | 17 => exact mult17 q
  | 18 => exact mult18 q
  | 19 => exact mult19 q
  | 20 => exact mult20 q
  | 21 => exact mult21 q
  | 22 => exact mult22 q
  | 23 => exact mult23 q
  | ⟨i+24,h⟩ => omega
theorem orientId (h : Fin 4) : orient 0 h=h := by
  match h with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
theorem indexId (h : Fin 27) : index 0 h=h := by
  match h with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | 16 => decide +kernel
  | 17 => decide +kernel
  | 18 => decide +kernel
  | 19 => decide +kernel
  | 20 => decide +kernel
  | 21 => decide +kernel
  | 22 => decide +kernel
  | 23 => decide +kernel
  | 24 => decide +kernel
  | 25 => decide +kernel
  | 26 => decide +kernel
  | ⟨i+27,h⟩ => omega


end ErdosGyarfas.Round7Proof.WidthFour.Orientation
