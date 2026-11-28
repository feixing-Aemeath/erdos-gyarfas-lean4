import ErdosGyarfas.Round7TW4AttachmentCover

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open Clash

private theorem checked0 : Clash.Span carrierCheck 0 6 := Clash.byPage _ 0 6 (by decide +kernel)

private theorem checked6 : Clash.Span carrierCheck 6 12 := Clash.byPage _ 6 6 (by decide +kernel)

private theorem checked12 : Clash.Span carrierCheck 12 18 := Clash.byPage _ 12 6 (by decide +kernel)

private theorem checked18 : Clash.Span carrierCheck 18 24 := Clash.byPage _ 18 6 (by decide +kernel)

private theorem checked24 : Clash.Span carrierCheck 24 30 := Clash.byPage _ 24 6 (by decide +kernel)

private theorem checked30 : Clash.Span carrierCheck 30 36 := Clash.byPage _ 30 6 (by decide +kernel)

private theorem checked36 : Clash.Span carrierCheck 36 42 := Clash.byPage _ 36 6 (by decide +kernel)

private theorem checked42 : Clash.Span carrierCheck 42 48 := Clash.byPage _ 42 6 (by decide +kernel)

private theorem checked48 : Clash.Span carrierCheck 48 54 := Clash.byPage _ 48 6 (by decide +kernel)

private theorem checked54 : Clash.Span carrierCheck 54 60 := Clash.byPage _ 54 6 (by decide +kernel)

private theorem checked60 : Clash.Span carrierCheck 60 66 := Clash.byPage _ 60 6 (by decide +kernel)

private theorem checked66 : Clash.Span carrierCheck 66 72 := Clash.byPage _ 66 6 (by decide +kernel)

private theorem checked72 : Clash.Span carrierCheck 72 78 := Clash.byPage _ 72 6 (by decide +kernel)

private theorem checked78 : Clash.Span carrierCheck 78 84 := Clash.byPage _ 78 6 (by decide +kernel)

private theorem checked84 : Clash.Span carrierCheck 84 90 := Clash.byPage _ 84 6 (by decide +kernel)

private theorem checked90 : Clash.Span carrierCheck 90 96 := Clash.byPage _ 90 6 (by decide +kernel)

private theorem checked96 : Clash.Span carrierCheck 96 102 := Clash.byPage _ 96 6 (by decide +kernel)

private theorem checked102 : Clash.Span carrierCheck 102 108 := Clash.byPage _ 102 6 (by decide +kernel)

private theorem checked108 : Clash.Span carrierCheck 108 114 := Clash.byPage _ 108 6 (by decide +kernel)

private theorem checked114 : Clash.Span carrierCheck 114 120 := Clash.byPage _ 114 6 (by decide +kernel)

private theorem checked120 : Clash.Span carrierCheck 120 126 := Clash.byPage _ 120 6 (by decide +kernel)

private theorem checked126 : Clash.Span carrierCheck 126 132 := Clash.byPage _ 126 6 (by decide +kernel)

private theorem checked132 : Clash.Span carrierCheck 132 138 := Clash.byPage _ 132 6 (by decide +kernel)

private theorem checked138 : Clash.Span carrierCheck 138 144 := Clash.byPage _ 138 6 (by decide +kernel)

private theorem checked144 : Clash.Span carrierCheck 144 150 := Clash.byPage _ 144 6 (by decide +kernel)

private theorem checked150 : Clash.Span carrierCheck 150 156 := Clash.byPage _ 150 6 (by decide +kernel)

private theorem checked156 : Clash.Span carrierCheck 156 162 := Clash.byPage _ 156 6 (by decide +kernel)

private theorem checked162 : Clash.Span carrierCheck 162 168 := Clash.byPage _ 162 6 (by decide +kernel)

private theorem checked168 : Clash.Span carrierCheck 168 174 := Clash.byPage _ 168 6 (by decide +kernel)

private theorem checked174 : Clash.Span carrierCheck 174 180 := Clash.byPage _ 174 6 (by decide +kernel)

private theorem checked180 : Clash.Span carrierCheck 180 186 := Clash.byPage _ 180 6 (by decide +kernel)

private theorem checked186 : Clash.Span carrierCheck 186 192 := Clash.byPage _ 186 6 (by decide +kernel)

private theorem checked192 : Clash.Span carrierCheck 192 198 := Clash.byPage _ 192 6 (by decide +kernel)

private theorem checked198 : Clash.Span carrierCheck 198 204 := Clash.byPage _ 198 6 (by decide +kernel)

private theorem checked204 : Clash.Span carrierCheck 204 210 := Clash.byPage _ 204 6 (by decide +kernel)

private theorem checked210 : Clash.Span carrierCheck 210 216 := Clash.byPage _ 210 6 (by decide +kernel)

private theorem checked216 : Clash.Span carrierCheck 216 222 := Clash.byPage _ 216 6 (by decide +kernel)

private theorem checked222 : Clash.Span carrierCheck 222 228 := Clash.byPage _ 222 6 (by decide +kernel)

private theorem checked228 : Clash.Span carrierCheck 228 234 := Clash.byPage _ 228 6 (by decide +kernel)

private theorem checked234 : Clash.Span carrierCheck 234 240 := Clash.byPage _ 234 6 (by decide +kernel)

private theorem checked240 : Clash.Span carrierCheck 240 246 := Clash.byPage _ 240 6 (by decide +kernel)

private theorem checked246 : Clash.Span carrierCheck 246 252 := Clash.byPage _ 246 6 (by decide +kernel)

private theorem checked252 : Clash.Span carrierCheck 252 258 := Clash.byPage _ 252 6 (by decide +kernel)

private theorem checked258 : Clash.Span carrierCheck 258 264 := Clash.byPage _ 258 6 (by decide +kernel)

private theorem checked264 : Clash.Span carrierCheck 264 270 := Clash.byPage _ 264 6 (by decide +kernel)

private theorem checked270 : Clash.Span carrierCheck 270 276 := Clash.byPage _ 270 6 (by decide +kernel)

private theorem checked276 : Clash.Span carrierCheck 276 282 := Clash.byPage _ 276 6 (by decide +kernel)

private theorem checked282 : Clash.Span carrierCheck 282 288 := Clash.byPage _ 282 6 (by decide +kernel)

private theorem checked288 : Clash.Span carrierCheck 288 294 := Clash.byPage _ 288 6 (by decide +kernel)

private theorem checked294 : Clash.Span carrierCheck 294 300 := Clash.byPage _ 294 6 (by decide +kernel)

private theorem checked300 : Clash.Span carrierCheck 300 306 := Clash.byPage _ 300 6 (by decide +kernel)

private theorem checked306 : Clash.Span carrierCheck 306 312 := Clash.byPage _ 306 6 (by decide +kernel)

private theorem checked312 : Clash.Span carrierCheck 312 318 := Clash.byPage _ 312 6 (by decide +kernel)

private theorem checked318 : Clash.Span carrierCheck 318 324 := Clash.byPage _ 318 6 (by decide +kernel)

private theorem checked324 : Clash.Span carrierCheck 324 330 := Clash.byPage _ 324 6 (by decide +kernel)

private theorem checked330 : Clash.Span carrierCheck 330 336 := Clash.byPage _ 330 6 (by decide +kernel)

private theorem checked336 : Clash.Span carrierCheck 336 342 := Clash.byPage _ 336 6 (by decide +kernel)

private theorem checked342 : Clash.Span carrierCheck 342 348 := Clash.byPage _ 342 6 (by decide +kernel)

private theorem checked348 : Clash.Span carrierCheck 348 354 := Clash.byPage _ 348 6 (by decide +kernel)

private theorem checked354 : Clash.Span carrierCheck 354 360 := Clash.byPage _ 354 6 (by decide +kernel)

private theorem checked360 : Clash.Span carrierCheck 360 366 := Clash.byPage _ 360 6 (by decide +kernel)

private theorem checked366 : Clash.Span carrierCheck 366 372 := Clash.byPage _ 366 6 (by decide +kernel)

private theorem checked372 : Clash.Span carrierCheck 372 378 := Clash.byPage _ 372 6 (by decide +kernel)

private theorem checked378 : Clash.Span carrierCheck 378 384 := Clash.byPage _ 378 6 (by decide +kernel)

private theorem checked384 : Clash.Span carrierCheck 384 390 := Clash.byPage _ 384 6 (by decide +kernel)

private theorem checked390 : Clash.Span carrierCheck 390 396 := Clash.byPage _ 390 6 (by decide +kernel)

private theorem checked396 : Clash.Span carrierCheck 396 402 := Clash.byPage _ 396 6 (by decide +kernel)

private theorem checked402 : Clash.Span carrierCheck 402 408 := Clash.byPage _ 402 6 (by decide +kernel)

private theorem checked408 : Clash.Span carrierCheck 408 414 := Clash.byPage _ 408 6 (by decide +kernel)

private theorem checked414 : Clash.Span carrierCheck 414 420 := Clash.byPage _ 414 6 (by decide +kernel)

private theorem checked420 : Clash.Span carrierCheck 420 426 := Clash.byPage _ 420 6 (by decide +kernel)

private theorem checked426 : Clash.Span carrierCheck 426 432 := Clash.byPage _ 426 6 (by decide +kernel)

private theorem checked432 : Clash.Span carrierCheck 432 438 := Clash.byPage _ 432 6 (by decide +kernel)

private theorem checked438 : Clash.Span carrierCheck 438 444 := Clash.byPage _ 438 6 (by decide +kernel)

private theorem checked444 : Clash.Span carrierCheck 444 450 := Clash.byPage _ 444 6 (by decide +kernel)

private theorem checked450 : Clash.Span carrierCheck 450 456 := Clash.byPage _ 450 6 (by decide +kernel)

private theorem checked456 : Clash.Span carrierCheck 456 462 := Clash.byPage _ 456 6 (by decide +kernel)

private theorem checked462 : Clash.Span carrierCheck 462 468 := Clash.byPage _ 462 6 (by decide +kernel)

private theorem checked468 : Clash.Span carrierCheck 468 474 := Clash.byPage _ 468 6 (by decide +kernel)

private theorem checked474 : Clash.Span carrierCheck 474 480 := Clash.byPage _ 474 6 (by decide +kernel)

private theorem checked480 : Clash.Span carrierCheck 480 486 := Clash.byPage _ 480 6 (by decide +kernel)

private theorem checked486 : Clash.Span carrierCheck 486 492 := Clash.byPage _ 486 6 (by decide +kernel)

private theorem checked492 : Clash.Span carrierCheck 492 498 := Clash.byPage _ 492 6 (by decide +kernel)

private theorem checked498 : Clash.Span carrierCheck 498 504 := Clash.byPage _ 498 6 (by decide +kernel)

private theorem checked504 : Clash.Span carrierCheck 504 510 := Clash.byPage _ 504 6 (by decide +kernel)

private theorem checked510 : Clash.Span carrierCheck 510 516 := Clash.byPage _ 510 6 (by decide +kernel)

private theorem checked516 : Clash.Span carrierCheck 516 522 := Clash.byPage _ 516 6 (by decide +kernel)

private theorem checked522 : Clash.Span carrierCheck 522 528 := Clash.byPage _ 522 6 (by decide +kernel)

private theorem checked528 : Clash.Span carrierCheck 528 534 := Clash.byPage _ 528 6 (by decide +kernel)

private theorem checked534 : Clash.Span carrierCheck 534 540 := Clash.byPage _ 534 6 (by decide +kernel)

private theorem checked540 : Clash.Span carrierCheck 540 546 := Clash.byPage _ 540 6 (by decide +kernel)

private theorem checked546 : Clash.Span carrierCheck 546 552 := Clash.byPage _ 546 6 (by decide +kernel)

private theorem checked552 : Clash.Span carrierCheck 552 558 := Clash.byPage _ 552 6 (by decide +kernel)

private theorem checked558 : Clash.Span carrierCheck 558 564 := Clash.byPage _ 558 6 (by decide +kernel)

private theorem checked564 : Clash.Span carrierCheck 564 570 := Clash.byPage _ 564 6 (by decide +kernel)

private theorem checked570 : Clash.Span carrierCheck 570 576 := Clash.byPage _ 570 6 (by decide +kernel)

private theorem checked576 : Clash.Span carrierCheck 576 582 := Clash.byPage _ 576 6 (by decide +kernel)

private theorem checked582 : Clash.Span carrierCheck 582 588 := Clash.byPage _ 582 6 (by decide +kernel)

private theorem checked588 : Clash.Span carrierCheck 588 594 := Clash.byPage _ 588 6 (by decide +kernel)

private theorem checked594 : Clash.Span carrierCheck 594 600 := Clash.byPage _ 594 6 (by decide +kernel)

private theorem checked600 : Clash.Span carrierCheck 600 606 := Clash.byPage _ 600 6 (by decide +kernel)

private theorem checked606 : Clash.Span carrierCheck 606 612 := Clash.byPage _ 606 6 (by decide +kernel)

private theorem checked612 : Clash.Span carrierCheck 612 618 := Clash.byPage _ 612 6 (by decide +kernel)

private theorem checked618 : Clash.Span carrierCheck 618 624 := Clash.byPage _ 618 6 (by decide +kernel)

private theorem checked624 : Clash.Span carrierCheck 624 630 := Clash.byPage _ 624 6 (by decide +kernel)

private theorem checked630 : Clash.Span carrierCheck 630 636 := Clash.byPage _ 630 6 (by decide +kernel)

private theorem checked636 : Clash.Span carrierCheck 636 642 := Clash.byPage _ 636 6 (by decide +kernel)

private theorem checked642 : Clash.Span carrierCheck 642 648 := Clash.byPage _ 642 6 (by decide +kernel)

private theorem checked648 : Clash.Span carrierCheck 648 654 := Clash.byPage _ 648 6 (by decide +kernel)

private theorem checked654 : Clash.Span carrierCheck 654 660 := Clash.byPage _ 654 6 (by decide +kernel)

private theorem checked660 : Clash.Span carrierCheck 660 666 := Clash.byPage _ 660 6 (by decide +kernel)

private theorem checked666 : Clash.Span carrierCheck 666 672 := Clash.byPage _ 666 6 (by decide +kernel)

private theorem checked672 : Clash.Span carrierCheck 672 678 := Clash.byPage _ 672 6 (by decide +kernel)

private theorem checked678 : Clash.Span carrierCheck 678 684 := Clash.byPage _ 678 6 (by decide +kernel)

private theorem checked684 : Clash.Span carrierCheck 684 690 := Clash.byPage _ 684 6 (by decide +kernel)

private theorem checked690 : Clash.Span carrierCheck 690 696 := Clash.byPage _ 690 6 (by decide +kernel)

private theorem checked696 : Clash.Span carrierCheck 696 702 := Clash.byPage _ 696 6 (by decide +kernel)

private theorem checked702 : Clash.Span carrierCheck 702 708 := Clash.byPage _ 702 6 (by decide +kernel)

private theorem checked708 : Clash.Span carrierCheck 708 714 := Clash.byPage _ 708 6 (by decide +kernel)

private theorem checked714 : Clash.Span carrierCheck 714 720 := Clash.byPage _ 714 6 (by decide +kernel)

private theorem checked720 : Clash.Span carrierCheck 720 726 := Clash.byPage _ 720 6 (by decide +kernel)

private theorem checked726 : Clash.Span carrierCheck 726 732 := Clash.byPage _ 726 6 (by decide +kernel)

private theorem checked732 : Clash.Span carrierCheck 732 738 := Clash.byPage _ 732 6 (by decide +kernel)

private theorem checked738 : Clash.Span carrierCheck 738 744 := Clash.byPage _ 738 6 (by decide +kernel)

private theorem checked744 : Clash.Span carrierCheck 744 750 := Clash.byPage _ 744 6 (by decide +kernel)

private theorem checked750 : Clash.Span carrierCheck 750 756 := Clash.byPage _ 750 6 (by decide +kernel)

private theorem checked756 : Clash.Span carrierCheck 756 762 := Clash.byPage _ 756 6 (by decide +kernel)

private theorem checked762 : Clash.Span carrierCheck 762 768 := Clash.byPage _ 762 6 (by decide +kernel)

private theorem checked768 : Clash.Span carrierCheck 768 774 := Clash.byPage _ 768 6 (by decide +kernel)

private theorem checked774 : Clash.Span carrierCheck 774 780 := Clash.byPage _ 774 6 (by decide +kernel)

private theorem checked780 : Clash.Span carrierCheck 780 786 := Clash.byPage _ 780 6 (by decide +kernel)

private theorem checked786 : Clash.Span carrierCheck 786 792 := Clash.byPage _ 786 6 (by decide +kernel)

private theorem checked792 : Clash.Span carrierCheck 792 798 := Clash.byPage _ 792 6 (by decide +kernel)

private theorem checked798 : Clash.Span carrierCheck 798 804 := Clash.byPage _ 798 6 (by decide +kernel)

private theorem checked804 : Clash.Span carrierCheck 804 810 := Clash.byPage _ 804 6 (by decide +kernel)

private theorem checked810 : Clash.Span carrierCheck 810 816 := Clash.byPage _ 810 6 (by decide +kernel)

private theorem checked816 : Clash.Span carrierCheck 816 822 := Clash.byPage _ 816 6 (by decide +kernel)

private theorem checked822 : Clash.Span carrierCheck 822 828 := Clash.byPage _ 822 6 (by decide +kernel)

private theorem checked828 : Clash.Span carrierCheck 828 834 := Clash.byPage _ 828 6 (by decide +kernel)

private theorem checked834 : Clash.Span carrierCheck 834 840 := Clash.byPage _ 834 6 (by decide +kernel)

private theorem checked840 : Clash.Span carrierCheck 840 846 := Clash.byPage _ 840 6 (by decide +kernel)

private theorem checked846 : Clash.Span carrierCheck 846 852 := Clash.byPage _ 846 6 (by decide +kernel)

private theorem checked852 : Clash.Span carrierCheck 852 858 := Clash.byPage _ 852 6 (by decide +kernel)

private theorem checked858 : Clash.Span carrierCheck 858 864 := Clash.byPage _ 858 6 (by decide +kernel)

private theorem checked864 : Clash.Span carrierCheck 864 870 := Clash.byPage _ 864 6 (by decide +kernel)

private theorem checked870 : Clash.Span carrierCheck 870 876 := Clash.byPage _ 870 6 (by decide +kernel)

private theorem checked876 : Clash.Span carrierCheck 876 882 := Clash.byPage _ 876 6 (by decide +kernel)

private theorem checked882 : Clash.Span carrierCheck 882 888 := Clash.byPage _ 882 6 (by decide +kernel)

private theorem checked888 : Clash.Span carrierCheck 888 894 := Clash.byPage _ 888 6 (by decide +kernel)

private theorem checked894 : Clash.Span carrierCheck 894 900 := Clash.byPage _ 894 6 (by decide +kernel)

private theorem checked900 : Clash.Span carrierCheck 900 906 := Clash.byPage _ 900 6 (by decide +kernel)

private theorem checked906 : Clash.Span carrierCheck 906 912 := Clash.byPage _ 906 6 (by decide +kernel)

private theorem checked912 : Clash.Span carrierCheck 912 918 := Clash.byPage _ 912 6 (by decide +kernel)

private theorem checked918 : Clash.Span carrierCheck 918 924 := Clash.byPage _ 918 6 (by decide +kernel)

private theorem checked924 : Clash.Span carrierCheck 924 930 := Clash.byPage _ 924 6 (by decide +kernel)

private theorem checked930 : Clash.Span carrierCheck 930 936 := Clash.byPage _ 930 6 (by decide +kernel)

private theorem checked936 : Clash.Span carrierCheck 936 942 := Clash.byPage _ 936 6 (by decide +kernel)

private theorem checked942 : Clash.Span carrierCheck 942 948 := Clash.byPage _ 942 6 (by decide +kernel)

private theorem checked948 : Clash.Span carrierCheck 948 954 := Clash.byPage _ 948 6 (by decide +kernel)

private theorem checked954 : Clash.Span carrierCheck 954 960 := Clash.byPage _ 954 6 (by decide +kernel)

private theorem checked960 : Clash.Span carrierCheck 960 966 := Clash.byPage _ 960 6 (by decide +kernel)

private theorem checked966 : Clash.Span carrierCheck 966 972 := Clash.byPage _ 966 6 (by decide +kernel)

private theorem checked972 : Clash.Span carrierCheck 972 978 := Clash.byPage _ 972 6 (by decide +kernel)

private theorem checked978 : Clash.Span carrierCheck 978 984 := Clash.byPage _ 978 6 (by decide +kernel)

private theorem checked984 : Clash.Span carrierCheck 984 990 := Clash.byPage _ 984 6 (by decide +kernel)

private theorem checked990 : Clash.Span carrierCheck 990 996 := Clash.byPage _ 990 6 (by decide +kernel)

private theorem checked996 : Clash.Span carrierCheck 996 1002 := Clash.byPage _ 996 6 (by decide +kernel)

private theorem checked1002 : Clash.Span carrierCheck 1002 1008 := Clash.byPage _ 1002 6 (by decide +kernel)

private theorem checked1008 : Clash.Span carrierCheck 1008 1014 := Clash.byPage _ 1008 6 (by decide +kernel)

private theorem checked1014 : Clash.Span carrierCheck 1014 1020 := Clash.byPage _ 1014 6 (by decide +kernel)

private theorem checked1020 : Clash.Span carrierCheck 1020 1026 := Clash.byPage _ 1020 6 (by decide +kernel)

private theorem checked1026 : Clash.Span carrierCheck 1026 1032 := Clash.byPage _ 1026 6 (by decide +kernel)

private theorem checked1032 : Clash.Span carrierCheck 1032 1038 := Clash.byPage _ 1032 6 (by decide +kernel)

private theorem checked1038 : Clash.Span carrierCheck 1038 1044 := Clash.byPage _ 1038 6 (by decide +kernel)

private theorem checked1044 : Clash.Span carrierCheck 1044 1050 := Clash.byPage _ 1044 6 (by decide +kernel)

private theorem checked1050 : Clash.Span carrierCheck 1050 1056 := Clash.byPage _ 1050 6 (by decide +kernel)

private theorem checked1056 : Clash.Span carrierCheck 1056 1062 := Clash.byPage _ 1056 6 (by decide +kernel)

private theorem checked1062 : Clash.Span carrierCheck 1062 1068 := Clash.byPage _ 1062 6 (by decide +kernel)

private theorem checked1068 : Clash.Span carrierCheck 1068 1074 := Clash.byPage _ 1068 6 (by decide +kernel)

private theorem checked1074 : Clash.Span carrierCheck 1074 1080 := Clash.byPage _ 1074 6 (by decide +kernel)

private theorem checked1080 : Clash.Span carrierCheck 1080 1086 := Clash.byPage _ 1080 6 (by decide +kernel)

private theorem checked1086 : Clash.Span carrierCheck 1086 1092 := Clash.byPage _ 1086 6 (by decide +kernel)

private theorem checked1092 : Clash.Span carrierCheck 1092 1098 := Clash.byPage _ 1092 6 (by decide +kernel)

private theorem checked1098 : Clash.Span carrierCheck 1098 1104 := Clash.byPage _ 1098 6 (by decide +kernel)

private theorem checked1104 : Clash.Span carrierCheck 1104 1110 := Clash.byPage _ 1104 6 (by decide +kernel)

private theorem checked1110 : Clash.Span carrierCheck 1110 1116 := Clash.byPage _ 1110 6 (by decide +kernel)

private theorem checked1116 : Clash.Span carrierCheck 1116 1122 := Clash.byPage _ 1116 6 (by decide +kernel)

private theorem checked1122 : Clash.Span carrierCheck 1122 1128 := Clash.byPage _ 1122 6 (by decide +kernel)

private theorem checked1128 : Clash.Span carrierCheck 1128 1134 := Clash.byPage _ 1128 6 (by decide +kernel)

private theorem checked1134 : Clash.Span carrierCheck 1134 1140 := Clash.byPage _ 1134 6 (by decide +kernel)

private theorem checked1140 : Clash.Span carrierCheck 1140 1146 := Clash.byPage _ 1140 6 (by decide +kernel)

private theorem checked1146 : Clash.Span carrierCheck 1146 1152 := Clash.byPage _ 1146 6 (by decide +kernel)

private theorem checked1152 : Clash.Span carrierCheck 1152 1158 := Clash.byPage _ 1152 6 (by decide +kernel)

private theorem checked1158 : Clash.Span carrierCheck 1158 1164 := Clash.byPage _ 1158 6 (by decide +kernel)

private theorem checked1164 : Clash.Span carrierCheck 1164 1170 := Clash.byPage _ 1164 6 (by decide +kernel)

private theorem checked1170 : Clash.Span carrierCheck 1170 1176 := Clash.byPage _ 1170 6 (by decide +kernel)

private theorem checked1176 : Clash.Span carrierCheck 1176 1182 := Clash.byPage _ 1176 6 (by decide +kernel)

private theorem checked1182 : Clash.Span carrierCheck 1182 1188 := Clash.byPage _ 1182 6 (by decide +kernel)

private theorem checked1188 : Clash.Span carrierCheck 1188 1194 := Clash.byPage _ 1188 6 (by decide +kernel)

private theorem checked1194 : Clash.Span carrierCheck 1194 1200 := Clash.byPage _ 1194 6 (by decide +kernel)

private theorem checked1200 : Clash.Span carrierCheck 1200 1206 := Clash.byPage _ 1200 6 (by decide +kernel)

private theorem checked1206 : Clash.Span carrierCheck 1206 1212 := Clash.byPage _ 1206 6 (by decide +kernel)

private theorem checked1212 : Clash.Span carrierCheck 1212 1218 := Clash.byPage _ 1212 6 (by decide +kernel)

private theorem checked1218 : Clash.Span carrierCheck 1218 1224 := Clash.byPage _ 1218 6 (by decide +kernel)

private theorem checked1224 : Clash.Span carrierCheck 1224 1230 := Clash.byPage _ 1224 6 (by decide +kernel)

private theorem checked1230 : Clash.Span carrierCheck 1230 1236 := Clash.byPage _ 1230 6 (by decide +kernel)

private theorem checked1236 : Clash.Span carrierCheck 1236 1242 := Clash.byPage _ 1236 6 (by decide +kernel)

private theorem checked1242 : Clash.Span carrierCheck 1242 1248 := Clash.byPage _ 1242 6 (by decide +kernel)

private theorem checked1248 : Clash.Span carrierCheck 1248 1254 := Clash.byPage _ 1248 6 (by decide +kernel)

private theorem checked1254 : Clash.Span carrierCheck 1254 1260 := Clash.byPage _ 1254 6 (by decide +kernel)

private theorem checked1260 : Clash.Span carrierCheck 1260 1266 := Clash.byPage _ 1260 6 (by decide +kernel)

private theorem checked1266 : Clash.Span carrierCheck 1266 1272 := Clash.byPage _ 1266 6 (by decide +kernel)

private theorem checked1272 : Clash.Span carrierCheck 1272 1278 := Clash.byPage _ 1272 6 (by decide +kernel)

private theorem checked1278 : Clash.Span carrierCheck 1278 1284 := Clash.byPage _ 1278 6 (by decide +kernel)

private theorem checked1284 : Clash.Span carrierCheck 1284 1290 := Clash.byPage _ 1284 6 (by decide +kernel)

private theorem checked1290 : Clash.Span carrierCheck 1290 1296 := Clash.byPage _ 1290 6 (by decide +kernel)

private theorem checked1296 : Clash.Span carrierCheck 1296 1302 := Clash.byPage _ 1296 6 (by decide +kernel)

private theorem checked1302 : Clash.Span carrierCheck 1302 1308 := Clash.byPage _ 1302 6 (by decide +kernel)

private theorem checked1308 : Clash.Span carrierCheck 1308 1314 := Clash.byPage _ 1308 6 (by decide +kernel)

private theorem checked1314 : Clash.Span carrierCheck 1314 1320 := Clash.byPage _ 1314 6 (by decide +kernel)

private theorem checked1320 : Clash.Span carrierCheck 1320 1326 := Clash.byPage _ 1320 6 (by decide +kernel)

private theorem checked1326 : Clash.Span carrierCheck 1326 1332 := Clash.byPage _ 1326 6 (by decide +kernel)

private theorem checked1332 : Clash.Span carrierCheck 1332 1338 := Clash.byPage _ 1332 6 (by decide +kernel)

private theorem checked1338 : Clash.Span carrierCheck 1338 1344 := Clash.byPage _ 1338 6 (by decide +kernel)

private theorem checked1344 : Clash.Span carrierCheck 1344 1350 := Clash.byPage _ 1344 6 (by decide +kernel)

private theorem checked1350 : Clash.Span carrierCheck 1350 1356 := Clash.byPage _ 1350 6 (by decide +kernel)

private theorem checked1356 : Clash.Span carrierCheck 1356 1362 := Clash.byPage _ 1356 6 (by decide +kernel)

private theorem checked1362 : Clash.Span carrierCheck 1362 1368 := Clash.byPage _ 1362 6 (by decide +kernel)

private theorem checked1368 : Clash.Span carrierCheck 1368 1374 := Clash.byPage _ 1368 6 (by decide +kernel)

private theorem checked1374 : Clash.Span carrierCheck 1374 1380 := Clash.byPage _ 1374 6 (by decide +kernel)

private theorem checked1380 : Clash.Span carrierCheck 1380 1386 := Clash.byPage _ 1380 6 (by decide +kernel)

private theorem checked1386 : Clash.Span carrierCheck 1386 1392 := Clash.byPage _ 1386 6 (by decide +kernel)

private theorem checked1392 : Clash.Span carrierCheck 1392 1398 := Clash.byPage _ 1392 6 (by decide +kernel)

private theorem checked1398 : Clash.Span carrierCheck 1398 1404 := Clash.byPage _ 1398 6 (by decide +kernel)

private theorem checked1404 : Clash.Span carrierCheck 1404 1410 := Clash.byPage _ 1404 6 (by decide +kernel)

private theorem checked1410 : Clash.Span carrierCheck 1410 1416 := Clash.byPage _ 1410 6 (by decide +kernel)

private theorem checked1416 : Clash.Span carrierCheck 1416 1422 := Clash.byPage _ 1416 6 (by decide +kernel)

private theorem checked1422 : Clash.Span carrierCheck 1422 1428 := Clash.byPage _ 1422 6 (by decide +kernel)

private theorem checked1428 : Clash.Span carrierCheck 1428 1434 := Clash.byPage _ 1428 6 (by decide +kernel)

private theorem checked1434 : Clash.Span carrierCheck 1434 1440 := Clash.byPage _ 1434 6 (by decide +kernel)

private theorem checked1440 : Clash.Span carrierCheck 1440 1446 := Clash.byPage _ 1440 6 (by decide +kernel)

private theorem checked1446 : Clash.Span carrierCheck 1446 1452 := Clash.byPage _ 1446 6 (by decide +kernel)

private theorem checked1452 : Clash.Span carrierCheck 1452 1458 := Clash.byPage _ 1452 6 (by decide +kernel)

private theorem checked1458 : Clash.Span carrierCheck 1458 1464 := Clash.byPage _ 1458 6 (by decide +kernel)

private theorem checked1464 : Clash.Span carrierCheck 1464 1470 := Clash.byPage _ 1464 6 (by decide +kernel)

private theorem checked1470 : Clash.Span carrierCheck 1470 1476 := Clash.byPage _ 1470 6 (by decide +kernel)

private theorem checked1476 : Clash.Span carrierCheck 1476 1482 := Clash.byPage _ 1476 6 (by decide +kernel)

private theorem checked1482 : Clash.Span carrierCheck 1482 1488 := Clash.byPage _ 1482 6 (by decide +kernel)

private theorem checked1488 : Clash.Span carrierCheck 1488 1494 := Clash.byPage _ 1488 6 (by decide +kernel)

private theorem checked1494 : Clash.Span carrierCheck 1494 1500 := Clash.byPage _ 1494 6 (by decide +kernel)

private theorem checked1500 : Clash.Span carrierCheck 1500 1506 := Clash.byPage _ 1500 6 (by decide +kernel)

private theorem checked1506 : Clash.Span carrierCheck 1506 1512 := Clash.byPage _ 1506 6 (by decide +kernel)

private theorem checked1512 : Clash.Span carrierCheck 1512 1518 := Clash.byPage _ 1512 6 (by decide +kernel)

private theorem checked1518 : Clash.Span carrierCheck 1518 1524 := Clash.byPage _ 1518 6 (by decide +kernel)

private theorem checked1524 : Clash.Span carrierCheck 1524 1530 := Clash.byPage _ 1524 6 (by decide +kernel)

private theorem checked1530 : Clash.Span carrierCheck 1530 1536 := Clash.byPage _ 1530 6 (by decide +kernel)

theorem carrierCheckFrom0 : Clash.Span carrierCheck 0 1536 :=
  (Clash.splitPage 768 (Clash.splitPage 384 (Clash.splitPage 192 (Clash.splitPage 96 (Clash.splitPage 48 (Clash.splitPage 24 (Clash.splitPage 12 (Clash.splitPage 6 checked0 checked6) (Clash.splitPage 18 checked12 checked18)) (Clash.splitPage 36 (Clash.splitPage 30 checked24 checked30) (Clash.splitPage 42 checked36 checked42))) (Clash.splitPage 72 (Clash.splitPage 60 (Clash.splitPage 54 checked48 checked54) (Clash.splitPage 66 checked60 checked66)) (Clash.splitPage 84 (Clash.splitPage 78 checked72 checked78) (Clash.splitPage 90 checked84 checked90)))) (Clash.splitPage 144 (Clash.splitPage 120 (Clash.splitPage 108 (Clash.splitPage 102 checked96 checked102) (Clash.splitPage 114 checked108 checked114)) (Clash.splitPage 132 (Clash.splitPage 126 checked120 checked126) (Clash.splitPage 138 checked132 checked138))) (Clash.splitPage 168 (Clash.splitPage 156 (Clash.splitPage 150 checked144 checked150) (Clash.splitPage 162 checked156 checked162)) (Clash.splitPage 180 (Clash.splitPage 174 checked168 checked174) (Clash.splitPage 186 checked180 checked186))))) (Clash.splitPage 288 (Clash.splitPage 240 (Clash.splitPage 216 (Clash.splitPage 204 (Clash.splitPage 198 checked192 checked198) (Clash.splitPage 210 checked204 checked210)) (Clash.splitPage 228 (Clash.splitPage 222 checked216 checked222) (Clash.splitPage 234 checked228 checked234))) (Clash.splitPage 264 (Clash.splitPage 252 (Clash.splitPage 246 checked240 checked246) (Clash.splitPage 258 checked252 checked258)) (Clash.splitPage 276 (Clash.splitPage 270 checked264 checked270) (Clash.splitPage 282 checked276 checked282)))) (Clash.splitPage 336 (Clash.splitPage 312 (Clash.splitPage 300 (Clash.splitPage 294 checked288 checked294) (Clash.splitPage 306 checked300 checked306)) (Clash.splitPage 324 (Clash.splitPage 318 checked312 checked318) (Clash.splitPage 330 checked324 checked330))) (Clash.splitPage 360 (Clash.splitPage 348 (Clash.splitPage 342 checked336 checked342) (Clash.splitPage 354 checked348 checked354)) (Clash.splitPage 372 (Clash.splitPage 366 checked360 checked366) (Clash.splitPage 378 checked372 checked378)))))) (Clash.splitPage 576 (Clash.splitPage 480 (Clash.splitPage 432 (Clash.splitPage 408 (Clash.splitPage 396 (Clash.splitPage 390 checked384 checked390) (Clash.splitPage 402 checked396 checked402)) (Clash.splitPage 420 (Clash.splitPage 414 checked408 checked414) (Clash.splitPage 426 checked420 checked426))) (Clash.splitPage 456 (Clash.splitPage 444 (Clash.splitPage 438 checked432 checked438) (Clash.splitPage 450 checked444 checked450)) (Clash.splitPage 468 (Clash.splitPage 462 checked456 checked462) (Clash.splitPage 474 checked468 checked474)))) (Clash.splitPage 528 (Clash.splitPage 504 (Clash.splitPage 492 (Clash.splitPage 486 checked480 checked486) (Clash.splitPage 498 checked492 checked498)) (Clash.splitPage 516 (Clash.splitPage 510 checked504 checked510) (Clash.splitPage 522 checked516 checked522))) (Clash.splitPage 552 (Clash.splitPage 540 (Clash.splitPage 534 checked528 checked534) (Clash.splitPage 546 checked540 checked546)) (Clash.splitPage 564 (Clash.splitPage 558 checked552 checked558) (Clash.splitPage 570 checked564 checked570))))) (Clash.splitPage 672 (Clash.splitPage 624 (Clash.splitPage 600 (Clash.splitPage 588 (Clash.splitPage 582 checked576 checked582) (Clash.splitPage 594 checked588 checked594)) (Clash.splitPage 612 (Clash.splitPage 606 checked600 checked606) (Clash.splitPage 618 checked612 checked618))) (Clash.splitPage 648 (Clash.splitPage 636 (Clash.splitPage 630 checked624 checked630) (Clash.splitPage 642 checked636 checked642)) (Clash.splitPage 660 (Clash.splitPage 654 checked648 checked654) (Clash.splitPage 666 checked660 checked666)))) (Clash.splitPage 720 (Clash.splitPage 696 (Clash.splitPage 684 (Clash.splitPage 678 checked672 checked678) (Clash.splitPage 690 checked684 checked690)) (Clash.splitPage 708 (Clash.splitPage 702 checked696 checked702) (Clash.splitPage 714 checked708 checked714))) (Clash.splitPage 744 (Clash.splitPage 732 (Clash.splitPage 726 checked720 checked726) (Clash.splitPage 738 checked732 checked738)) (Clash.splitPage 756 (Clash.splitPage 750 checked744 checked750) (Clash.splitPage 762 checked756 checked762))))))) (Clash.splitPage 1152 (Clash.splitPage 960 (Clash.splitPage 864 (Clash.splitPage 816 (Clash.splitPage 792 (Clash.splitPage 780 (Clash.splitPage 774 checked768 checked774) (Clash.splitPage 786 checked780 checked786)) (Clash.splitPage 804 (Clash.splitPage 798 checked792 checked798) (Clash.splitPage 810 checked804 checked810))) (Clash.splitPage 840 (Clash.splitPage 828 (Clash.splitPage 822 checked816 checked822) (Clash.splitPage 834 checked828 checked834)) (Clash.splitPage 852 (Clash.splitPage 846 checked840 checked846) (Clash.splitPage 858 checked852 checked858)))) (Clash.splitPage 912 (Clash.splitPage 888 (Clash.splitPage 876 (Clash.splitPage 870 checked864 checked870) (Clash.splitPage 882 checked876 checked882)) (Clash.splitPage 900 (Clash.splitPage 894 checked888 checked894) (Clash.splitPage 906 checked900 checked906))) (Clash.splitPage 936 (Clash.splitPage 924 (Clash.splitPage 918 checked912 checked918) (Clash.splitPage 930 checked924 checked930)) (Clash.splitPage 948 (Clash.splitPage 942 checked936 checked942) (Clash.splitPage 954 checked948 checked954))))) (Clash.splitPage 1056 (Clash.splitPage 1008 (Clash.splitPage 984 (Clash.splitPage 972 (Clash.splitPage 966 checked960 checked966) (Clash.splitPage 978 checked972 checked978)) (Clash.splitPage 996 (Clash.splitPage 990 checked984 checked990) (Clash.splitPage 1002 checked996 checked1002))) (Clash.splitPage 1032 (Clash.splitPage 1020 (Clash.splitPage 1014 checked1008 checked1014) (Clash.splitPage 1026 checked1020 checked1026)) (Clash.splitPage 1044 (Clash.splitPage 1038 checked1032 checked1038) (Clash.splitPage 1050 checked1044 checked1050)))) (Clash.splitPage 1104 (Clash.splitPage 1080 (Clash.splitPage 1068 (Clash.splitPage 1062 checked1056 checked1062) (Clash.splitPage 1074 checked1068 checked1074)) (Clash.splitPage 1092 (Clash.splitPage 1086 checked1080 checked1086) (Clash.splitPage 1098 checked1092 checked1098))) (Clash.splitPage 1128 (Clash.splitPage 1116 (Clash.splitPage 1110 checked1104 checked1110) (Clash.splitPage 1122 checked1116 checked1122)) (Clash.splitPage 1140 (Clash.splitPage 1134 checked1128 checked1134) (Clash.splitPage 1146 checked1140 checked1146)))))) (Clash.splitPage 1344 (Clash.splitPage 1248 (Clash.splitPage 1200 (Clash.splitPage 1176 (Clash.splitPage 1164 (Clash.splitPage 1158 checked1152 checked1158) (Clash.splitPage 1170 checked1164 checked1170)) (Clash.splitPage 1188 (Clash.splitPage 1182 checked1176 checked1182) (Clash.splitPage 1194 checked1188 checked1194))) (Clash.splitPage 1224 (Clash.splitPage 1212 (Clash.splitPage 1206 checked1200 checked1206) (Clash.splitPage 1218 checked1212 checked1218)) (Clash.splitPage 1236 (Clash.splitPage 1230 checked1224 checked1230) (Clash.splitPage 1242 checked1236 checked1242)))) (Clash.splitPage 1296 (Clash.splitPage 1272 (Clash.splitPage 1260 (Clash.splitPage 1254 checked1248 checked1254) (Clash.splitPage 1266 checked1260 checked1266)) (Clash.splitPage 1284 (Clash.splitPage 1278 checked1272 checked1278) (Clash.splitPage 1290 checked1284 checked1290))) (Clash.splitPage 1320 (Clash.splitPage 1308 (Clash.splitPage 1302 checked1296 checked1302) (Clash.splitPage 1314 checked1308 checked1314)) (Clash.splitPage 1332 (Clash.splitPage 1326 checked1320 checked1326) (Clash.splitPage 1338 checked1332 checked1338))))) (Clash.splitPage 1440 (Clash.splitPage 1392 (Clash.splitPage 1368 (Clash.splitPage 1356 (Clash.splitPage 1350 checked1344 checked1350) (Clash.splitPage 1362 checked1356 checked1362)) (Clash.splitPage 1380 (Clash.splitPage 1374 checked1368 checked1374) (Clash.splitPage 1386 checked1380 checked1386))) (Clash.splitPage 1416 (Clash.splitPage 1404 (Clash.splitPage 1398 checked1392 checked1398) (Clash.splitPage 1410 checked1404 checked1410)) (Clash.splitPage 1428 (Clash.splitPage 1422 checked1416 checked1422) (Clash.splitPage 1434 checked1428 checked1434)))) (Clash.splitPage 1488 (Clash.splitPage 1464 (Clash.splitPage 1452 (Clash.splitPage 1446 checked1440 checked1446) (Clash.splitPage 1458 checked1452 checked1458)) (Clash.splitPage 1476 (Clash.splitPage 1470 checked1464 checked1470) (Clash.splitPage 1482 checked1476 checked1482))) (Clash.splitPage 1512 (Clash.splitPage 1500 (Clash.splitPage 1494 checked1488 checked1494) (Clash.splitPage 1506 checked1500 checked1506)) (Clash.splitPage 1524 (Clash.splitPage 1518 checked1512 checked1518) (Clash.splitPage 1530 checked1524 checked1530))))))))

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
