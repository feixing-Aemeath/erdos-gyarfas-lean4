import ErdosGyarfas.Round7SearchWitnessRouteChecksCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open EndRules

private def w6p12S0Data : List (List Nat) := [[0,8,1],[0,8,2],[0,6,3],[0,6,7,4],[0,6,7,5],[1,8,2],[1,8,0,6,3],[1,8,0,6,7,4],[1,8,0,6,7,5],[2,8,0,6,3],[2,8,0,6,7,4],[2,8,0,6,7,5],[3,6,7,4],[3,6,7,5],[4,7,5]]
private theorem w6p12S0 : Span (Good 6 12) 0 15 :=
  checked (ok:=ok 6 12) (start:=0) sound w6p12S0Data (by decide +kernel)

private theorem w6p12 : Row 6 12 :=
  finish (n:=15) (by decide +kernel) w6p12S0

private def w6p13S0Data : List (List Nat) := [[0,8,1],[0,7,6,1],[0,8,2],[0,7,6,1,8,2],[0,8,3],[0,7,6,1,8,3],[0,7,4],[0,8,1,6,7,4],[0,7,6,5],[0,8,1,6,5],[1,8,2],[1,6,7,0,8,2],[1,8,3],[1,6,7,0,8,3],[1,6,7,4],[1,8,0,7,4]]
private theorem w6p13S0 : Span (Good 6 13) 0 16 :=
  checked (ok:=ok 6 13) (start:=0) sound w6p13S0Data (by decide +kernel)

private def w6p13S16Data : List (List Nat) := [[1,6,5],[1,8,0,7,6,5],[2,8,3],[2,8,0,7,4],[2,8,1,6,7,4],[2,8,1,6,5],[2,8,0,7,6,5],[3,8,0,7,4],[3,8,1,6,7,4],[3,8,1,6,5],[3,8,0,7,6,5],[4,7,6,5],[4,7,0,8,1,6,5]]
private theorem w6p13S16 : Span (Good 6 13) 16 29 :=
  checked (ok:=ok 6 13) (start:=16) sound w6p13S16Data (by decide +kernel)

private theorem w6p13 : Row 6 13 :=
  finish (n:=29) (by decide +kernel) (splice 16 w6p13S0 w6p13S16)

private def w6p14S0Data : List (List Nat) := [[1,8,2],[1,8,6,7,3],[1,8,6,7,4],[1,8,6,5],[2,8,6,7,3],[2,8,6,7,4],[2,8,6,5],[3,7,4],[3,7,6,5],[4,7,6,5]]
private theorem w6p14S0 : Span (Good 6 14) 0 10 :=
  checked (ok:=ok 6 14) (start:=0) sound w6p14S0Data (by decide +kernel)

private theorem w6p14 : Row 6 14 :=
  finish (n:=10) (by decide +kernel) w6p14S0

private def w6p15S0Data : List (List Nat) := [[0,8,1],[0,9,2,7,1],[0,9,3,6,7,1],[0,9,2],[0,8,1,7,2],[0,9,3,6,7,2],[0,8,1,7,6,3,9,2],[0,9,3],[0,8,1,7,6,3],[0,9,2,7,6,3],[0,8,1,7,2,9,3],[0,8,4],[0,9,2,7,1,8,4],[0,9,3,6,7,1,8,4],[0,9,3,6,5],[0,8,1,7,6,5]]
private theorem w6p15S0 : Span (Good 6 15) 0 16 :=
  checked (ok:=ok 6 15) (start:=0) sound w6p15S0Data (by decide +kernel)

private def w6p15S16Data : List (List Nat) := [[0,9,2,7,6,5],[0,8,1,7,2,9,3,6,5],[1,7,2],[1,8,0,9,2],[1,7,6,3,9,2],[1,8,0,9,3,6,7,2],[1,7,6,3],[1,8,0,9,3],[1,7,2,9,3],[1,8,0,9,2,7,6,3],[1,8,4],[1,7,2,9,0,8,4],[1,7,6,3,9,0,8,4],[1,7,6,5],[1,8,0,9,3,6,5],[1,7,2,9,3,6,5]]
private theorem w6p15S16 : Span (Good 6 15) 16 32 :=
  checked (ok:=ok 6 15) (start:=16) sound w6p15S16Data (by decide +kernel)

private def w6p15S32Data : List (List Nat) := [[1,8,0,9,2,7,6,5],[2,9,3],[2,7,6,3],[2,7,1,8,0,9,3],[2,9,0,8,1,7,6,3],[2,9,0,8,4],[2,7,1,8,4],[2,7,6,3,9,0,8,4],[2,9,3,6,7,1,8,4],[2,7,6,5],[2,9,3,6,5],[2,9,0,8,1,7,6,5],[2,7,1,8,0,9,3,6,5],[3,9,0,8,4],[3,6,7,1,8,4],[3,9,2,7,1,8,4]]
private theorem w6p15S32 : Span (Good 6 15) 32 48 :=
  checked (ok:=ok 6 15) (start:=32) sound w6p15S32Data (by decide +kernel)

private def w6p15S48Data : List (List Nat) := [[3,6,7,2,9,0,8,4],[3,6,5],[3,9,2,7,6,5],[3,9,0,8,1,7,6,5],[4,8,1,7,6,5],[4,8,0,9,3,6,5],[4,8,0,9,2,7,6,5],[4,8,1,7,2,9,3,6,5]]
private theorem w6p15S48 : Span (Good 6 15) 48 56 :=
  checked (ok:=ok 6 15) (start:=48) sound w6p15S48Data (by decide +kernel)

private theorem w6p15 : Row 6 15 :=
  finish (n:=56) (by decide +kernel) (splice 32 (splice 16 w6p15S0 w6p15S16) (splice 48 w6p15S32 w6p15S48))

private def w6p16S0Data : List (List Nat) := [[1,9,2],[1,6,7,2],[1,6,8,3,9,2],[1,9,3,8,6,7,2],[1,9,3],[1,6,8,3],[1,6,7,2,9,3],[1,9,2,7,6,8,3],[1,6,8,4],[1,9,3,8,4],[1,9,2,7,6,8,4],[1,6,7,2,9,3,8,4],[1,6,7,5],[1,9,2,7,5],[1,9,3,8,6,7,5],[1,6,8,3,9,2,7,5]]
private theorem w6p16S0 : Span (Good 6 16) 0 16 :=
  checked (ok:=ok 6 16) (start:=0) sound w6p16S0Data (by decide +kernel)

private def w6p16S16Data : List (List Nat) := [[2,9,3],[2,7,6,8,3],[2,7,6,1,9,3],[2,7,6,8,4],[2,9,1,6,8,4],[2,7,6,1,9,3,8,4],[2,7,5],[2,9,1,6,7,5],[2,9,3,8,6,7,5],[3,8,4],[3,9,1,6,8,4],[3,9,2,7,6,8,4],[3,8,6,7,5],[3,9,1,6,7,5],[3,8,6,1,9,2,7,5],[4,8,6,7,5]]
private theorem w6p16S16 : Span (Good 6 16) 16 32 :=
  checked (ok:=ok 6 16) (start:=16) sound w6p16S16Data (by decide +kernel)

private def w6p16S32Data : List (List Nat) := [[4,8,3,9,2,7,5],[4,8,6,1,9,2,7,5],[4,8,3,9,1,6,7,5]]
private theorem w6p16S32 : Span (Good 6 16) 32 35 :=
  checked (ok:=ok 6 16) (start:=32) sound w6p16S32Data (by decide +kernel)

private theorem w6p16 : Row 6 16 :=
  finish (n:=35) (by decide +kernel) (splice 16 w6p16S0 (splice 32 w6p16S16 w6p16S32))

private def w6p17S0Data : List (List Nat) := [[0,9,1],[0,6,7,1],[0,6,7,2],[0,9,1,7,2],[0,6,8,3],[0,9,1,7,6,8,3],[0,6,8,4],[0,9,1,7,6,8,4],[0,9,5],[0,6,7,1,9,5],[1,7,2],[1,9,0,6,7,2],[1,7,6,8,3],[1,9,0,6,8,3],[1,7,6,8,4],[1,9,0,6,8,4]]
private theorem w6p17S0 : Span (Good 6 17) 0 16 :=
  checked (ok:=ok 6 17) (start:=0) sound w6p17S0Data (by decide +kernel)

private def w6p17S16Data : List (List Nat) := [[1,9,5],[1,7,6,0,9,5],[2,7,6,8,3],[2,7,1,9,0,6,8,3],[2,7,6,8,4],[2,7,1,9,0,6,8,4],[2,7,1,9,5],[2,7,6,0,9,5],[3,8,4],[3,8,6,0,9,5],[3,8,6,7,1,9,5],[4,8,6,0,9,5],[4,8,6,7,1,9,5]]
private theorem w6p17S16 : Span (Good 6 17) 16 29 :=
  checked (ok:=ok 6 17) (start:=16) sound w6p17S16Data (by decide +kernel)

private theorem w6p17 : Row 6 17 :=
  finish (n:=29) (by decide +kernel) (splice 16 w6p17S0 w6p17S16)

private def w6p18S0Data : List (List Nat) := [[0,9,1],[0,8,6,7,1],[0,8,2],[0,9,1,7,6,8,2],[0,8,6,7,3],[0,9,4],[0,8,6,7,1,9,4],[0,8,6,5],[0,9,1,7,6,5],[1,7,6,8,2],[1,7,3],[1,9,0,8,6,7,3],[1,9,4],[1,7,6,8,0,9,4],[1,7,6,5],[1,9,0,8,6,5]]
private theorem w6p18S0 : Span (Good 6 18) 0 16 :=
  checked (ok:=ok 6 18) (start:=0) sound w6p18S0Data (by decide +kernel)

private def w6p18S16Data : List (List Nat) := [[2,8,6,7,3],[2,8,0,9,1,7,3],[2,8,0,9,4],[2,8,6,7,1,9,4],[2,8,6,5],[2,8,0,9,1,7,6,5],[3,7,1,9,4],[3,7,6,8,0,9,4],[3,7,6,5],[3,7,1,9,0,8,6,5],[4,9,0,8,6,5],[4,9,1,7,6,5]]
private theorem w6p18S16 : Span (Good 6 18) 16 28 :=
  checked (ok:=ok 6 18) (start:=16) sound w6p18S16Data (by decide +kernel)

private theorem w6p18 : Row 6 18 :=
  finish (n:=28) (by decide +kernel) (splice 16 w6p18S0 w6p18S16)

private def w6p19S0Data : List (List Nat) := [[0,7,1],[0,9,5,8,1],[0,7,6,5,8,1],[0,7,6,2],[0,9,5,6,2],[0,7,1,8,5,6,2],[0,9,5,8,1,7,6,2],[0,7,1,8,3],[0,9,5,8,3],[0,7,6,5,8,3],[0,9,5,6,7,1,8,3],[0,9,4],[0,7,6,5,9,4],[0,7,1,8,5,9,4],[0,9,5],[0,7,6,5]]
private theorem w6p19S0 : Span (Good 6 19) 0 16 :=
  checked (ok:=ok 6 19) (start:=0) sound w6p19S0Data (by decide +kernel)

private def w6p19S16Data : List (List Nat) := [[0,7,1,8,5],[1,7,6,2],[1,8,5,6,2],[1,7,0,9,5,6,2],[1,8,5,9,0,7,6,2],[1,8,3],[1,7,6,5,8,3],[1,7,0,9,5,8,3],[1,7,0,9,4],[1,8,5,9,4],[1,7,6,5,9,4],[1,8,5,6,7,0,9,4],[1,8,5],[1,7,6,5],[1,7,0,9,5],[2,6,5,8,3]]
private theorem w6p19S16 : Span (Good 6 19) 16 32 :=
  checked (ok:=ok 6 19) (start:=16) sound w6p19S16Data (by decide +kernel)

private def w6p19S32Data : List (List Nat) := [[2,6,7,1,8,3],[2,6,7,0,9,5,8,3],[2,6,5,9,0,7,1,8,3],[2,6,5,9,4],[2,6,7,0,9,4],[2,6,7,1,8,5,9,4],[2,6,5,8,1,7,0,9,4],[2,6,5],[2,6,7,0,9,5],[2,6,7,1,8,5],[3,8,5,9,4],[3,8,1,7,0,9,4],[3,8,5,6,7,0,9,4],[3,8,1,7,6,5,9,4],[3,8,5],[3,8,1,7,6,5]]
private theorem w6p19S32 : Span (Good 6 19) 32 48 :=
  checked (ok:=ok 6 19) (start:=32) sound w6p19S32Data (by decide +kernel)

private def w6p19S48Data : List (List Nat) := [[3,8,1,7,0,9,5],[4,9,5],[4,9,0,7,6,5],[4,9,0,7,1,8,5]]
private theorem w6p19S48 : Span (Good 6 19) 48 52 :=
  checked (ok:=ok 6 19) (start:=48) sound w6p19S48Data (by decide +kernel)

private theorem w6p19 : Row 6 19 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w6p19S0 w6p19S16) (splice 48 w6p19S32 w6p19S48))

private def w6p20S0Data : List (List Nat) := [[0,9,1],[0,6,7,1],[0,6,8,2,9,1],[0,9,2,8,6,7,1],[0,9,2],[0,6,8,2],[0,6,7,1,9,2],[0,9,1,7,6,8,2],[0,6,8,3],[0,9,2,8,3],[0,9,1,7,6,8,3],[0,6,7,1,9,2,8,3],[0,6,7,4],[0,9,1,7,4],[0,9,2,8,6,7,4],[0,6,8,2,9,1,7,4]]
private theorem w6p20S0 : Span (Good 6 20) 0 16 :=
  checked (ok:=ok 6 20) (start:=0) sound w6p20S0Data (by decide +kernel)

private def w6p20S16Data : List (List Nat) := [[0,9,5],[0,6,7,1,9,5],[0,6,8,2,9,5],[1,9,2],[1,7,6,8,2],[1,7,6,0,9,2],[1,7,6,8,3],[1,9,0,6,8,3],[1,7,6,0,9,2,8,3],[1,7,4],[1,9,0,6,7,4],[1,9,2,8,6,7,4],[1,9,5],[1,7,6,0,9,5],[1,7,6,8,2,9,5],[2,8,3]]
private theorem w6p20S16 : Span (Good 6 20) 16 32 :=
  checked (ok:=ok 6 20) (start:=16) sound w6p20S16Data (by decide +kernel)

private def w6p20S32Data : List (List Nat) := [[2,9,0,6,8,3],[2,9,1,7,6,8,3],[2,8,6,7,4],[2,9,0,6,7,4],[2,8,6,0,9,1,7,4],[2,9,5],[2,8,6,0,9,5],[2,8,6,7,1,9,5],[3,8,6,7,4],[3,8,2,9,1,7,4],[3,8,6,0,9,1,7,4],[3,8,2,9,0,6,7,4],[3,8,2,9,5],[3,8,6,0,9,5],[3,8,6,7,1,9,5],[4,7,1,9,5]]
private theorem w6p20S32 : Span (Good 6 20) 32 48 :=
  checked (ok:=ok 6 20) (start:=32) sound w6p20S32Data (by decide +kernel)

private def w6p20S48Data : List (List Nat) := [[4,7,6,0,9,5],[4,7,6,8,2,9,5]]
private theorem w6p20S48 : Span (Good 6 20) 48 50 :=
  checked (ok:=ok 6 20) (start:=48) sound w6p20S48Data (by decide +kernel)

private theorem w6p20 : Row 6 20 :=
  finish (n:=50) (by decide +kernel) (splice 32 (splice 16 w6p20S0 w6p20S16) (splice 48 w6p20S32 w6p20S48))

private def w6p21S0Data : List (List Nat) := [[1,7,2],[1,6,8,2],[1,6,3,9,7,2],[1,7,9,3,6,8,2],[1,6,3],[1,7,9,3],[1,7,2,8,6,3],[1,6,8,2,7,9,3],[1,6,8,4],[1,7,2,8,4],[1,7,9,3,6,8,4],[1,6,3,9,7,2,8,4],[1,7,9,5],[1,6,3,9,5],[1,6,8,2,7,9,5],[1,7,2,8,6,3,9,5]]
private theorem w6p21S0 : Span (Good 6 21) 0 16 :=
  checked (ok:=ok 6 21) (start:=0) sound w6p21S0Data (by decide +kernel)

private def w6p21S16Data : List (List Nat) := [[2,7,9,3],[2,7,1,6,3],[2,8,6,1,7,9,3],[2,8,4],[2,7,1,6,8,4],[2,7,9,3,6,8,4],[2,7,9,5],[2,8,6,3,9,5],[2,8,6,1,7,9,5],[3,6,8,4],[3,9,7,2,8,4],[3,9,7,1,6,8,4],[3,9,5],[3,6,1,7,9,5],[3,6,8,2,7,9,5],[4,8,2,7,9,5]]
private theorem w6p21S16 : Span (Good 6 21) 16 32 :=
  checked (ok:=ok 6 21) (start:=16) sound w6p21S16Data (by decide +kernel)

private def w6p21S32Data : List (List Nat) := [[4,8,6,3,9,5],[4,8,6,1,7,9,5],[4,8,2,7,1,6,3,9,5]]
private theorem w6p21S32 : Span (Good 6 21) 32 35 :=
  checked (ok:=ok 6 21) (start:=32) sound w6p21S32Data (by decide +kernel)

private theorem w6p21 : Row 6 21 :=
  finish (n:=35) (by decide +kernel) (splice 16 w6p21S0 (splice 32 w6p21S16 w6p21S32))

private def w6p22S0Data : List (List Nat) := [[0,7,6,1],[0,9,2,6,1],[0,7,6,2,9,8,1],[0,9,2],[0,7,6,2],[0,9,8,1,6,2],[0,7,6,1,8,9,2],[0,7,3],[0,9,2,6,7,3],[0,9,8,1,6,7,3],[0,9,8,4],[0,7,6,1,8,4],[0,7,6,2,9,8,4],[0,7,6,5],[0,9,2,6,5],[0,9,8,1,6,5]]
private theorem w6p22S0 : Span (Good 6 22) 0 16 :=
  checked (ok:=ok 6 22) (start:=0) sound w6p22S0Data (by decide +kernel)

private def w6p22S16Data : List (List Nat) := [[1,6,2],[1,8,9,2],[1,6,7,0,9,2],[1,8,9,0,7,6,2],[1,6,7,3],[1,8,9,0,7,3],[1,8,9,2,6,7,3],[1,8,4],[1,6,2,9,8,4],[1,6,7,0,9,8,4],[1,6,5],[1,8,9,2,6,5],[1,8,9,0,7,6,5],[2,6,7,3],[2,9,0,7,3],[2,9,8,1,6,7,3]]
private theorem w6p22S16 : Span (Good 6 22) 16 32 :=
  checked (ok:=ok 6 22) (start:=16) sound w6p22S16Data (by decide +kernel)

private def w6p22S32Data : List (List Nat) := [[2,6,1,8,9,0,7,3],[2,9,8,4],[2,6,1,8,4],[2,6,7,0,9,8,4],[2,9,0,7,6,1,8,4],[2,6,5],[2,9,0,7,6,5],[2,9,8,1,6,5],[3,7,0,9,8,4],[3,7,6,1,8,4],[3,7,6,2,9,8,4],[3,7,0,9,2,6,1,8,4],[3,7,6,5],[3,7,0,9,2,6,5],[3,7,0,9,8,1,6,5],[4,8,1,6,5]]
private theorem w6p22S32 : Span (Good 6 22) 32 48 :=
  checked (ok:=ok 6 22) (start:=32) sound w6p22S32Data (by decide +kernel)

private def w6p22S48Data : List (List Nat) := [[4,8,9,2,6,5],[4,8,9,0,7,6,5]]
private theorem w6p22S48 : Span (Good 6 22) 48 50 :=
  checked (ok:=ok 6 22) (start:=48) sound w6p22S48Data (by decide +kernel)

private theorem w6p22 : Row 6 22 :=
  finish (n:=50) (by decide +kernel) (splice 32 (splice 16 w6p22S0 w6p22S16) (splice 48 w6p22S32 w6p22S48))

private def w6p23S0Data : List (List Nat) := [[0,8,1],[0,7,6,1],[0,8,9,2],[0,7,6,1,8,9,2],[0,8,9,3],[0,7,6,1,8,9,3],[0,7,4],[0,8,1,6,7,4],[0,7,6,5],[0,8,1,6,5],[1,8,9,2],[1,6,7,0,8,9,2],[1,8,9,3],[1,6,7,0,8,9,3],[1,6,7,4],[1,8,0,7,4]]
private theorem w6p23S0 : Span (Good 6 23) 0 16 :=
  checked (ok:=ok 6 23) (start:=0) sound w6p23S0Data (by decide +kernel)

private def w6p23S16Data : List (List Nat) := [[1,6,5],[1,8,0,7,6,5],[2,9,3],[2,9,8,0,7,4],[2,9,8,1,6,7,4],[2,9,8,1,6,5],[2,9,8,0,7,6,5],[3,9,8,0,7,4],[3,9,8,1,6,7,4],[3,9,8,1,6,5],[3,9,8,0,7,6,5],[4,7,6,5],[4,7,0,8,1,6,5]]
private theorem w6p23S16 : Span (Good 6 23) 16 29 :=
  checked (ok:=ok 6 23) (start:=16) sound w6p23S16Data (by decide +kernel)

private theorem w6p23 : Row 6 23 :=
  finish (n:=29) (by decide +kernel) (splice 16 w6p23S0 w6p23S16)

theorem w6Group12 : Span (Row 6) 12 24 :=
  (splice 18 (splice 15 (splice 13 (rowUnit 12 w6p12) (splice 14 (rowUnit 13 w6p13) (rowUnit 14 w6p14))) (splice 16 (rowUnit 15 w6p15) (splice 17 (rowUnit 16 w6p16) (rowUnit 17 w6p17)))) (splice 21 (splice 19 (rowUnit 18 w6p18) (splice 20 (rowUnit 19 w6p19) (rowUnit 20 w6p20))) (splice 22 (rowUnit 21 w6p21) (splice 23 (rowUnit 22 w6p22) (rowUnit 23 w6p23)))))

end ErdosGyarfas.Round7Search.Transfer.RouteChecks
