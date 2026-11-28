import ErdosGyarfas.Round7SearchWitnessRouteChecksCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open EndRules

private def w5p12S0Data : List (List Nat) := [[0,7,1],[0,8,9,1],[0,8,3,5,7,1],[0,7,5,6,2,9,1],[0,7,5,3,8,9,1],[0,8,9,2,6,5,7,1],[0,8,9,2],[0,7,5,6,2],[0,8,3,5,6,2],[0,7,5,3,8,9,2],[0,8,9,1,7,5,6,2],[0,7,1,9,8,3,5,6,2],[0,8,3],[0,7,5,3],[0,7,1,9,8,3],[0,8,9,1,7,5,3]]
private theorem w5p12S0 : Span (Good 5 12) 0 16 :=
  checked (ok:=ok 5 12) (start:=0) sound w5p12S0Data (by decide +kernel)

private def w5p12S16Data : List (List Nat) := [[0,8,9,2,6,5,3],[0,7,5,6,2,9,8,3],[0,7,5,6,4],[0,8,9,2,6,4],[0,8,3,5,6,4],[0,7,1,9,2,6,4],[0,8,9,1,7,5,6,4],[0,7,1,9,8,3,5,6,4],[0,7,5,3,8,9,2,6,4],[0,8,3,5,7,1,9,2,6,4],[1,9,2],[1,7,5,6,2],[1,7,0,8,9,2],[1,7,5,3,8,9,2],[1,9,8,0,7,5,6,2],[1,7,5,3]]
private theorem w5p12S16 : Span (Good 5 12) 16 32 :=
  checked (ok:=ok 5 12) (start:=16) sound w5p12S16Data (by decide +kernel)

private def w5p12S32Data : List (List Nat) := [[1,7,0,8,3],[1,9,2,6,5,3],[1,9,8,0,7,5,3],[1,7,5,6,2,9,8,3],[1,7,0,8,9,2,6,5,3],[1,7,5,6,4],[1,9,8,3,5,6,4],[1,9,8,0,7,5,6,4],[1,7,5,3,8,9,2,6,4],[2,6,5,3],[2,9,1,7,5,3],[2,6,5,7,0,8,3],[2,6,5,7,1,9,8,3],[2,6,4],[2,9,1,7,5,6,4],[2,9,8,3,5,6,4]]
private theorem w5p12S32 : Span (Good 5 12) 32 48 :=
  checked (ok:=ok 5 12) (start:=32) sound w5p12S32Data (by decide +kernel)

private def w5p12S48Data : List (List Nat) := [[2,9,8,0,7,5,6,4],[2,9,1,7,0,8,3,5,6,4],[3,5,6,4],[3,8,9,2,6,4],[3,8,0,7,5,6,4],[3,8,9,1,7,5,6,4],[3,5,7,0,8,9,2,6,4]]
private theorem w5p12S48 : Span (Good 5 12) 48 55 :=
  checked (ok:=ok 5 12) (start:=48) sound w5p12S48Data (by decide +kernel)

private theorem w5p12 : Row 5 12 :=
  finish (n:=55) (by decide +kernel) (splice 32 (splice 16 w5p12S0 w5p12S16) (splice 48 w5p12S32 w5p12S48))

private def w5p13S0Data : List (List Nat) := [[0,6,1],[0,8,9,7,1],[0,6,5,9,7,1],[0,8,2],[0,6,5,9,8,2],[0,6,1,7,9,8,2],[0,8,9,7,3],[0,6,5,9,7,3],[0,8,9,5,6,1,7,3],[0,6,5,4],[0,8,9,5,4],[0,6,1,7,9,5,4],[0,8,9,7,1,6,5,4],[1,7,9,8,2],[1,6,5,9,8,2],[1,7,9,5,6,0,8,2]]
private theorem w5p13S0 : Span (Good 5 13) 0 16 :=
  checked (ok:=ok 5 13) (start:=0) sound w5p13S0Data (by decide +kernel)

private def w5p13S16Data : List (List Nat) := [[1,7,3],[1,6,5,9,7,3],[1,6,0,8,9,7,3],[1,6,5,4],[1,7,9,5,4],[1,6,0,8,9,5,4],[1,7,9,8,0,6,5,4],[2,8,9,7,3],[2,8,0,6,1,7,3],[2,8,0,6,5,9,7,3],[2,8,9,5,6,1,7,3],[2,8,9,5,4],[2,8,0,6,5,4],[2,8,9,7,1,6,5,4],[2,8,0,6,1,7,9,5,4],[3,7,9,5,4]]
private theorem w5p13S16 : Span (Good 5 13) 16 32 :=
  checked (ok:=ok 5 13) (start:=16) sound w5p13S16Data (by decide +kernel)

private def w5p13S32Data : List (List Nat) := [[3,7,1,6,5,4],[3,7,9,8,0,6,5,4],[3,7,1,6,0,8,9,5,4]]
private theorem w5p13S32 : Span (Good 5 13) 32 35 :=
  checked (ok:=ok 5 13) (start:=32) sound w5p13S32Data (by decide +kernel)

private theorem w5p13 : Row 5 13 :=
  finish (n:=35) (by decide +kernel) (splice 16 w5p13S0 (splice 32 w5p13S16 w5p13S32))

private def w5p14S0Data : List (List Nat) := [[0,9,1],[0,8,6,1],[0,9,5,7,6,1],[0,8,6,7,5,9,1],[0,8,2],[0,9,1,6,8,2],[0,9,5,7,6,8,2],[0,9,5,3],[0,8,6,7,5,3],[0,8,6,1,9,5,3],[0,8,6,7,4],[0,9,1,6,7,4],[0,8,6,1,9,5,7,4],[1,6,8,2],[1,9,0,8,2],[1,9,5,7,6,8,2]]
private theorem w5p14S0 : Span (Good 5 14) 0 16 :=
  checked (ok:=ok 5 14) (start:=0) sound w5p14S0Data (by decide +kernel)

private def w5p14S16Data : List (List Nat) := [[1,6,7,5,9,0,8,2],[1,9,5,3],[1,6,7,5,3],[1,6,8,0,9,5,3],[1,9,0,8,6,7,5,3],[1,6,7,4],[1,9,5,7,4],[1,9,0,8,6,7,4],[1,6,8,0,9,5,7,4],[2,8,6,7,5,3],[2,8,6,1,9,5,3],[2,8,0,9,1,6,7,5,3],[2,8,6,7,4],[2,8,0,9,5,7,4],[2,8,6,1,9,5,7,4],[3,5,7,4]]
private theorem w5p14S16 : Span (Good 5 14) 16 32 :=
  checked (ok:=ok 5 14) (start:=16) sound w5p14S16Data (by decide +kernel)

private def w5p14S32Data : List (List Nat) := [[3,5,9,1,6,7,4],[3,5,9,0,8,6,7,4]]
private theorem w5p14S32 : Span (Good 5 14) 32 34 :=
  checked (ok:=ok 5 14) (start:=32) sound w5p14S32Data (by decide +kernel)

private theorem w5p14 : Row 5 14 :=
  finish (n:=34) (by decide +kernel) (splice 16 w5p14S0 (splice 32 w5p14S16 w5p14S32))

private def w5p15S0Data : List (List Nat) := [[0,5,8,1],[0,5,7,6,1],[0,9,6,7,5,8,1],[0,5,8,2],[0,9,6,1,8,2],[0,9,6,7,5,8,2],[0,9,3],[0,5,7,6,9,3],[0,5,8,1,6,9,3],[0,5,7,4],[0,9,6,7,4],[0,5,8,1,6,7,4],[0,9,6,1,8,5,7,4],[1,8,2],[1,6,7,5,8,2],[1,6,9,0,5,8,2]]
private theorem w5p15S0 : Span (Good 5 15) 0 16 :=
  checked (ok:=ok 5 15) (start:=0) sound w5p15S0Data (by decide +kernel)

private def w5p15S16Data : List (List Nat) := [[1,6,9,3],[1,8,5,0,9,3],[1,8,5,7,6,9,3],[1,6,7,4],[1,8,5,7,4],[1,6,9,0,5,7,4],[1,8,5,0,9,6,7,4],[2,8,5,0,9,3],[2,8,1,6,9,3],[2,8,5,7,6,9,3],[2,8,1,6,7,5,0,9,3],[2,8,5,7,4],[2,8,1,6,7,4],[2,8,5,0,9,6,7,4],[2,8,1,6,9,0,5,7,4],[3,9,6,7,4]]
private theorem w5p15S16 : Span (Good 5 15) 16 32 :=
  checked (ok:=ok 5 15) (start:=16) sound w5p15S16Data (by decide +kernel)

private def w5p15S32Data : List (List Nat) := [[3,9,0,5,7,4],[3,9,6,1,8,5,7,4],[3,9,0,5,8,1,6,7,4]]
private theorem w5p15S32 : Span (Good 5 15) 32 35 :=
  checked (ok:=ok 5 15) (start:=32) sound w5p15S32Data (by decide +kernel)

private theorem w5p15 : Row 5 15 :=
  finish (n:=35) (by decide +kernel) (splice 16 w5p15S0 (splice 32 w5p15S16 w5p15S32))

private def w5p16S0Data : List (List Nat) := [[0,5,6,1],[0,5,7,8,9,6,1],[0,5,7,2],[0,5,6,9,8,7,2],[0,5,7,8,3],[0,5,6,9,8,3],[0,5,6,9,4],[0,5,7,8,9,4],[1,6,5,7,2],[1,6,9,8,7,2],[1,6,9,8,3],[1,6,5,7,8,3],[1,6,9,4],[1,6,5,7,8,9,4],[2,7,8,3],[2,7,5,6,9,8,3]]
private theorem w5p16S0 : Span (Good 5 16) 0 16 :=
  checked (ok:=ok 5 16) (start:=0) sound w5p16S0Data (by decide +kernel)

private def w5p16S16Data : List (List Nat) := [[2,7,8,9,4],[2,7,5,6,9,4],[3,8,9,4],[3,8,7,5,6,9,4]]
private theorem w5p16S16 : Span (Good 5 16) 16 20 :=
  checked (ok:=ok 5 16) (start:=16) sound w5p16S16Data (by decide +kernel)

private theorem w5p16 : Row 5 16 :=
  finish (n:=20) (by decide +kernel) (splice 16 w5p16S0 w5p16S16)

private def w5p17S0Data : List (List Nat) := [[0,8,1],[0,9,10,7,1],[0,8,5,2,7,1],[0,8,5,6,10,7,1],[0,9,10,6,5,2,7,1],[0,8,5,2],[0,9,10,7,2],[0,9,10,6,5,2],[0,8,5,6,10,7,2],[0,8,1,7,10,6,5,2],[0,9,10,6,5,8,1,7,2],[0,9,3],[0,8,5,6,10,9,3],[0,8,5,2,7,10,9,3],[0,8,1,7,2,5,6,10,9,3],[0,8,5,6,4]]
private theorem w5p17S0 : Span (Good 5 17) 0 16 :=
  checked (ok:=ok 5 17) (start:=0) sound w5p17S0Data (by decide +kernel)

private def w5p17S16Data : List (List Nat) := [[0,8,1,7,10,6,4],[0,8,5,2,7,10,6,4],[0,9,10,7,1,8,5,6,4],[1,7,2],[1,8,5,2],[1,7,10,6,5,2],[1,8,5,6,10,7,2],[1,7,10,9,0,8,5,2],[1,7,10,9,3],[1,8,5,6,10,9,3],[1,7,2,5,6,10,9,3],[1,7,10,6,5,8,0,9,3],[1,7,10,6,4],[1,7,2,5,6,4],[1,8,0,9,10,6,4],[1,8,5,2,7,10,6,4]]
private theorem w5p17S16 : Span (Good 5 17) 16 32 :=
  checked (ok:=ok 5 17) (start:=16) sound w5p17S16Data (by decide +kernel)

private def w5p17S32Data : List (List Nat) := [[1,7,10,9,0,8,5,6,4],[1,7,2,5,8,0,9,10,6,4],[2,7,10,9,3],[2,5,6,10,9,3],[2,7,1,8,0,9,3],[2,5,8,1,7,10,9,3],[2,7,10,6,5,8,0,9,3],[2,7,1,8,5,6,10,9,3],[2,5,6,10,7,1,8,0,9,3],[2,5,6,4],[2,7,10,6,4],[2,7,1,8,5,6,4],[2,5,8,0,9,10,6,4],[2,5,8,1,7,10,6,4],[2,7,10,9,0,8,5,6,4],[3,9,10,6,4]]
private theorem w5p17S32 : Span (Good 5 17) 32 48 :=
  checked (ok:=ok 5 17) (start:=32) sound w5p17S32Data (by decide +kernel)

private def w5p17S48Data : List (List Nat) := [[3,9,0,8,5,6,4],[3,9,10,7,2,5,6,4],[3,9,10,7,1,8,5,6,4],[3,9,0,8,5,2,7,10,6,4]]
private theorem w5p17S48 : Span (Good 5 17) 48 52 :=
  checked (ok:=ok 5 17) (start:=48) sound w5p17S48Data (by decide +kernel)

private theorem w5p17 : Row 5 17 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w5p17S0 w5p17S16) (splice 48 w5p17S32 w5p17S48))

private def w5p18S0Data : List (List Nat) := [[0,6,10,1],[0,6,8,5,1],[0,9,7,2,10,1],[0,6,10,2,7,5,1],[0,9,7,5,8,6,10,1],[0,9,7,2,10,6,8,5,1],[0,6,10,2],[0,6,8,5,7,2],[0,6,8,5,1,10,2],[0,9,7,5,8,6,10,2],[0,9,3],[0,6,8,5,7,9,3],[0,6,10,1,5,7,9,3],[0,6,8,5,1,10,2,7,9,3],[0,6,8,4],[0,9,7,5,8,4]]
private theorem w5p18S0 : Span (Good 5 18) 0 16 :=
  checked (ok:=ok 5 18) (start:=0) sound w5p18S0Data (by decide +kernel)

private def w5p18S16Data : List (List Nat) := [[0,6,10,1,5,8,4],[0,6,10,2,7,5,8,4],[0,9,7,5,1,10,6,8,4],[1,10,2],[1,5,7,2],[1,5,8,6,10,2],[1,10,6,8,5,7,2],[1,5,7,9,0,6,10,2],[1,5,7,9,3],[1,10,6,0,9,3],[1,10,2,7,9,3],[1,5,8,6,0,9,3],[1,10,6,8,5,7,9,3],[1,5,8,6,10,2,7,9,3],[1,10,2,7,5,8,6,0,9,3],[1,5,8,4]]
private theorem w5p18S16 : Span (Good 5 18) 16 32 :=
  checked (ok:=ok 5 18) (start:=16) sound w5p18S16Data (by decide +kernel)

private def w5p18S32Data : List (List Nat) := [[1,10,6,8,4],[1,10,2,7,5,8,4],[1,5,7,9,0,6,8,4],[1,5,7,2,10,6,8,4],[1,10,6,0,9,7,5,8,4],[2,7,9,3],[2,10,6,0,9,3],[2,10,1,5,7,9,3],[2,10,6,8,5,7,9,3],[2,7,5,1,10,6,0,9,3],[2,7,5,8,4],[2,10,1,5,8,4],[2,7,9,0,6,8,4],[2,7,5,1,10,6,8,4],[2,10,6,0,9,7,5,8,4],[2,7,9,0,6,10,1,5,8,4]]
private theorem w5p18S32 : Span (Good 5 18) 32 48 :=
  checked (ok:=ok 5 18) (start:=32) sound w5p18S32Data (by decide +kernel)

private def w5p18S48Data : List (List Nat) := [[3,9,7,5,8,4],[3,9,7,2,10,6,8,4],[3,9,7,5,1,10,6,8,4],[3,9,0,6,10,2,7,5,8,4]]
private theorem w5p18S48 : Span (Good 5 18) 48 52 :=
  checked (ok:=ok 5 18) (start:=48) sound w5p18S48Data (by decide +kernel)

private theorem w5p18 : Row 5 18 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w5p18S0 w5p18S16) (splice 48 w5p18S32 w5p18S48))

private def w5p19S0Data : List (List Nat) := [[0,6,9,1],[0,6,5,2,10,1],[0,6,5,8,7,10,1],[0,7,10,2,5,6,9,1],[0,6,5,2],[0,7,8,5,2],[0,6,9,1,10,2],[0,6,5,8,7,10,2],[0,7,10,1,9,6,5,2],[0,6,9,1,10,7,8,5,2],[0,6,9,3],[0,7,10,1,9,3],[0,7,8,5,6,9,3],[0,7,10,2,5,6,9,3],[0,6,5,8,7,10,1,9,3],[0,7,8,4]]
private theorem w5p19S0 : Span (Good 5 19) 0 16 :=
  checked (ok:=ok 5 19) (start:=0) sound w5p19S0Data (by decide +kernel)

private def w5p19S16Data : List (List Nat) := [[0,6,5,8,4],[0,7,10,2,5,8,4],[0,6,9,1,10,7,8,4],[0,6,5,2,10,7,8,4],[0,7,10,1,9,6,5,8,4],[1,10,2],[1,9,6,5,2],[1,10,7,8,5,2],[1,9,6,0,7,10,2],[1,9,6,5,8,7,10,2],[1,9,3],[1,10,7,0,6,9,3],[1,10,2,5,6,9,3],[1,10,7,8,5,6,9,3],[1,10,2,5,8,7,0,6,9,3],[1,10,7,8,4]]
private theorem w5p19S16 : Span (Good 5 19) 16 32 :=
  checked (ok:=ok 5 19) (start:=16) sound w5p19S16Data (by decide +kernel)

private def w5p19S32Data : List (List Nat) := [[1,9,6,5,8,4],[1,9,6,0,7,8,4],[1,10,7,0,6,5,8,4],[1,9,6,5,2,10,7,8,4],[1,9,6,0,7,10,2,5,8,4],[2,5,6,9,3],[2,10,7,0,6,9,3],[2,10,7,8,5,6,9,3],[2,5,6,0,7,10,1,9,3],[2,5,8,4],[2,10,7,8,4],[2,5,6,0,7,8,4],[2,10,7,0,6,5,8,4],[2,10,1,9,6,5,8,4],[2,5,6,9,1,10,7,8,4],[3,9,6,5,8,4]]
private theorem w5p19S32 : Span (Good 5 19) 32 48 :=
  checked (ok:=ok 5 19) (start:=32) sound w5p19S32Data (by decide +kernel)

private def w5p19S48Data : List (List Nat) := [[3,9,6,0,7,8,4],[3,9,1,10,7,8,4],[3,9,1,10,2,5,8,4],[3,9,6,5,2,10,7,8,4],[3,9,1,10,7,0,6,5,8,4],[3,9,6,0,7,10,2,5,8,4],[3,9,1,10,2,5,6,0,7,8,4]]
private theorem w5p19S48 : Span (Good 5 19) 48 55 :=
  checked (ok:=ok 5 19) (start:=48) sound w5p19S48Data (by decide +kernel)

private theorem w5p19 : Row 5 19 :=
  finish (n:=55) (by decide +kernel) (splice 32 (splice 16 w5p19S0 w5p19S16) (splice 48 w5p19S32 w5p19S48))

private def w5p20S0Data : List (List Nat) := [[0,9,1],[0,5,6,10,9,1],[0,5,8,7,10,9,1],[0,5,8,2],[0,9,10,7,8,2],[0,5,6,10,7,8,2],[0,5,6,3],[0,9,10,6,3],[0,5,8,7,10,6,3],[0,9,10,7,8,5,6,3],[0,5,8,7,4],[0,5,6,10,7,4],[0,9,10,6,5,8,7,4],[1,9,10,7,8,2],[1,9,10,6,5,8,2],[1,9,0,5,6,10,7,8,2]]
private theorem w5p20S0 : Span (Good 5 20) 0 16 :=
  checked (ok:=ok 5 20) (start:=0) sound w5p20S0Data (by decide +kernel)

private def w5p20S16Data : List (List Nat) := [[1,9,10,6,3],[1,9,0,5,6,3],[1,9,10,7,8,5,6,3],[1,9,0,5,8,7,10,6,3],[1,9,10,7,4],[1,9,0,5,8,7,4],[1,9,10,6,5,8,7,4],[2,8,5,6,3],[2,8,7,10,6,3],[2,8,5,0,9,10,6,3],[2,8,7,10,9,0,5,6,3],[2,8,7,4],[2,8,5,6,10,7,4],[2,8,5,0,9,10,7,4],[3,6,10,7,4],[3,6,5,8,7,4]]
private theorem w5p20S16 : Span (Good 5 20) 16 32 :=
  checked (ok:=ok 5 20) (start:=16) sound w5p20S16Data (by decide +kernel)

private def w5p20S32Data : List (List Nat) := [[3,6,5,0,9,10,7,4],[3,6,10,9,0,5,8,7,4]]
private theorem w5p20S32 : Span (Good 5 20) 32 34 :=
  checked (ok:=ok 5 20) (start:=32) sound w5p20S32Data (by decide +kernel)

private theorem w5p20 : Row 5 20 :=
  finish (n:=34) (by decide +kernel) (splice 16 w5p20S0 (splice 32 w5p20S16 w5p20S32))

private def w5p21S0Data : List (List Nat) := [[0,9,1],[0,10,5,1],[0,10,2,6,9,1],[0,9,6,7,8,5,1],[0,10,5,8,7,6,9,1],[0,10,2],[0,9,6,2],[0,9,1,5,10,2],[0,10,5,8,7,6,2],[0,9,6,7,8,5,10,2],[0,10,5,8,3],[0,9,6,7,8,3],[0,10,2,6,7,8,3],[0,9,6,2,10,5,8,3],[0,10,5,1,9,6,7,8,3],[0,9,1,5,10,2,6,7,8,3]]
private theorem w5p21S0 : Span (Good 5 21) 0 16 :=
  checked (ok:=ok 5 21) (start:=0) sound w5p21S0Data (by decide +kernel)

private def w5p21S16Data : List (List Nat) := [[0,9,6,7,4],[0,10,5,8,7,4],[0,9,1,5,8,7,4],[0,10,5,1,9,6,7,4],[0,9,6,2,10,5,8,7,4],[0,10,2,6,9,1,5,8,7,4],[1,5,10,2],[1,9,0,10,2],[1,5,8,7,6,2],[1,5,10,0,9,6,2],[1,9,6,7,8,5,10,2],[1,5,8,7,6,9,0,10,2],[1,5,8,3],[1,9,6,7,8,3],[1,9,0,10,5,8,3],[1,5,10,2,6,7,8,3]]
private theorem w5p21S16 : Span (Good 5 21) 16 32 :=
  checked (ok:=ok 5 21) (start:=16) sound w5p21S16Data (by decide +kernel)

private def w5p21S32Data : List (List Nat) := [[1,5,10,0,9,6,7,8,3],[1,5,8,7,4],[1,5,10,2,6,7,4],[1,5,10,0,9,6,7,4],[1,9,6,2,10,5,8,7,4],[2,6,7,8,3],[2,6,9,1,5,8,3],[2,6,9,0,10,5,8,3],[2,10,5,1,9,6,7,8,3],[2,6,7,4],[2,10,5,8,7,4],[2,10,0,9,6,7,4],[2,6,9,1,5,8,7,4],[2,6,9,0,10,5,8,7,4],[3,8,7,4],[3,8,5,1,9,6,7,4]]
private theorem w5p21S32 : Span (Good 5 21) 32 48 :=
  checked (ok:=ok 5 21) (start:=32) sound w5p21S32Data (by decide +kernel)

private def w5p21S48Data : List (List Nat) := [[3,8,5,10,2,6,7,4],[3,8,5,10,0,9,6,7,4],[3,8,5,1,9,0,10,2,6,7,4]]
private theorem w5p21S48 : Span (Good 5 21) 48 51 :=
  checked (ok:=ok 5 21) (start:=48) sound w5p21S48Data (by decide +kernel)

private theorem w5p21 : Row 5 21 :=
  finish (n:=51) (by decide +kernel) (splice 32 (splice 16 w5p21S0 w5p21S16) (splice 48 w5p21S32 w5p21S48))

private def w5p22S0Data : List (List Nat) := [[0,5,9,1],[0,6,8,9,1],[0,6,7,10,5,9,1],[0,5,10,7,6,8,9,1],[0,5,10,2],[0,6,7,10,2],[0,6,8,9,5,10,2],[0,5,9,8,6,7,10,2],[0,6,8,3],[0,5,9,8,3],[0,5,10,7,6,8,3],[0,6,7,10,5,9,8,3],[0,6,7,4],[0,5,10,7,4],[0,5,9,8,6,7,4],[0,6,8,9,5,10,7,4]]
private theorem w5p22S0 : Span (Good 5 22) 0 16 :=
  checked (ok:=ok 5 22) (start:=0) sound w5p22S0Data (by decide +kernel)

private def w5p22S16Data : List (List Nat) := [[1,9,5,10,2],[1,9,8,6,7,10,2],[1,9,5,0,6,7,10,2],[1,9,8,3],[1,9,5,0,6,8,3],[1,9,5,10,7,6,8,3],[1,9,5,10,7,4],[1,9,5,0,6,7,4],[1,9,8,6,0,5,10,7,4],[2,10,5,9,8,3],[2,10,5,0,6,8,3],[2,10,7,6,0,5,9,8,3],[2,10,7,4],[2,10,5,0,6,7,4],[2,10,5,9,8,6,7,4],[3,8,6,7,4]]
private theorem w5p22S16 : Span (Good 5 22) 16 32 :=
  checked (ok:=ok 5 22) (start:=16) sound w5p22S16Data (by decide +kernel)

private def w5p22S32Data : List (List Nat) := [[3,8,9,5,10,7,4],[3,8,6,0,5,10,7,4]]
private theorem w5p22S32 : Span (Good 5 22) 32 34 :=
  checked (ok:=ok 5 22) (start:=32) sound w5p22S32Data (by decide +kernel)

private theorem w5p22 : Row 5 22 :=
  finish (n:=34) (by decide +kernel) (splice 16 w5p22S0 (splice 32 w5p22S16 w5p22S32))

private def w5p23S0Data : List (List Nat) := [[0,5,6,1],[0,7,11,8,6,1],[0,5,9,11,7,10,1],[0,5,6,8,11,7,10,1],[0,7,10,2],[0,5,6,1,10,2],[0,5,9,11,7,10,2],[0,5,6,8,11,7,10,2],[0,5,9,11,8,6,1,10,2],[0,5,6,8,3],[0,5,9,11,8,3],[0,7,10,1,6,8,3],[0,7,11,9,5,6,8,3],[0,5,6,1,10,7,11,8,3],[0,5,9,11,7,10,1,6,8,3],[0,5,9,4]]
private theorem w5p23S0 : Span (Good 5 23) 0 16 :=
  checked (ok:=ok 5 23) (start:=0) sound w5p23S0Data (by decide +kernel)

private def w5p23S16Data : List (List Nat) := [[0,7,11,9,4],[0,5,6,8,11,9,4],[0,7,11,8,6,5,9,4],[0,5,6,1,10,7,11,9,4],[1,10,2],[1,6,8,11,7,10,2],[1,6,5,9,11,7,10,2],[1,6,8,11,9,5,0,7,10,2],[1,6,8,3],[1,10,7,11,8,3],[1,6,5,9,11,8,3],[1,6,5,0,7,11,8,3],[1,10,7,11,9,5,6,8,3],[1,6,5,9,4],[1,6,8,11,9,4],[1,10,7,0,5,9,4]]
private theorem w5p23S16 : Span (Good 5 23) 16 32 :=
  checked (ok:=ok 5 23) (start:=16) sound w5p23S16Data (by decide +kernel)

private def w5p23S32Data : List (List Nat) := [[1,6,5,0,7,11,9,4],[1,10,7,11,8,6,5,9,4],[1,10,7,0,5,6,8,11,9,4],[2,10,7,11,8,3],[2,10,7,0,5,6,8,3],[2,10,7,11,9,5,6,8,3],[2,10,1,6,5,0,7,11,8,3],[2,10,7,11,9,4],[2,10,7,0,5,9,4],[2,10,1,6,5,9,4],[2,10,1,6,8,11,9,4],[2,10,7,11,8,6,5,9,4],[2,10,7,0,5,6,8,11,9,4],[2,10,1,6,8,11,7,0,5,9,4],[3,8,11,9,4],[3,8,6,5,9,4]]
private theorem w5p23S32 : Span (Good 5 23) 32 48 :=
  checked (ok:=ok 5 23) (start:=32) sound w5p23S32Data (by decide +kernel)

private def w5p23S48Data : List (List Nat) := [[3,8,11,7,0,5,9,4],[3,8,6,5,0,7,11,9,4],[3,8,6,1,10,7,11,9,4],[3,8,11,7,10,1,6,5,9,4]]
private theorem w5p23S48 : Span (Good 5 23) 48 52 :=
  checked (ok:=ok 5 23) (start:=48) sound w5p23S48Data (by decide +kernel)

private theorem w5p23 : Row 5 23 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w5p23S0 w5p23S16) (splice 48 w5p23S32 w5p23S48))

theorem w5Group12 : Span (Row 5) 12 24 :=
  (splice 18 (splice 15 (splice 13 (rowUnit 12 w5p12) (splice 14 (rowUnit 13 w5p13) (rowUnit 14 w5p14))) (splice 16 (rowUnit 15 w5p15) (splice 17 (rowUnit 16 w5p16) (rowUnit 17 w5p17)))) (splice 21 (splice 19 (rowUnit 18 w5p18) (splice 20 (rowUnit 19 w5p19) (rowUnit 20 w5p20))) (splice 22 (rowUnit 21 w5p21) (splice 23 (rowUnit 22 w5p22) (rowUnit 23 w5p23)))))

end ErdosGyarfas.Round7Search.Transfer.RouteChecks
