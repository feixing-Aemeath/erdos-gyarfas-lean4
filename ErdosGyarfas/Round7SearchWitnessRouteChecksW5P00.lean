import ErdosGyarfas.Round7SearchWitnessRouteChecksCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open EndRules

private theorem w5p0 : Row 5 0 :=
  empty (by decide +kernel)

private def w5p1S0Data : List (List Nat) := [[2,5,3],[2,5,4],[3,5,4]]
private theorem w5p1S0 : Span (Good 5 1) 0 3 :=
  checked (ok:=ok 5 1) (start:=0) sound w5p1S0Data (by decide +kernel)

private theorem w5p1 : Row 5 1 :=
  finish (n:=3) (by decide +kernel) w5p1S0

private def w5p2S0Data : List (List Nat) := [[1,5,2],[1,5,3],[1,5,4],[2,5,3],[2,5,4],[3,5,4]]
private theorem w5p2S0 : Span (Good 5 2) 0 6 :=
  checked (ok:=ok 5 2) (start:=0) sound w5p2S0Data (by decide +kernel)

private theorem w5p2 : Row 5 2 :=
  finish (n:=6) (by decide +kernel) w5p2S0

private def w5p3S0Data : List (List Nat) := [[0,5,1],[0,5,2],[0,5,3],[0,5,4],[1,5,2],[1,5,3],[1,5,4],[2,5,3],[2,5,4],[3,5,4]]
private theorem w5p3S0 : Span (Good 5 3) 0 10 :=
  checked (ok:=ok 5 3) (start:=0) sound w5p3S0Data (by decide +kernel)

private theorem w5p3 : Row 5 3 :=
  finish (n:=10) (by decide +kernel) w5p3S0

private def w5p4S0Data : List (List Nat) := [[0,6,1],[0,6,2],[0,5,3],[0,5,4],[1,6,2],[1,6,0,5,3],[1,6,0,5,4],[2,6,0,5,3],[2,6,0,5,4],[3,5,4]]
private theorem w5p4S0 : Span (Good 5 4) 0 10 :=
  checked (ok:=ok 5 4) (start:=0) sound w5p4S0Data (by decide +kernel)

private theorem w5p4 : Row 5 4 :=
  finish (n:=10) (by decide +kernel) w5p4S0

private def w5p5S0Data : List (List Nat) := [[1,6,2],[1,6,5,3],[1,6,5,4],[2,6,5,3],[2,6,5,4],[3,5,4]]
private theorem w5p5S0 : Span (Good 5 5) 0 6 :=
  checked (ok:=ok 5 5) (start:=0) sound w5p5S0Data (by decide +kernel)

private theorem w5p5 : Row 5 5 :=
  finish (n:=6) (by decide +kernel) w5p5S0

private def w5p6S0Data : List (List Nat) := [[0,5,1],[0,5,2],[0,5,6,3],[0,5,6,4],[1,5,2],[1,5,6,3],[1,5,6,4],[2,5,6,3],[2,5,6,4],[3,6,4]]
private theorem w5p6S0 : Span (Good 5 6) 0 10 :=
  checked (ok:=ok 5 6) (start:=0) sound w5p6S0Data (by decide +kernel)

private theorem w5p6 : Row 5 6 :=
  finish (n:=10) (by decide +kernel) w5p6S0

private def w5p7S0Data : List (List Nat) := [[0,5,6,1],[0,5,6,2],[0,5,7,3],[0,5,7,4],[1,6,2],[1,6,5,7,3],[1,6,5,7,4],[2,6,5,7,3],[2,6,5,7,4],[3,7,4]]
private theorem w5p7S0 : Span (Good 5 7) 0 10 :=
  checked (ok:=ok 5 7) (start:=0) sound w5p7S0Data (by decide +kernel)

private theorem w5p7 : Row 5 7 :=
  finish (n:=10) (by decide +kernel) w5p7S0

private def w5p8S0Data : List (List Nat) := [[0,7,1],[0,6,5,1],[0,7,2],[0,6,5,1,7,2],[0,6,3],[0,7,1,5,6,3],[0,6,5,4],[0,7,1,5,4],[1,7,2],[1,5,6,0,7,2],[1,5,6,3],[1,7,0,6,3],[1,5,4],[1,7,0,6,5,4],[2,7,0,6,3],[2,7,1,5,6,3]]
private theorem w5p8S0 : Span (Good 5 8) 0 16 :=
  checked (ok:=ok 5 8) (start:=0) sound w5p8S0Data (by decide +kernel)

private def w5p8S16Data : List (List Nat) := [[2,7,1,5,4],[2,7,0,6,5,4],[3,6,5,4],[3,6,0,7,1,5,4]]
private theorem w5p8S16 : Span (Good 5 8) 16 20 :=
  checked (ok:=ok 5 8) (start:=16) sound w5p8S16Data (by decide +kernel)

private theorem w5p8 : Row 5 8 :=
  finish (n:=20) (by decide +kernel) (splice 16 w5p8S0 w5p8S16)

private def w5p9S0Data : List (List Nat) := [[0,7,1],[0,8,5,6,7,1],[0,8,2],[0,7,6,5,8,2],[0,7,6,3],[0,8,5,6,3],[0,8,5,4],[0,7,6,5,4],[1,7,0,8,2],[1,7,6,5,8,2],[1,7,6,3],[1,7,0,8,5,6,3],[1,7,6,5,4],[1,7,0,8,5,4],[2,8,5,6,3],[2,8,0,7,6,3]]
private theorem w5p9S0 : Span (Good 5 9) 0 16 :=
  checked (ok:=ok 5 9) (start:=0) sound w5p9S0Data (by decide +kernel)

private def w5p9S16Data : List (List Nat) := [[2,8,5,4],[2,8,0,7,6,5,4],[3,6,5,4],[3,6,7,0,8,5,4]]
private theorem w5p9S16 : Span (Good 5 9) 16 20 :=
  checked (ok:=ok 5 9) (start:=16) sound w5p9S16Data (by decide +kernel)

private theorem w5p9 : Row 5 9 :=
  finish (n:=20) (by decide +kernel) (splice 16 w5p9S0 w5p9S16)

private def w5p10S0Data : List (List Nat) := [[0,8,1],[0,5,6,1],[0,5,7,2,8,1],[0,8,2,7,5,6,1],[0,8,2],[0,5,7,2],[0,5,6,1,8,2],[0,8,1,6,5,7,2],[0,5,6,3],[0,8,1,6,3],[0,8,2,7,5,6,3],[0,5,7,2,8,1,6,3],[0,5,7,4],[0,8,2,7,4],[0,8,1,6,5,7,4],[0,5,6,1,8,2,7,4]]
private theorem w5p10S0 : Span (Good 5 10) 0 16 :=
  checked (ok:=ok 5 10) (start:=0) sound w5p10S0Data (by decide +kernel)

private def w5p10S16Data : List (List Nat) := [[1,8,2],[1,6,5,7,2],[1,6,5,0,8,2],[1,6,3],[1,8,0,5,6,3],[1,8,2,7,5,6,3],[1,6,5,7,4],[1,8,0,5,7,4],[1,6,5,0,8,2,7,4],[2,7,5,6,3],[2,8,0,5,6,3],[2,7,5,0,8,1,6,3],[2,7,4],[2,8,0,5,7,4],[2,8,1,6,5,7,4],[3,6,5,7,4]]
private theorem w5p10S16 : Span (Good 5 10) 16 32 :=
  checked (ok:=ok 5 10) (start:=16) sound w5p10S16Data (by decide +kernel)

private def w5p10S32Data : List (List Nat) := [[3,6,1,8,2,7,4],[3,6,1,8,0,5,7,4],[3,6,5,0,8,2,7,4]]
private theorem w5p10S32 : Span (Good 5 10) 32 35 :=
  checked (ok:=ok 5 10) (start:=32) sound w5p10S32Data (by decide +kernel)

private theorem w5p10 : Row 5 10 :=
  finish (n:=35) (by decide +kernel) (splice 16 w5p10S0 (splice 32 w5p10S16 w5p10S32))

private def w5p11S0Data : List (List Nat) := [[0,7,1],[0,8,5,1],[0,8,2,6,7,1],[0,7,6,2,8,5,1],[0,8,2],[0,7,6,2],[0,7,1,5,8,2],[0,8,5,1,7,6,2],[0,7,6,3],[0,8,2,6,3],[0,8,5,1,7,6,3],[0,7,1,5,8,2,6,3],[0,8,5,4],[0,7,1,5,4],[0,7,6,2,8,5,4],[0,8,2,6,7,1,5,4]]
private theorem w5p11S0 : Span (Good 5 11) 0 16 :=
  checked (ok:=ok 5 11) (start:=0) sound w5p11S0Data (by decide +kernel)

private def w5p11S16Data : List (List Nat) := [[1,5,8,2],[1,7,0,8,2],[1,5,8,0,7,6,2],[1,7,6,3],[1,5,8,2,6,3],[1,5,8,0,7,6,3],[1,5,4],[1,7,0,8,5,4],[1,7,6,2,8,5,4],[2,6,3],[2,8,0,7,6,3],[2,8,5,1,7,6,3],[2,8,5,4],[2,6,7,1,5,4],[2,6,7,0,8,5,4],[3,6,7,1,5,4]]
private theorem w5p11S16 : Span (Good 5 11) 16 32 :=
  checked (ok:=ok 5 11) (start:=16) sound w5p11S16Data (by decide +kernel)

private def w5p11S32Data : List (List Nat) := [[3,6,2,8,5,4],[3,6,7,0,8,5,4],[3,6,2,8,0,7,1,5,4]]
private theorem w5p11S32 : Span (Good 5 11) 32 35 :=
  checked (ok:=ok 5 11) (start:=32) sound w5p11S32Data (by decide +kernel)

private theorem w5p11 : Row 5 11 :=
  finish (n:=35) (by decide +kernel) (splice 16 w5p11S0 (splice 32 w5p11S16 w5p11S32))

theorem w5Group0 : Span (Row 5) 0 12 :=
  (splice 6 (splice 3 (splice 1 (rowUnit 0 w5p0) (splice 2 (rowUnit 1 w5p1) (rowUnit 2 w5p2))) (splice 4 (rowUnit 3 w5p3) (splice 5 (rowUnit 4 w5p4) (rowUnit 5 w5p5)))) (splice 9 (splice 7 (rowUnit 6 w5p6) (splice 8 (rowUnit 7 w5p7) (rowUnit 8 w5p8))) (splice 10 (rowUnit 9 w5p9) (splice 11 (rowUnit 10 w5p10) (rowUnit 11 w5p11)))))

end ErdosGyarfas.Round7Search.Transfer.RouteChecks
