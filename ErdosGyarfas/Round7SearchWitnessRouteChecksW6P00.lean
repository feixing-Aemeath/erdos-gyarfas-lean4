import ErdosGyarfas.Round7SearchWitnessRouteChecksCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open EndRules

private theorem w6p0 : Row 6 0 :=
  empty (by decide +kernel)

private def w6p1S0Data : List (List Nat) := [[3,6,4],[3,6,5],[4,6,5]]
private theorem w6p1S0 : Span (Good 6 1) 0 3 :=
  checked (ok:=ok 6 1) (start:=0) sound w6p1S0Data (by decide +kernel)

private theorem w6p1 : Row 6 1 :=
  finish (n:=3) (by decide +kernel) w6p1S0

private def w6p2S0Data : List (List Nat) := [[2,6,3],[2,6,4],[2,6,5],[3,6,4],[3,6,5],[4,6,5]]
private theorem w6p2S0 : Span (Good 6 2) 0 6 :=
  checked (ok:=ok 6 2) (start:=0) sound w6p2S0Data (by decide +kernel)

private theorem w6p2 : Row 6 2 :=
  finish (n:=6) (by decide +kernel) w6p2S0

private def w6p3S0Data : List (List Nat) := [[1,6,2],[1,6,3],[1,6,4],[1,6,5],[2,6,3],[2,6,4],[2,6,5],[3,6,4],[3,6,5],[4,6,5]]
private theorem w6p3S0 : Span (Good 6 3) 0 10 :=
  checked (ok:=ok 6 3) (start:=0) sound w6p3S0Data (by decide +kernel)

private theorem w6p3 : Row 6 3 :=
  finish (n:=10) (by decide +kernel) w6p3S0

private def w6p4S0Data : List (List Nat) := [[1,6,2],[1,6,3],[1,7,4],[1,7,5],[2,6,3],[2,6,1,7,4],[2,6,1,7,5],[3,6,1,7,4],[3,6,1,7,5],[4,7,5]]
private theorem w6p4S0 : Span (Good 6 4) 0 10 :=
  checked (ok:=ok 6 4) (start:=0) sound w6p4S0Data (by decide +kernel)

private theorem w6p4 : Row 6 4 :=
  finish (n:=10) (by decide +kernel) w6p4S0

private def w6p5S0Data : List (List Nat) := [[0,7,1],[0,7,2],[0,6,3],[0,6,4],[0,6,5],[1,7,2],[1,7,0,6,3],[1,7,0,6,4],[1,7,0,6,5],[2,7,0,6,3],[2,7,0,6,4],[2,7,0,6,5],[3,6,4],[3,6,5],[4,6,5]]
private theorem w6p5S0 : Span (Good 6 5) 0 15 :=
  checked (ok:=ok 6 5) (start:=0) sound w6p5S0Data (by decide +kernel)

private theorem w6p5 : Row 6 5 :=
  finish (n:=15) (by decide +kernel) w6p5S0

private def w6p6S0Data : List (List Nat) := [[0,6,1],[0,6,2],[1,6,2],[3,7,4],[3,7,5],[4,7,5]]
private theorem w6p6S0 : Span (Good 6 6) 0 6 :=
  checked (ok:=ok 6 6) (start:=0) sound w6p6S0Data (by decide +kernel)

private theorem w6p6 : Row 6 6 :=
  finish (n:=6) (by decide +kernel) w6p6S0

private def w6p7S0Data : List (List Nat) := [[2,6,3],[2,6,7,4],[2,6,7,5],[3,6,7,4],[3,6,7,5],[4,7,5]]
private theorem w6p7S0 : Span (Good 6 7) 0 6 :=
  checked (ok:=ok 6 7) (start:=0) sound w6p7S0Data (by decide +kernel)

private theorem w6p7 : Row 6 7 :=
  finish (n:=6) (by decide +kernel) w6p7S0

private def w6p8S0Data : List (List Nat) := [[1,7,2],[1,7,6,3],[1,7,6,4],[1,7,6,5],[2,7,6,3],[2,7,6,4],[2,7,6,5],[3,6,4],[3,6,5],[4,6,5]]
private theorem w6p8S0 : Span (Good 6 8) 0 10 :=
  checked (ok:=ok 6 8) (start:=0) sound w6p8S0Data (by decide +kernel)

private theorem w6p8 : Row 6 8 :=
  finish (n:=10) (by decide +kernel) w6p8S0

private def w6p9S0Data : List (List Nat) := [[1,8,2],[1,6,7,2],[1,6,3],[1,8,2,7,6,3],[1,6,7,4],[1,8,2,7,4],[1,8,5],[1,6,7,2,8,5],[2,7,6,3],[2,8,1,6,3],[2,7,4],[2,8,1,6,7,4],[2,8,5],[2,7,6,1,8,5],[3,6,7,4],[3,6,1,8,2,7,4]]
private theorem w6p9S0 : Span (Good 6 9) 0 16 :=
  checked (ok:=ok 6 9) (start:=0) sound w6p9S0Data (by decide +kernel)

private def w6p9S16Data : List (List Nat) := [[3,6,1,8,5],[3,6,7,2,8,5],[4,7,2,8,5],[4,7,6,1,8,5]]
private theorem w6p9S16 : Span (Good 6 9) 16 20 :=
  checked (ok:=ok 6 9) (start:=16) sound w6p9S16Data (by decide +kernel)

private theorem w6p9 : Row 6 9 :=
  finish (n:=20) (by decide +kernel) (splice 16 w6p9S0 w6p9S16)

private def w6p10S0Data : List (List Nat) := [[0,6,1],[0,7,2,8,1],[0,7,2],[0,6,1,8,2],[0,6,3],[0,7,2,8,1,6,3],[0,7,4],[0,6,1,8,2,7,4],[0,6,1,8,5],[0,7,2,8,5],[1,8,2],[1,6,0,7,2],[1,6,3],[1,8,2,7,0,6,3],[1,6,0,7,4],[1,8,2,7,4]]
private theorem w6p10S0 : Span (Good 6 10) 0 16 :=
  checked (ok:=ok 6 10) (start:=0) sound w6p10S0Data (by decide +kernel)

private def w6p10S16Data : List (List Nat) := [[1,8,5],[1,6,0,7,2,8,5],[2,7,0,6,3],[2,8,1,6,3],[2,7,4],[2,8,1,6,0,7,4],[2,8,5],[2,7,0,6,1,8,5],[3,6,0,7,4],[3,6,1,8,2,7,4],[3,6,1,8,5],[3,6,0,7,2,8,5],[4,7,2,8,5],[4,7,0,6,1,8,5]]
private theorem w6p10S16 : Span (Good 6 10) 16 30 :=
  checked (ok:=ok 6 10) (start:=16) sound w6p10S16Data (by decide +kernel)

private theorem w6p10 : Row 6 10 :=
  finish (n:=30) (by decide +kernel) (splice 16 w6p10S0 w6p10S16)

private def w6p11S0Data : List (List Nat) := [[0,8,1],[0,6,7,1],[0,6,7,2],[0,8,1,7,2],[0,8,3],[0,6,7,1,8,3],[0,6,4],[0,8,1,7,6,4],[0,6,5],[0,8,1,7,6,5],[1,7,2],[1,8,0,6,7,2],[1,8,3],[1,7,6,0,8,3],[1,7,6,4],[1,8,0,6,4]]
private theorem w6p11S0 : Span (Good 6 11) 0 16 :=
  checked (ok:=ok 6 11) (start:=0) sound w6p11S0Data (by decide +kernel)

private def w6p11S16Data : List (List Nat) := [[1,7,6,5],[1,8,0,6,5],[2,7,1,8,3],[2,7,6,0,8,3],[2,7,6,4],[2,7,1,8,0,6,4],[2,7,6,5],[2,7,1,8,0,6,5],[3,8,0,6,4],[3,8,1,7,6,4],[3,8,0,6,5],[3,8,1,7,6,5],[4,6,5]]
private theorem w6p11S16 : Span (Good 6 11) 16 29 :=
  checked (ok:=ok 6 11) (start:=16) sound w6p11S16Data (by decide +kernel)

private theorem w6p11 : Row 6 11 :=
  finish (n:=29) (by decide +kernel) (splice 16 w6p11S0 w6p11S16)

theorem w6Group0 : Span (Row 6) 0 12 :=
  (splice 6 (splice 3 (splice 1 (rowUnit 0 w6p0) (splice 2 (rowUnit 1 w6p1) (rowUnit 2 w6p2))) (splice 4 (rowUnit 3 w6p3) (splice 5 (rowUnit 4 w6p4) (rowUnit 5 w6p5)))) (splice 9 (splice 7 (rowUnit 6 w6p6) (splice 8 (rowUnit 7 w6p7) (rowUnit 8 w6p8))) (splice 10 (rowUnit 9 w6p9) (splice 11 (rowUnit 10 w6p10) (rowUnit 11 w6p11)))))

end ErdosGyarfas.Round7Search.Transfer.RouteChecks
