import ErdosGyarfas.Round7SearchWitnessRouteChecksCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.RouteChecks
open EndRules

private def w6p24S0Data : List (List Nat) := [[0,8,7,1],[0,8,7,2],[0,9,6,1,7,2],[0,9,6,3],[0,8,7,1,6,3],[0,8,4],[0,9,6,1,7,8,4],[0,9,5],[0,8,7,1,6,9,5],[1,7,2],[1,6,9,0,8,7,2],[1,6,3],[1,7,8,0,9,6,3],[1,7,8,4],[1,6,9,0,8,4],[1,6,9,5]]
private theorem w6p24S0 : Span (Good 6 24) 0 16 :=
  checked (ok:=ok 6 24) (start:=0) sound w6p24S0Data (by decide +kernel)

private def w6p24S16Data : List (List Nat) := [[1,7,8,0,9,5],[2,7,1,6,3],[2,7,8,0,9,6,3],[2,7,8,4],[2,7,1,6,9,0,8,4],[2,7,8,0,9,5],[2,7,1,6,9,5],[3,6,9,0,8,4],[3,6,1,7,8,4],[3,6,9,5],[3,6,1,7,8,0,9,5],[4,8,0,9,5],[4,8,7,1,6,9,5]]
private theorem w6p24S16 : Span (Good 6 24) 16 29 :=
  checked (ok:=ok 6 24) (start:=16) sound w6p24S16Data (by decide +kernel)

private theorem w6p24 : Row 6 24 :=
  finish (n:=29) (by decide +kernel) (splice 16 w6p24S0 w6p24S16)

private def w6p25S0Data : List (List Nat) := [[0,7,1],[0,8,9,1],[0,7,6,2,9,1],[0,8,9,2,6,7,1],[0,7,6,2],[0,7,1,9,2],[0,8,9,1,7,6,2],[0,8,3],[0,7,1,9,8,3],[0,7,6,2,9,8,3],[0,7,6,4],[0,8,9,2,6,4],[0,8,9,1,7,6,4],[0,7,6,5],[0,8,9,2,6,5],[0,8,9,1,7,6,5]]
private theorem w6p25S0 : Span (Good 6 25) 0 16 :=
  checked (ok:=ok 6 25) (start:=0) sound w6p25S0Data (by decide +kernel)

private def w6p25S16Data : List (List Nat) := [[1,9,2],[1,7,6,2],[1,7,0,8,9,2],[1,9,8,0,7,6,2],[1,9,8,3],[1,7,0,8,3],[1,7,6,2,9,8,3],[1,9,2,6,7,0,8,3],[1,7,6,4],[1,9,2,6,4],[1,9,8,0,7,6,4],[1,7,0,8,9,2,6,4],[1,7,6,5],[1,9,2,6,5],[1,9,8,0,7,6,5],[1,7,0,8,9,2,6,5]]
private theorem w6p25S16 : Span (Good 6 25) 16 32 :=
  checked (ok:=ok 6 25) (start:=16) sound w6p25S16Data (by decide +kernel)

private def w6p25S32Data : List (List Nat) := [[2,9,8,3],[2,6,7,0,8,3],[2,6,7,1,9,8,3],[2,6,4],[2,9,1,7,6,4],[2,9,8,0,7,6,4],[2,6,5],[2,9,1,7,6,5],[2,9,8,0,7,6,5],[3,8,0,7,6,4],[3,8,9,2,6,4],[3,8,9,1,7,6,4],[3,8,0,7,1,9,2,6,4],[3,8,0,7,6,5],[3,8,9,2,6,5],[3,8,9,1,7,6,5]]
private theorem w6p25S32 : Span (Good 6 25) 32 48 :=
  checked (ok:=ok 6 25) (start:=32) sound w6p25S32Data (by decide +kernel)

private def w6p25S48Data : List (List Nat) := [[3,8,0,7,1,9,2,6,5],[4,6,5]]
private theorem w6p25S48 : Span (Good 6 25) 48 50 :=
  checked (ok:=ok 6 25) (start:=48) sound w6p25S48Data (by decide +kernel)

private theorem w6p25 : Row 6 25 :=
  finish (n:=50) (by decide +kernel) (splice 32 (splice 16 w6p25S0 w6p25S16) (splice 48 w6p25S32 w6p25S48))

private def w6p26S0Data : List (List Nat) := [[1,9,7,2],[1,8,6,7,2],[1,8,6,3],[1,9,7,6,3],[1,8,4],[1,9,7,6,8,4],[1,9,5],[1,8,6,7,9,5],[2,7,6,3],[2,7,9,1,8,6,3],[2,7,6,8,4],[2,7,9,1,8,4],[2,7,9,5],[2,7,6,8,1,9,5],[3,6,8,4],[3,6,7,9,1,8,4]]
private theorem w6p26S0 : Span (Good 6 26) 0 16 :=
  checked (ok:=ok 6 26) (start:=0) sound w6p26S0Data (by decide +kernel)

private def w6p26S16Data : List (List Nat) := [[3,6,7,9,5],[3,6,8,1,9,5],[4,8,1,9,5],[4,8,6,7,9,5]]
private theorem w6p26S16 : Span (Good 6 26) 16 20 :=
  checked (ok:=ok 6 26) (start:=16) sound w6p26S16Data (by decide +kernel)

private theorem w6p26 : Row 6 26 :=
  finish (n:=20) (by decide +kernel) (splice 16 w6p26S0 w6p26S16)

private def w6p27S0Data : List (List Nat) := [[0,6,8,1],[0,10,2,8,1],[0,10,5,9,1],[0,6,7,5,9,1],[0,10,5,7,6,8,1],[0,6,7,5,10,2,8,1],[0,10,2,8,6,7,5,9,1],[0,10,2],[0,6,8,2],[0,6,7,5,10,2],[0,10,5,7,6,8,2],[0,6,7,5,9,1,8,2],[0,10,5,9,3],[0,6,8,1,9,3],[0,6,7,5,9,3],[0,10,2,8,1,9,3]]
private theorem w6p27S0 : Span (Good 6 27) 0 16 :=
  checked (ok:=ok 6 27) (start:=0) sound w6p27S0Data (by decide +kernel)

private def w6p27S16Data : List (List Nat) := [[0,6,8,2,10,5,9,3],[0,10,5,7,6,8,1,9,3],[0,10,2,8,6,7,5,9,3],[0,6,7,5,10,2,8,1,9,3],[0,6,7,4],[0,10,5,7,4],[0,10,2,8,6,7,4],[0,6,8,1,9,5,7,4],[0,6,8,2,10,5,7,4],[0,10,5,9,1,8,6,7,4],[0,10,5],[0,6,7,5],[0,6,8,1,9,5],[0,6,8,2,10,5],[0,10,2,8,6,7,5],[1,8,2]]
private theorem w6p27S16 : Span (Good 6 27) 16 32 :=
  checked (ok:=ok 6 27) (start:=16) sound w6p27S16Data (by decide +kernel)

private def w6p27S32Data : List (List Nat) := [[1,9,5,10,2],[1,8,6,0,10,2],[1,8,6,7,5,10,2],[1,9,5,7,6,0,10,2],[1,9,3],[1,8,6,7,5,9,3],[1,8,6,0,10,5,9,3],[1,8,2,10,0,6,7,5,9,3],[1,8,6,7,4],[1,8,2,10,5,7,4],[1,8,2,10,0,6,7,4],[1,8,6,0,10,5,7,4],[1,9,5,10,2,8,6,7,4],[1,9,5],[1,8,6,7,5],[1,8,6,0,10,5]]
private theorem w6p27S32 : Span (Good 6 27) 32 48 :=
  checked (ok:=ok 6 27) (start:=32) sound w6p27S32Data (by decide +kernel)

private def w6p27S48Data : List (List Nat) := [[1,8,2,10,0,6,7,5],[2,8,1,9,3],[2,10,5,9,3],[2,8,6,7,5,9,3],[2,10,0,6,8,1,9,3],[2,8,6,0,10,5,9,3],[2,10,5,7,6,8,1,9,3],[2,8,6,7,4],[2,10,0,6,7,4],[2,8,1,9,5,7,4],[2,8,6,0,10,5,7,4],[2,10,5,9,1,8,6,7,4],[2,8,1,9,5,10,0,6,7,4],[2,10,5],[2,8,6,7,5],[2,8,6,0,10,5]]
private theorem w6p27S48 : Span (Good 6 27) 48 64 :=
  checked (ok:=ok 6 27) (start:=48) sound w6p27S48Data (by decide +kernel)

private def w6p27S64Data : List (List Nat) := [[2,10,0,6,8,1,9,5],[3,9,5,7,4],[3,9,1,8,6,7,4],[3,9,5,10,0,6,7,4],[3,9,5,10,2,8,6,7,4],[3,9,1,8,2,10,0,6,7,4],[3,9,1,8,6,0,10,5,7,4],[3,9,5],[3,9,1,8,6,7,5],[3,9,1,8,6,0,10,5],[3,9,1,8,2,10,0,6,7,5],[4,7,5],[4,7,6,0,10,5],[4,7,6,8,1,9,5],[4,7,6,8,2,10,5],[4,7,6,0,10,2,8,1,9,5]]
private theorem w6p27S64 : Span (Good 6 27) 64 80 :=
  checked (ok:=ok 6 27) (start:=64) sound w6p27S64Data (by decide +kernel)

private theorem w6p27 : Row 6 27 :=
  finish (n:=80) (by decide +kernel) (splice 32 (splice 16 w6p27S0 w6p27S16) (splice 48 w6p27S32 (splice 64 w6p27S48 w6p27S64)))

private def w6p28S0Data : List (List Nat) := [[0,7,8,1],[0,7,6,9,1],[0,10,2,9,6,7,8,1],[0,10,2],[0,7,6,9,2],[0,7,8,1,9,2],[0,7,8,3],[0,7,6,9,1,8,3],[0,10,2,9,6,7,8,3],[0,10,4],[0,7,6,9,2,10,4],[0,7,8,1,9,2,10,4],[0,7,6,5],[0,10,2,9,6,5],[0,7,8,1,9,6,5],[0,10,2,9,1,8,7,6,5]]
private theorem w6p28S0 : Span (Good 6 28) 0 16 :=
  checked (ok:=ok 6 28) (start:=0) sound w6p28S0Data (by decide +kernel)

private def w6p28S16Data : List (List Nat) := [[1,9,2],[1,8,7,6,9,2],[1,9,6,7,0,10,2],[1,8,3],[1,9,6,7,8,3],[1,9,2,10,0,7,8,3],[1,9,2,10,4],[1,8,7,0,10,4],[1,9,6,7,0,10,4],[1,8,7,6,9,2,10,4],[1,9,6,5],[1,8,7,6,5],[1,9,2,10,0,7,6,5],[1,8,7,0,10,2,9,6,5],[2,9,1,8,3],[2,9,6,7,8,3]]
private theorem w6p28S16 : Span (Good 6 28) 16 32 :=
  checked (ok:=ok 6 28) (start:=16) sound w6p28S16Data (by decide +kernel)

private def w6p28S32Data : List (List Nat) := [[2,10,0,7,6,9,1,8,3],[2,10,4],[2,9,6,7,0,10,4],[2,9,1,8,7,0,10,4],[2,9,6,5],[2,10,0,7,6,5],[2,9,1,8,7,6,5],[2,10,0,7,8,1,9,6,5],[3,8,7,0,10,4],[3,8,1,9,2,10,4],[3,8,7,6,9,2,10,4],[3,8,1,9,6,7,0,10,4],[3,8,7,6,5],[3,8,1,9,6,5],[3,8,7,0,10,2,9,6,5],[3,8,1,9,2,10,0,7,6,5]]
private theorem w6p28S32 : Span (Good 6 28) 32 48 :=
  checked (ok:=ok 6 28) (start:=32) sound w6p28S32Data (by decide +kernel)

private def w6p28S48Data : List (List Nat) := [[4,10,0,7,6,5],[4,10,2,9,6,5],[4,10,0,7,8,1,9,6,5],[4,10,2,9,1,8,7,6,5]]
private theorem w6p28S48 : Span (Good 6 28) 48 52 :=
  checked (ok:=ok 6 28) (start:=48) sound w6p28S48Data (by decide +kernel)

private theorem w6p28 : Row 6 28 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w6p28S0 w6p28S16) (splice 48 w6p28S32 w6p28S48))

private def w6p29S0Data : List (List Nat) := [[0,8,1],[0,9,2,10,1],[0,9,6,7,8,1],[0,8,7,6,9,2,10,1],[0,9,2],[0,8,1,10,2],[0,8,7,6,9,2],[0,9,6,7,8,1,10,2],[0,8,1,10,3],[0,9,2,10,3],[0,9,6,7,8,1,10,3],[0,8,7,6,9,2,10,3],[0,9,6,4],[0,8,7,6,4],[0,8,1,10,2,9,6,4],[0,9,2,10,1,8,7,6,4]]
private theorem w6p29S0 : Span (Good 6 29) 0 16 :=
  checked (ok:=ok 6 29) (start:=0) sound w6p29S0Data (by decide +kernel)

private def w6p29S16Data : List (List Nat) := [[0,8,7,5],[0,9,6,7,5],[0,9,2,10,1,8,7,5],[0,8,1,10,2,9,6,7,5],[1,10,2],[1,8,0,9,2],[1,8,7,6,9,2],[1,10,3],[1,8,0,9,2,10,3],[1,8,7,6,9,2,10,3],[1,8,7,6,4],[1,8,0,9,6,4],[1,10,2,9,6,4],[1,10,2,9,0,8,7,6,4],[1,8,7,5],[1,8,0,9,6,7,5]]
private theorem w6p29S16 : Span (Good 6 29) 16 32 :=
  checked (ok:=ok 6 29) (start:=16) sound w6p29S16Data (by decide +kernel)

private def w6p29S32Data : List (List Nat) := [[1,10,2,9,6,7,5],[1,10,2,9,0,8,7,5],[2,10,3],[2,9,0,8,1,10,3],[2,9,6,7,8,1,10,3],[2,9,6,4],[2,9,0,8,7,6,4],[2,10,1,8,7,6,4],[2,10,1,8,0,9,6,4],[2,9,6,7,5],[2,9,0,8,7,5],[2,10,1,8,7,5],[2,10,1,8,0,9,6,7,5],[3,10,2,9,6,4],[3,10,1,8,7,6,4],[3,10,1,8,0,9,6,4]]
private theorem w6p29S32 : Span (Good 6 29) 32 48 :=
  checked (ok:=ok 6 29) (start:=32) sound w6p29S32Data (by decide +kernel)

private def w6p29S48Data : List (List Nat) := [[3,10,2,9,0,8,7,6,4],[3,10,1,8,7,5],[3,10,2,9,6,7,5],[3,10,2,9,0,8,7,5],[3,10,1,8,0,9,6,7,5],[4,6,7,5],[4,6,9,0,8,7,5],[4,6,9,2,10,1,8,7,5]]
private theorem w6p29S48 : Span (Good 6 29) 48 56 :=
  checked (ok:=ok 6 29) (start:=48) sound w6p29S48Data (by decide +kernel)

private theorem w6p29 : Row 6 29 :=
  finish (n:=56) (by decide +kernel) (splice 32 (splice 16 w6p29S0 w6p29S16) (splice 48 w6p29S32 w6p29S48))

private def w6p30S0Data : List (List Nat) := [[0,7,6,1],[0,10,5,9,6,1],[0,7,8,5,9,6,1],[0,10,2],[0,7,8,5,10,2],[0,7,6,9,5,10,2],[0,7,8,3],[0,10,5,8,3],[0,7,6,9,5,8,3],[0,10,5,9,6,7,8,3],[0,7,6,9,4],[0,7,8,5,9,4],[0,10,5,8,7,6,9,4],[0,10,5],[0,7,8,5],[0,7,6,9,5]]
private theorem w6p30S0 : Span (Good 6 30) 0 16 :=
  checked (ok:=ok 6 30) (start:=0) sound w6p30S0Data (by decide +kernel)

private def w6p30S16Data : List (List Nat) := [[1,6,7,0,10,2],[1,6,9,5,10,2],[1,6,7,8,5,10,2],[1,6,9,5,8,7,0,10,2],[1,6,7,8,3],[1,6,9,5,8,3],[1,6,7,0,10,5,8,3],[1,6,9,5,10,0,7,8,3],[1,6,9,4],[1,6,7,8,5,9,4],[1,6,7,0,10,5,9,4],[1,6,9,5],[1,6,7,8,5],[1,6,7,0,10,5],[2,10,5,8,3],[2,10,0,7,8,3]]
private theorem w6p30S16 : Span (Good 6 30) 16 32 :=
  checked (ok:=ok 6 30) (start:=16) sound w6p30S16Data (by decide +kernel)

private def w6p30S32Data : List (List Nat) := [[2,10,5,9,6,7,8,3],[2,10,0,7,6,9,5,8,3],[2,10,5,9,4],[2,10,0,7,6,9,4],[2,10,5,8,7,6,9,4],[2,10,5],[2,10,0,7,8,5],[2,10,0,7,6,9,5],[3,8,5,9,4],[3,8,7,6,9,4],[3,8,7,0,10,5,9,4],[3,8,5,10,0,7,6,9,4],[3,8,5],[3,8,7,6,9,5],[4,9,5],[4,9,6,7,8,5]]
private theorem w6p30S32 : Span (Good 6 30) 32 48 :=
  checked (ok:=ok 6 30) (start:=32) sound w6p30S32Data (by decide +kernel)

private def w6p30S48Data : List (List Nat) := [[4,9,6,7,0,10,5]]
private theorem w6p30S48 : Span (Good 6 30) 48 49 :=
  checked (ok:=ok 6 30) (start:=48) sound w6p30S48Data (by decide +kernel)

private theorem w6p30 : Row 6 30 :=
  finish (n:=49) (by decide +kernel) (splice 32 (splice 16 w6p30S0 w6p30S16) (splice 48 w6p30S32 w6p30S48))

private def w6p31S0Data : List (List Nat) := [[1,6,8,2],[1,6,7,4,10,2],[1,6,7,3,9,10,2],[1,9,10,4,7,6,8,2],[1,9,3],[1,6,7,3],[1,9,10,4,7,3],[1,6,8,2,10,9,3],[1,6,7,4,10,9,3],[1,9,10,2,8,6,7,3],[1,6,7,4],[1,9,3,7,4],[1,6,8,2,10,4],[1,6,7,3,9,10,4],[1,9,10,2,8,6,7,4],[1,6,8,2,10,9,3,7,4]]
private theorem w6p31S0 : Span (Good 6 31) 0 16 :=
  checked (ok:=ok 6 31) (start:=0) sound w6p31S0Data (by decide +kernel)

private def w6p31S16Data : List (List Nat) := [[1,6,8,5],[1,9,10,2,8,5],[1,9,3,7,6,8,5],[1,9,10,4,7,6,8,5],[1,6,7,3,9,10,2,8,5],[2,10,9,3],[2,8,6,7,3],[2,8,6,1,9,3],[2,10,9,1,6,7,3],[2,8,6,7,4,10,9,3],[2,8,6,1,9,10,4,7,3],[2,10,4],[2,8,6,7,4],[2,10,9,3,7,4],[2,8,6,1,9,10,4],[2,8,6,7,3,9,10,4]]
private theorem w6p31S16 : Span (Good 6 31) 16 32 :=
  checked (ok:=ok 6 31) (start:=16) sound w6p31S16Data (by decide +kernel)

private def w6p31S32Data : List (List Nat) := [[2,8,5],[2,10,9,1,6,8,5],[2,10,4,7,6,8,5],[2,10,9,3,7,6,8,5],[2,10,4,7,3,9,1,6,8,5],[3,7,4],[3,9,10,4],[3,9,1,6,7,4],[3,7,6,1,9,10,4],[3,7,6,8,2,10,4],[3,9,10,2,8,6,7,4],[3,7,6,8,5],[3,9,1,6,8,5],[3,9,10,2,8,5],[3,7,4,10,2,8,5],[3,9,10,4,7,6,8,5]]
private theorem w6p31S32 : Span (Good 6 31) 32 48 :=
  checked (ok:=ok 6 31) (start:=32) sound w6p31S32Data (by decide +kernel)

private def w6p31S48Data : List (List Nat) := [[3,7,6,1,9,10,2,8,5],[3,7,4,10,9,1,6,8,5],[3,9,1,6,7,4,10,2,8,5],[4,7,6,8,5],[4,10,9,1,6,8,5],[4,10,9,3,7,6,8,5],[4,7,6,1,9,10,2,8,5]]
private theorem w6p31S48 : Span (Good 6 31) 48 55 :=
  checked (ok:=ok 6 31) (start:=48) sound w6p31S48Data (by decide +kernel)

private theorem w6p31 : Row 6 31 :=
  finish (n:=55) (by decide +kernel) (splice 32 (splice 16 w6p31S0 w6p31S16) (splice 48 w6p31S32 w6p31S48))

private def w6p32S0Data : List (List Nat) := [[0,10,9,1],[0,8,6,7,1],[0,10,2,6,7,1],[0,8,6,2,10,9,1],[0,10,2],[0,8,6,2],[0,10,9,1,7,6,2],[0,8,6,7,1,9,10,2],[0,10,9,3],[0,8,6,7,1,9,3],[0,8,6,2,10,9,3],[0,10,2,6,7,1,9,3],[0,8,4],[0,10,2,6,8,4],[0,10,9,1,7,6,8,4],[0,8,6,7,5]]
private theorem w6p32S0 : Span (Good 6 32) 0 16 :=
  checked (ok:=ok 6 32) (start:=0) sound w6p32S0Data (by decide +kernel)

private def w6p32S16Data : List (List Nat) := [[0,10,9,1,7,5],[0,10,2,6,7,5],[0,8,6,2,10,9,1,7,5],[1,7,6,2],[1,7,6,8,0,10,2],[1,9,3],[1,7,6,2,10,9,3],[1,7,6,8,0,10,9,3],[1,7,6,8,4],[1,9,10,0,8,4],[1,9,10,2,6,8,4],[1,7,6,2,10,0,8,4],[1,7,5],[1,9,10,2,6,7,5],[1,9,10,0,8,6,7,5],[2,10,9,3]]
private theorem w6p32S16 : Span (Good 6 32) 16 32 :=
  checked (ok:=ok 6 32) (start:=16) sound w6p32S16Data (by decide +kernel)

private def w6p32S32Data : List (List Nat) := [[2,6,7,1,9,3],[2,6,8,0,10,9,3],[2,10,0,8,6,7,1,9,3],[2,6,8,4],[2,10,0,8,4],[2,10,9,1,7,6,8,4],[2,6,7,1,9,10,0,8,4],[2,6,7,5],[2,10,9,1,7,5],[2,10,0,8,6,7,5],[2,6,8,0,10,9,1,7,5],[3,9,10,0,8,4],[3,9,1,7,6,8,4],[3,9,10,2,6,8,4],[3,9,1,7,6,2,10,0,8,4],[3,9,1,7,5]]
private theorem w6p32S32 : Span (Good 6 32) 32 48 :=
  checked (ok:=ok 6 32) (start:=32) sound w6p32S32Data (by decide +kernel)

private def w6p32S48Data : List (List Nat) := [[3,9,10,2,6,7,5],[3,9,10,0,8,6,7,5],[4,8,6,7,5],[4,8,0,10,9,1,7,5],[4,8,0,10,2,6,7,5],[4,8,6,2,10,9,1,7,5]]
private theorem w6p32S48 : Span (Good 6 32) 48 54 :=
  checked (ok:=ok 6 32) (start:=48) sound w6p32S48Data (by decide +kernel)

private theorem w6p32 : Row 6 32 :=
  finish (n:=54) (by decide +kernel) (splice 32 (splice 16 w6p32S0 w6p32S16) (splice 48 w6p32S32 w6p32S48))

private def w6p33S0Data : List (List Nat) := [[0,8,1],[0,9,10,1],[0,8,6,7,2,10,1],[0,9,10,2,7,6,8,1],[0,9,10,2],[0,8,6,7,2],[0,9,10,1,8,6,7,2],[0,8,6,7,3],[0,9,10,2,7,3],[0,8,1,10,2,7,3],[0,9,10,1,8,6,7,3],[0,9,4],[0,8,1,10,9,4],[0,8,6,7,2,10,9,4],[0,8,6,5],[0,9,10,1,8,6,5]]
private theorem w6p33S0 : Span (Good 6 33) 0 16 :=
  checked (ok:=ok 6 33) (start:=0) sound w6p33S0Data (by decide +kernel)

private def w6p33S16Data : List (List Nat) := [[0,9,10,2,7,6,5],[0,8,1,10,2,7,6,5],[1,10,2],[1,8,6,7,2],[1,8,0,9,10,2],[1,10,9,0,8,6,7,2],[1,8,6,7,3],[1,10,9,0,8,6,7,3],[1,10,9,4],[1,8,0,9,4],[1,8,6,7,2,10,9,4],[1,10,2,7,6,8,0,9,4],[1,8,6,5],[1,10,2,7,6,5],[1,10,9,0,8,6,5],[1,8,0,9,10,2,7,6,5]]
private theorem w6p33S16 : Span (Good 6 33) 16 32 :=
  checked (ok:=ok 6 33) (start:=16) sound w6p33S16Data (by decide +kernel)

private def w6p33S32Data : List (List Nat) := [[2,7,3],[2,10,1,8,6,7,3],[2,10,9,0,8,6,7,3],[2,10,9,4],[2,7,6,8,0,9,4],[2,7,6,8,1,10,9,4],[2,7,6,5],[2,10,1,8,6,5],[2,10,9,0,8,6,5],[3,7,2,10,9,4],[3,7,6,8,0,9,4],[3,7,6,8,1,10,9,4],[3,7,2,10,1,8,0,9,4],[3,7,6,5],[3,7,2,10,1,8,6,5],[3,7,2,10,9,0,8,6,5]]
private theorem w6p33S32 : Span (Good 6 33) 32 48 :=
  checked (ok:=ok 6 33) (start:=32) sound w6p33S32Data (by decide +kernel)

private def w6p33S48Data : List (List Nat) := [[4,9,0,8,6,5],[4,9,10,1,8,6,5],[4,9,10,2,7,6,5],[4,9,0,8,1,10,2,7,6,5]]
private theorem w6p33S48 : Span (Good 6 33) 48 52 :=
  checked (ok:=ok 6 33) (start:=48) sound w6p33S48Data (by decide +kernel)

private theorem w6p33 : Row 6 33 :=
  finish (n:=52) (by decide +kernel) (splice 32 (splice 16 w6p33S0 w6p33S16) (splice 48 w6p33S32 w6p33S48))

private def w6p34S0Data : List (List Nat) := [[0,7,1],[0,8,10,1],[0,7,6,2,10,1],[0,8,10,2,6,7,1],[0,7,6,2],[0,7,1,10,2],[0,8,10,1,7,6,2],[0,8,3],[0,7,1,10,8,3],[0,7,6,2,10,8,3],[0,7,6,9,4],[0,8,10,2,6,9,4],[0,8,10,1,7,6,9,4],[0,7,6,9,5],[0,8,10,2,6,9,5],[0,8,10,1,7,6,9,5]]
private theorem w6p34S0 : Span (Good 6 34) 0 16 :=
  checked (ok:=ok 6 34) (start:=0) sound w6p34S0Data (by decide +kernel)

private def w6p34S16Data : List (List Nat) := [[1,10,2],[1,7,6,2],[1,7,0,8,10,2],[1,10,8,0,7,6,2],[1,10,8,3],[1,7,0,8,3],[1,7,6,2,10,8,3],[1,10,2,6,7,0,8,3],[1,7,6,9,4],[1,10,2,6,9,4],[1,10,8,0,7,6,9,4],[1,7,0,8,10,2,6,9,4],[1,7,6,9,5],[1,10,2,6,9,5],[1,10,8,0,7,6,9,5],[1,7,0,8,10,2,6,9,5]]
private theorem w6p34S16 : Span (Good 6 34) 16 32 :=
  checked (ok:=ok 6 34) (start:=16) sound w6p34S16Data (by decide +kernel)

private def w6p34S32Data : List (List Nat) := [[2,10,8,3],[2,6,7,0,8,3],[2,6,7,1,10,8,3],[2,6,9,4],[2,10,1,7,6,9,4],[2,10,8,0,7,6,9,4],[2,6,9,5],[2,10,1,7,6,9,5],[2,10,8,0,7,6,9,5],[3,8,0,7,6,9,4],[3,8,10,2,6,9,4],[3,8,10,1,7,6,9,4],[3,8,0,7,1,10,2,6,9,4],[3,8,0,7,6,9,5],[3,8,10,2,6,9,5],[3,8,10,1,7,6,9,5]]
private theorem w6p34S32 : Span (Good 6 34) 32 48 :=
  checked (ok:=ok 6 34) (start:=32) sound w6p34S32Data (by decide +kernel)

private def w6p34S48Data : List (List Nat) := [[3,8,0,7,1,10,2,6,9,5],[4,9,5]]
private theorem w6p34S48 : Span (Good 6 34) 48 50 :=
  checked (ok:=ok 6 34) (start:=48) sound w6p34S48Data (by decide +kernel)

private theorem w6p34 : Row 6 34 :=
  finish (n:=50) (by decide +kernel) (splice 32 (splice 16 w6p34S0 w6p34S16) (splice 48 w6p34S32 w6p34S48))

private def w6p35S0Data : List (List Nat) := [[0,10,1],[0,8,6,7,1],[0,8,6,2,9,10,1],[0,8,6,2],[0,10,1,7,6,2],[0,8,6,7,1,10,9,2],[0,10,9,3],[0,8,6,2,9,3],[0,8,6,7,1,10,9,3],[0,8,4],[0,10,1,7,6,8,4],[0,10,9,2,6,8,4],[0,8,6,7,5],[0,10,9,2,6,7,5],[0,8,6,2,9,10,1,7,5],[1,7,6,2]]
private theorem w6p35S0 : Span (Good 6 35) 0 16 :=
  checked (ok:=ok 6 35) (start:=0) sound w6p35S0Data (by decide +kernel)

private def w6p35S16Data : List (List Nat) := [[1,10,0,8,6,2],[1,7,6,8,0,10,9,2],[1,10,9,3],[1,7,6,2,9,3],[1,7,6,8,0,10,9,3],[1,7,6,8,4],[1,10,9,2,6,8,4],[1,7,6,2,9,10,0,8,4],[1,7,5],[1,10,0,8,6,7,5],[1,10,9,2,6,7,5],[2,9,3],[2,6,8,0,10,9,3],[2,6,7,1,10,9,3],[2,6,8,4],[2,9,10,0,8,4]]
private theorem w6p35S16 : Span (Good 6 35) 16 32 :=
  checked (ok:=ok 6 35) (start:=16) sound w6p35S16Data (by decide +kernel)

private def w6p35S32Data : List (List Nat) := [[2,9,10,1,7,6,8,4],[2,6,7,5],[2,9,10,1,7,5],[2,9,10,0,8,6,7,5],[3,9,10,0,8,4],[3,9,2,6,8,4],[3,9,10,1,7,6,8,4],[3,9,2,6,7,1,10,0,8,4],[3,9,10,1,7,5],[3,9,2,6,7,5],[3,9,10,0,8,6,7,5],[3,9,2,6,8,0,10,1,7,5],[4,8,6,7,5],[4,8,0,10,1,7,5],[4,8,0,10,9,2,6,7,5],[4,8,6,2,9,10,1,7,5]]
private theorem w6p35S32 : Span (Good 6 35) 32 48 :=
  checked (ok:=ok 6 35) (start:=32) sound w6p35S32Data (by decide +kernel)

private theorem w6p35 : Row 6 35 :=
  finish (n:=48) (by decide +kernel) (splice 16 w6p35S0 (splice 32 w6p35S16 w6p35S32))

theorem w6Group24 : Span (Row 6) 24 36 :=
  (splice 30 (splice 27 (splice 25 (rowUnit 24 w6p24) (splice 26 (rowUnit 25 w6p25) (rowUnit 26 w6p26))) (splice 28 (rowUnit 27 w6p27) (splice 29 (rowUnit 28 w6p28) (rowUnit 29 w6p29)))) (splice 33 (splice 31 (rowUnit 30 w6p30) (splice 32 (rowUnit 31 w6p31) (rowUnit 32 w6p32))) (splice 34 (rowUnit 33 w6p33) (splice 35 (rowUnit 34 w6p34) (rowUnit 35 w6p35)))))

end ErdosGyarfas.Round7Search.Transfer.RouteChecks
