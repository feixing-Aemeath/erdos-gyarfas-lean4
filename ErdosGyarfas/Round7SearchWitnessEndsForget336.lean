import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice336x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,10,3],.low,.low,.low,.cycle [0,1,6,11,3,10,7,2],.low,.cycle [0,1,10,3],.cycle [0,2,11,3],.cycle [0,1,10,3]]
private theorem forgetSlice336x0 : Span (ForgetGoal 336) 0 16 :=
  checked (ok:=forgetOK 336) (start:=0) forgetSound forgetSlice336x0Data (by decide +kernel)

private def forgetSlice336x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,11,2,7,9,5],.low,.cycle [0,1,10,3],.cycle [0,2,11,3],.cycle [0,1,10,3],.low,.cycle [0,1,6,11,2,7,9,5],.cycle [0,2,7,10,1,6,8,4],.cycle [0,1,6,11,2,7,9,5],.cycle [0,3,10,1,6,8,9,5],.cycle [0,1,10,3],.cycle [0,2,11,3],.cycle [0,1,10,3]]
private theorem forgetSlice336x16 : Span (ForgetGoal 336) 16 32 :=
  checked (ok:=forgetOK 336) (start:=16) forgetSound forgetSlice336x16Data (by decide +kernel)

private theorem forgetRow336 : ForgetRow 336 :=
  (splice 16 forgetSlice336x0 forgetSlice336x16)

private def forgetSlice337x0Data : List ForgetWitness := [.low,.iso 26 [2,3,4,0,5,10,7,8,1,9,11,6],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice337x0 : Span (ForgetGoal 337) 0 16 :=
  checked (ok:=forgetOK 337) (start:=0) forgetSound forgetSlice337x0Data (by decide +kernel)

private def forgetSlice337x16Data : List ForgetWitness := [.cycle [1,5,9,7,2,11,3,10],.cycle [1,5,9,7,2,11,3,10],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice337x16 : Span (ForgetGoal 337) 16 32 :=
  checked (ok:=forgetOK 337) (start:=16) forgetSound forgetSlice337x16Data (by decide +kernel)

private theorem forgetRow337 : ForgetRow 337 :=
  (splice 16 forgetSlice337x0 forgetSlice337x16)

private def forgetSlice338x0Data : List ForgetWitness := [.low,.iso 26 [1,3,5,0,4,11,6,9,2,8,10,7],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [1,6,8,4,2,11,3,10],.cycle [1,6,8,4,2,11,3,10],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice338x0 : Span (ForgetGoal 338) 0 16 :=
  checked (ok:=forgetOK 338) (start:=0) forgetSound forgetSlice338x0Data (by decide +kernel)

private def forgetSlice338x16Data : List ForgetWitness := [.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,2,7,10],.cycle [1,2,7,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice338x16 : Span (ForgetGoal 338) 16 32 :=
  checked (ok:=forgetOK 338) (start:=16) forgetSound forgetSlice338x16Data (by decide +kernel)

private theorem forgetRow338 : ForgetRow 338 :=
  (splice 16 forgetSlice338x0 forgetSlice338x16)

private def forgetSlice339x0Data : List ForgetWitness := [.low,.iso 27 [1,2,5,4,0,6,7,11,10,9,8,3],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,7,10,3,4,8,6,11],.cycle [2,7,10,3,4,8,6,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice339x0 : Span (ForgetGoal 339) 0 16 :=
  checked (ok:=forgetOK 339) (start:=0) forgetSound forgetSlice339x0Data (by decide +kernel)

private def forgetSlice339x16Data : List ForgetWitness := [.cycle [1,6,11,3,5,9,7,10],.cycle [1,6,11,3,5,9,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,6,11,3,5,9,7,10],.cycle [1,6,11,3,5,9,7,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice339x16 : Span (ForgetGoal 339) 16 32 :=
  checked (ok:=forgetOK 339) (start:=16) forgetSound forgetSlice339x16Data (by decide +kernel)

private theorem forgetRow339 : ForgetRow 339 :=
  (splice 16 forgetSlice339x0 forgetSlice339x16)

private def forgetSlice340x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [1,6,8,4,2,11,3,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.low,.cycle [2,7,10,3,4,8,6,11],.cycle [1,4,3,10],.cycle [1,4,3,10],.cycle [2,4,3,11],.cycle [2,4,3,11],.cycle [1,4,3,10],.cycle [1,4,3,10]]
private theorem forgetSlice340x0 : Span (ForgetGoal 340) 0 16 :=
  checked (ok:=forgetOK 340) (start:=0) forgetSound forgetSlice340x0Data (by decide +kernel)

private def forgetSlice340x16Data : List ForgetWitness := [.low,.cycle [4,5,9,8],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [1,4,3,10],.cycle [1,4,3,10],.cycle [2,4,3,11],.cycle [2,4,3,11],.cycle [1,4,3,10],.cycle [1,4,3,10]]
private theorem forgetSlice340x16 : Span (ForgetGoal 340) 16 32 :=
  checked (ok:=forgetOK 340) (start:=16) forgetSound forgetSlice340x16Data (by decide +kernel)

private theorem forgetRow340 : ForgetRow 340 :=
  (splice 16 forgetSlice340x0 forgetSlice340x16)

private def forgetSlice341x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,7,2,11,3,10],.low,.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [2,5,9,7],.low,.cycle [1,6,11,3,5,9,7,10],.cycle [1,5,3,10],.cycle [1,5,3,10],.cycle [2,5,3,11],.cycle [2,5,3,11],.cycle [1,5,3,10],.cycle [1,5,3,10]]
private theorem forgetSlice341x0 : Span (ForgetGoal 341) 0 16 :=
  checked (ok:=forgetOK 341) (start:=0) forgetSound forgetSlice341x0Data (by decide +kernel)

private def forgetSlice341x16Data : List ForgetWitness := [.low,.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [1,5,3,10],.cycle [1,5,3,10],.cycle [2,5,3,11],.cycle [2,5,3,11],.cycle [1,5,3,10],.cycle [1,5,3,10]]
private theorem forgetSlice341x16 : Span (ForgetGoal 341) 16 32 :=
  checked (ok:=forgetOK 341) (start:=16) forgetSound forgetSlice341x16Data (by decide +kernel)

private theorem forgetRow341 : ForgetRow 341 :=
  (splice 16 forgetSlice341x0 forgetSlice341x16)

private def forgetSlice342x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,7,10,8,6,9,2],.low,.low,.low,.cycle [0,1,6,8,10,7,11,4],.low,.cycle [0,1,6,8,10,7,11,4],.cycle [0,2,9,6,1,7,11,4],.cycle [0,1,6,8,10,7,11,4]]
private theorem forgetSlice342x0 : Span (ForgetGoal 342) 0 16 :=
  checked (ok:=forgetOK 342) (start:=0) forgetSound forgetSlice342x0Data (by decide +kernel)

private def forgetSlice342x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,9,11,7,10,5],.low,.cycle [0,1,6,9,11,7,10,5],.cycle [0,2,9,6,1,7,10,5],.cycle [0,1,6,9,11,7,10,5],.low,.cycle [0,1,6,8,10,7,11,4],.cycle [0,2,9,6,1,7,10,5],.cycle [0,1,6,8,10,7,11,4],.cycle [0,3,8,6,1,7,10,5],.cycle [0,1,6,8,10,7,11,4],.cycle [0,2,9,6,1,7,10,5],.cycle [0,1,6,8,10,7,11,4]]
private theorem forgetSlice342x16 : Span (ForgetGoal 342) 16 32 :=
  checked (ok:=forgetOK 342) (start:=16) forgetSound forgetSlice342x16Data (by decide +kernel)

private theorem forgetRow342 : ForgetRow 342 :=
  (splice 16 forgetSlice342x0 forgetSlice342x16)

private def forgetSlice343x0Data : List ForgetWitness := [.low,.iso 28 [3,2,4,5,0,10,11,9,8,1,6,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9,6],.cycle [1,2,9,6]]
private theorem forgetSlice343x0 : Span (ForgetGoal 343) 0 16 :=
  checked (ok:=forgetOK 343) (start:=0) forgetSound forgetSlice343x0Data (by decide +kernel)

private def forgetSlice343x16Data : List ForgetWitness := [.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9,6],.cycle [1,2,9,6]]
private theorem forgetSlice343x16 : Span (ForgetGoal 343) 16 32 :=
  checked (ok:=forgetOK 343) (start:=16) forgetSound forgetSlice343x16Data (by decide +kernel)

private theorem forgetRow343 : ForgetRow 343 :=
  (splice 16 forgetSlice343x0 forgetSlice343x16)

private def forgetSlice344x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,9,6],.low,.cycle [1,6,8,3,2,9,11,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.low,.cycle [2,4,11,9],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,2,9,6],.cycle [1,2,9,6]]
private theorem forgetSlice344x0 : Span (ForgetGoal 344) 0 16 :=
  checked (ok:=forgetOK 344) (start:=0) forgetSound forgetSlice344x0Data (by decide +kernel)

private def forgetSlice344x16Data : List ForgetWitness := [.low,.iso 25 [1,5,0,4,3,7,10,11,8,6,2,9],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [1,6,8,3,2,5,10,7],.cycle [1,6,8,3,2,5,10,7],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,2,9,6],.cycle [1,2,9,6],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,2,9,6],.cycle [1,2,9,6]]
private theorem forgetSlice344x16 : Span (ForgetGoal 344) 16 32 :=
  checked (ok:=forgetOK 344) (start:=16) forgetSound forgetSlice344x16Data (by decide +kernel)

private theorem forgetRow344 : ForgetRow 344 :=
  (splice 16 forgetSlice344x0 forgetSlice344x16)

private def forgetSlice345x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,6],.low,.cycle [1,6,8,3,2,9,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.low,.iso 25 [1,4,0,5,2,7,11,10,9,6,3,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,8,3,2,9,11,7],.cycle [1,6,8,3,2,9,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice345x0 : Span (ForgetGoal 345) 0 16 :=
  checked (ok:=forgetOK 345) (start:=0) forgetSound forgetSlice345x0Data (by decide +kernel)

private def forgetSlice345x16Data : List ForgetWitness := [.low,.cycle [3,5,10,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice345x16 : Span (ForgetGoal 345) 16 32 :=
  checked (ok:=forgetOK 345) (start:=16) forgetSound forgetSlice345x16Data (by decide +kernel)

private theorem forgetRow345 : ForgetRow 345 :=
  (splice 16 forgetSlice345x0 forgetSlice345x16)

private def forgetSlice346x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,11,7],.low,.cycle [2,4,11,9],.cycle [1,4,11,7],.cycle [1,4,11,7],.low,.iso 25 [1,3,0,2,5,6,8,9,10,7,4,11],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,4,11,7],.cycle [1,4,11,7]]
private theorem forgetSlice346x0 : Span (ForgetGoal 346) 0 16 :=
  checked (ok:=forgetOK 346) (start:=0) forgetSound forgetSlice346x0Data (by decide +kernel)

private def forgetSlice346x16Data : List ForgetWitness := [.low,.cycle [1,6,8,10,5,4,11,7],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [1,6,8,3,4,5,10,7],.cycle [1,6,8,3,4,5,10,7],.cycle [1,4,11,7],.cycle [1,4,11,7],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,4,11,7],.cycle [1,4,11,7]]
private theorem forgetSlice346x16 : Span (ForgetGoal 346) 16 32 :=
  checked (ok:=forgetOK 346) (start:=16) forgetSound forgetSlice346x16Data (by decide +kernel)

private theorem forgetRow346 : ForgetRow 346 :=
  (splice 16 forgetSlice346x0 forgetSlice346x16)

private def forgetSlice347x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,7],.low,.iso 25 [1,2,0,3,4,6,9,8,11,7,5,10],.cycle [1,5,10,7],.cycle [1,5,10,7],.low,.cycle [3,5,10,8],.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,5,10,7],.cycle [1,5,10,7]]
private theorem forgetSlice347x0 : Span (ForgetGoal 347) 0 16 :=
  checked (ok:=forgetOK 347) (start:=0) forgetSound forgetSlice347x0Data (by decide +kernel)

private def forgetSlice347x16Data : List ForgetWitness := [.low,.cycle [1,6,8,10,5,4,11,7],.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [1,6,8,10,5,4,11,7],.cycle [1,6,8,10,5,4,11,7],.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [3,5,10,8],.cycle [3,5,10,8],.cycle [1,5,10,7],.cycle [1,5,10,7]]
private theorem forgetSlice347x16 : Span (ForgetGoal 347) 16 32 :=
  checked (ok:=forgetOK 347) (start:=16) forgetSound forgetSlice347x16Data (by decide +kernel)

private theorem forgetRow347 : ForgetRow 347 :=
  (splice 16 forgetSlice347x0 forgetSlice347x16)

private def forgetSlice348x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,2,8,7],.cycle [0,1,12],.cycle [0,3,9,6,4,11,8,7],.cycle [0,1,12],.cycle [0,2,8,7],.cycle [0,1,12],.cycle [0,4,6,7],.cycle [0,1,12],.cycle [0,2,8,7],.cycle [0,1,12],.cycle [0,3,11,4],.cycle [0,1,12],.cycle [0,2,8,7],.cycle [0,1,12]]
private theorem forgetSlice348x0 : Span (ForgetGoal 348) 0 16 :=
  checked (ok:=forgetOK 348) (start:=0) forgetSound forgetSlice348x0Data (by decide +kernel)

private def forgetSlice348x16Data : List ForgetWitness := [.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12]]
private theorem forgetSlice348x16 : Span (ForgetGoal 348) 16 32 :=
  checked (ok:=forgetOK 348) (start:=16) forgetSound forgetSlice348x16Data (by decide +kernel)

private theorem forgetRow348 : ForgetRow 348 :=
  (splice 16 forgetSlice348x0 forgetSlice348x16)

private def forgetSlice349x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,3,9,10],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,4,11,8,7,6,9,10],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,3,9,10],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12]]
private theorem forgetSlice349x0 : Span (ForgetGoal 349) 0 16 :=
  checked (ok:=forgetOK 349) (start:=0) forgetSound forgetSlice349x0Data (by decide +kernel)

private def forgetSlice349x16Data : List ForgetWitness := [.cycle [1,5,12],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,2,10],.cycle [0,1,12]]
private theorem forgetSlice349x16 : Span (ForgetGoal 349) 16 32 :=
  checked (ok:=forgetOK 349) (start:=16) forgetSound forgetSlice349x16Data (by decide +kernel)

private theorem forgetRow349 : ForgetRow 349 :=
  (splice 16 forgetSlice349x0 forgetSlice349x16)

private def forgetSlice350x0Data : List ForgetWitness := [.low,.cycle [0,2,8,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,9,10],.cycle [0,2,8,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,11,8],.cycle [0,2,8,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,9,10],.cycle [0,2,8,7],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice350x0 : Span (ForgetGoal 350) 0 16 :=
  checked (ok:=forgetOK 350) (start:=0) forgetSound forgetSlice350x0Data (by decide +kernel)

private def forgetSlice350x16Data : List ForgetWitness := [.cycle [0,7,6,9,10,2,5,12],.cycle [0,2,5,12],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,9,10],.cycle [0,2,5,12],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,11,8],.cycle [0,2,5,12],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,9,10],.cycle [0,2,5,12],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice350x16 : Span (ForgetGoal 350) 16 32 :=
  checked (ok:=forgetOK 350) (start:=16) forgetSound forgetSlice350x16Data (by decide +kernel)

private theorem forgetRow350 : ForgetRow 350 :=
  (splice 16 forgetSlice350x0 forgetSlice350x16)

private def forgetSlice351x0Data : List ForgetWitness := [.low,.cycle [0,3,9,6,4,11,8,7],.cycle [1,3,9,10],.cycle [0,3,1,12],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [1,3,2,10],.cycle [0,3,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice351x0 : Span (ForgetGoal 351) 0 16 :=
  checked (ok:=forgetOK 351) (start:=0) forgetSound forgetSlice351x0Data (by decide +kernel)

private def forgetSlice351x16Data : List ForgetWitness := [.cycle [0,7,6,4,11,3,5,12],.cycle [0,3,5,12],.cycle [1,3,5,12],.cycle [0,3,1,12],.cycle [2,3,9,10],.cycle [0,3,5,12],.cycle [1,3,2,10],.cycle [0,3,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice351x16 : Span (ForgetGoal 351) 16 32 :=
  checked (ok:=forgetOK 351) (start:=16) forgetSound forgetSlice351x16Data (by decide +kernel)

private theorem forgetRow351 : ForgetRow 351 :=
  (splice 16 forgetSlice351x0 forgetSlice351x16)

private def forgetSlice352x0Data : List ForgetWitness := [.low,.cycle [0,4,6,7],.cycle [1,4,11,8,7,6,9,10],.cycle [0,4,1,12],.cycle [2,4,11,8],.cycle [0,4,6,7],.cycle [1,4,2,10],.cycle [0,4,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice352x0 : Span (ForgetGoal 352) 0 16 :=
  checked (ok:=forgetOK 352) (start:=0) forgetSound forgetSlice352x0Data (by decide +kernel)

private def forgetSlice352x16Data : List ForgetWitness := [.cycle [1,10,2,8,11,4,5,12],.cycle [0,4,5,12],.cycle [1,4,5,12],.cycle [0,4,1,12],.cycle [2,4,11,8],.cycle [0,4,5,12],.cycle [1,4,2,10],.cycle [0,4,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice352x16 : Span (ForgetGoal 352) 16 32 :=
  checked (ok:=forgetOK 352) (start:=16) forgetSound forgetSlice352x16Data (by decide +kernel)

private theorem forgetRow352 : ForgetRow 352 :=
  (splice 16 forgetSlice352x0 forgetSlice352x16)

private def forgetSlice353x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [0,7,6,4,11,3,5,12],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice353x0 : Span (ForgetGoal 353) 0 16 :=
  checked (ok:=forgetOK 353) (start:=0) forgetSound forgetSlice353x0Data (by decide +kernel)

private def forgetSlice353x16Data : List ForgetWitness := [.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [0,7,6,9,10,2,5,12],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [3,5,4,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [3,5,4,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice353x16 : Span (ForgetGoal 353) 16 32 :=
  checked (ok:=forgetOK 353) (start:=16) forgetSound forgetSlice353x16Data (by decide +kernel)

private theorem forgetRow353 : ForgetRow 353 :=
  (splice 16 forgetSlice353x0 forgetSlice353x16)

private def forgetSlice354x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,2,10,4,9,7,1,12],.cycle [0,1,12],.cycle [0,3,8,6],.cycle [0,1,12],.cycle [0,2,11,3],.cycle [0,1,12],.cycle [0,4,9,11,2,10,8,6],.cycle [0,1,12],.cycle [0,2,10,4],.cycle [0,1,12],.cycle [0,3,8,6],.cycle [0,1,12],.cycle [0,2,10,4],.cycle [0,1,12]]
private theorem forgetSlice354x0 : Span (ForgetGoal 354) 0 16 :=
  checked (ok:=forgetOK 354) (start:=0) forgetSound forgetSlice354x0Data (by decide +kernel)

private def forgetSlice354x16Data : List ForgetWitness := [.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12]]
private theorem forgetSlice354x16 : Span (ForgetGoal 354) 16 32 :=
  checked (ok:=forgetOK 354) (start:=16) forgetSound forgetSlice354x16Data (by decide +kernel)

private theorem forgetRow354 : ForgetRow 354 :=
  (splice 16 forgetSlice354x0 forgetSlice354x16)

private def forgetSlice355x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,6,7,9,11,2,1,12],.cycle [0,1,12],.cycle [0,6,7,9,11,3,1,12],.cycle [0,1,12],.cycle [1,2,11,3],.cycle [0,1,12],.cycle [1,4,9,7],.cycle [0,1,12],.cycle [1,2,10,4],.cycle [0,1,12],.cycle [1,4,9,7],.cycle [0,1,12],.cycle [1,2,10,4],.cycle [0,1,12]]
private theorem forgetSlice355x0 : Span (ForgetGoal 355) 0 16 :=
  checked (ok:=forgetOK 355) (start:=0) forgetSound forgetSlice355x0Data (by decide +kernel)

private def forgetSlice355x16Data : List ForgetWitness := [.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12]]
private theorem forgetSlice355x16 : Span (ForgetGoal 355) 16 32 :=
  checked (ok:=forgetOK 355) (start:=16) forgetSound forgetSlice355x16Data (by decide +kernel)

private theorem forgetRow355 : ForgetRow 355 :=
  (splice 16 forgetSlice355x0 forgetSlice355x16)

private def forgetSlice356x0Data : List ForgetWitness := [.low,.cycle [0,2,10,4,9,7,1,12],.cycle [0,6,7,9,11,2,1,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice356x0 : Span (ForgetGoal 356) 0 16 :=
  checked (ok:=forgetOK 356) (start:=0) forgetSound forgetSlice356x0Data (by decide +kernel)

private def forgetSlice356x16Data : List ForgetWitness := [.cycle [0,6,7,9,11,2,5,12],.cycle [0,2,5,12],.cycle [1,2,5,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice356x16 : Span (ForgetGoal 356) 16 32 :=
  checked (ok:=forgetOK 356) (start:=16) forgetSound forgetSlice356x16Data (by decide +kernel)

private theorem forgetRow356 : ForgetRow 356 :=
  (splice 16 forgetSlice356x0 forgetSlice356x16)

private def forgetSlice357x0Data : List ForgetWitness := [.low,.cycle [0,3,8,6],.cycle [0,6,7,9,11,3,1,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [3,4,9,11],.cycle [0,3,8,6],.cycle [3,4,9,11],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice357x0 : Span (ForgetGoal 357) 0 16 :=
  checked (ok:=forgetOK 357) (start:=0) forgetSound forgetSlice357x0Data (by decide +kernel)

private def forgetSlice357x16Data : List ForgetWitness := [.cycle [0,6,7,9,11,3,5,12],.cycle [0,3,5,12],.cycle [1,3,5,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [3,4,9,11],.cycle [0,3,5,12],.cycle [1,3,5,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice357x16 : Span (ForgetGoal 357) 16 32 :=
  checked (ok:=forgetOK 357) (start:=16) forgetSound forgetSlice357x16Data (by decide +kernel)

private theorem forgetRow357 : ForgetRow 357 :=
  (splice 16 forgetSlice357x0 forgetSlice357x16)

private def forgetSlice358x0Data : List ForgetWitness := [.low,.cycle [0,4,9,11,2,10,8,6],.cycle [1,4,9,7],.cycle [0,4,1,12],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [3,4,9,11],.cycle [3,4,9,11],.cycle [1,4,9,7],.cycle [0,4,1,12],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice358x0 : Span (ForgetGoal 358) 0 16 :=
  checked (ok:=forgetOK 358) (start:=0) forgetSound forgetSlice358x0Data (by decide +kernel)

private def forgetSlice358x16Data : List ForgetWitness := [.cycle [1,7,6,8,10,4,5,12],.cycle [0,4,5,12],.cycle [1,4,5,12],.cycle [0,4,1,12],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [3,4,9,11],.cycle [0,4,5,12],.cycle [1,4,5,12],.cycle [0,4,1,12],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice358x16 : Span (ForgetGoal 358) 16 32 :=
  checked (ok:=forgetOK 358) (start:=16) forgetSound forgetSlice358x16Data (by decide +kernel)

private theorem forgetRow358 : ForgetRow 358 :=
  (splice 16 forgetSlice358x0 forgetSlice358x16)

private def forgetSlice359x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [2,5,3,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice359x0 : Span (ForgetGoal 359) 0 16 :=
  checked (ok:=forgetOK 359) (start:=0) forgetSound forgetSlice359x0Data (by decide +kernel)

private def forgetSlice359x16Data : List ForgetWitness := [.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [2,5,4,10],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [0,6,7,9,11,3,5,12],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [2,5,3,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice359x16 : Span (ForgetGoal 359) 16 32 :=
  checked (ok:=forgetOK 359) (start:=16) forgetSound forgetSlice359x16Data (by decide +kernel)

private theorem forgetRow359 : ForgetRow 359 :=
  (splice 16 forgetSlice359x0 forgetSlice359x16)

private def forgetSlice360x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,3,10,2,7,9,1,11],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice360x0 : Span (ForgetGoal 360) 0 16 :=
  checked (ok:=forgetOK 360) (start:=0) forgetSound forgetSlice360x0Data (by decide +kernel)

private def forgetSlice360x16Data : List ForgetWitness := [.cycle [0,5,8,6],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,5,8,6],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice360x16 : Span (ForgetGoal 360) 16 32 :=
  checked (ok:=forgetOK 360) (start:=16) forgetSound forgetSlice360x16Data (by decide +kernel)

private theorem forgetRow360 : ForgetRow 360 :=
  (splice 16 forgetSlice360x0 forgetSlice360x16)

private def forgetSlice361x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,7,9],.cycle [0,1,11],.cycle [0,6,7,2,10,3,1,11],.cycle [0,1,11],.cycle [1,2,7,9],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice361x0 : Span (ForgetGoal 361) 0 16 :=
  checked (ok:=forgetOK 361) (start:=0) forgetSound forgetSlice361x0Data (by decide +kernel)

private def forgetSlice361x16Data : List ForgetWitness := [.cycle [1,5,8,12,10,2,7,9],.cycle [0,1,11],.cycle [1,2,7,9],.cycle [0,1,11],.cycle [0,6,7,2,10,3,1,11],.cycle [0,1,11],.cycle [1,2,7,9],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice361x16 : Span (ForgetGoal 361) 16 32 :=
  checked (ok:=forgetOK 361) (start:=16) forgetSound forgetSlice361x16Data (by decide +kernel)

private theorem forgetRow361 : ForgetRow 361 :=
  (splice 16 forgetSlice361x0 forgetSlice361x16)

private def forgetSlice362x0Data : List ForgetWitness := [.low,.cycle [0,2,7,6],.cycle [1,2,7,9],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,6,8,12,10,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice362x0 : Span (ForgetGoal 362) 0 16 :=
  checked (ok:=forgetOK 362) (start:=0) forgetSound forgetSlice362x0Data (by decide +kernel)

private def forgetSlice362x16Data : List ForgetWitness := [.cycle [2,5,8,6,7,9,12,10],.cycle [0,2,7,6],.cycle [1,2,7,9],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,6,8,12,10,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice362x16 : Span (ForgetGoal 362) 16 32 :=
  checked (ok:=forgetOK 362) (start:=16) forgetSound forgetSlice362x16Data (by decide +kernel)

private theorem forgetRow362 : ForgetRow 362 :=
  (splice 16 forgetSlice362x0 forgetSlice362x16)

private def forgetSlice363x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.low,.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice363x0 : Span (ForgetGoal 363) 0 16 :=
  checked (ok:=forgetOK 363) (start:=0) forgetSound forgetSlice363x0Data (by decide +kernel)

private def forgetSlice363x16Data : List ForgetWitness := [.low,.cycle [0,3,5,8,12,9,1,11],.cycle [0,6,7,2,10,3,1,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,6,7,2,10,3,4,11],.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice363x16 : Span (ForgetGoal 363) 16 32 :=
  checked (ok:=forgetOK 363) (start:=16) forgetSound forgetSlice363x16Data (by decide +kernel)

private theorem forgetRow363 : ForgetRow 363 :=
  (splice 16 forgetSlice363x0 forgetSlice363x16)

private def forgetSlice364x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice364x0 : Span (ForgetGoal 364) 0 16 :=
  checked (ok:=forgetOK 364) (start:=0) forgetSound forgetSlice364x0Data (by decide +kernel)

private def forgetSlice364x16Data : List ForgetWitness := [.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,6,8,12,10,2,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,6,7,2,10,3,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice364x16 : Span (ForgetGoal 364) 16 32 :=
  checked (ok:=forgetOK 364) (start:=16) forgetSound forgetSlice364x16Data (by decide +kernel)

private theorem forgetRow364 : ForgetRow 364 :=
  (splice 16 forgetSlice364x0 forgetSlice364x16)

private def forgetSlice365x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,8,6],.cycle [1,5,2,7,6,8,12,9],.cycle [0,5,1,11],.low,.cycle [0,5,8,6],.cycle [1,5,8,12,10,2,7,9],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [0,5,8,6],.cycle [2,5,3,10],.cycle [0,5,1,11]]
private theorem forgetSlice365x0 : Span (ForgetGoal 365) 0 16 :=
  checked (ok:=forgetOK 365) (start:=0) forgetSound forgetSlice365x0Data (by decide +kernel)

private def forgetSlice365x16Data : List ForgetWitness := [.low,.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [1,9,7,6,8,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [1,9,7,6,8,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11]]
private theorem forgetSlice365x16 : Span (ForgetGoal 365) 16 32 :=
  checked (ok:=forgetOK 365) (start:=16) forgetSound forgetSlice365x16Data (by decide +kernel)

private theorem forgetRow365 : ForgetRow 365 :=
  (splice 16 forgetSlice365x0 forgetSlice365x16)

private def forgetSlice366x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,6,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,4,8,6,2,10,1,11],.cycle [0,1,11],.cycle [0,2,6,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11]]
private theorem forgetSlice366x0 : Span (ForgetGoal 366) 0 16 :=
  checked (ok:=forgetOK 366) (start:=0) forgetSound forgetSlice366x0Data (by decide +kernel)

private def forgetSlice366x16Data : List ForgetWitness := [.cycle [0,5,7,12,10,2,6,9],.cycle [0,1,11],.cycle [0,2,6,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,4,8,6,2,10,1,11],.cycle [0,1,11],.cycle [0,2,6,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11]]
private theorem forgetSlice366x16 : Span (ForgetGoal 366) 16 32 :=
  checked (ok:=forgetOK 366) (start:=16) forgetSound forgetSlice366x16Data (by decide +kernel)

private theorem forgetRow366 : ForgetRow 366 :=
  (splice 16 forgetSlice366x0 forgetSlice366x16)

private def forgetSlice367x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [0,9,12,7,8,4,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11]]
private theorem forgetSlice367x0 : Span (ForgetGoal 367) 0 16 :=
  checked (ok:=forgetOK 367) (start:=0) forgetSound forgetSlice367x0Data (by decide +kernel)

private def forgetSlice367x16Data : List ForgetWitness := [.cycle [0,9,6,8,7,5,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [0,9,6,8,7,5,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11]]
private theorem forgetSlice367x16 : Span (ForgetGoal 367) 16 32 :=
  checked (ok:=forgetOK 367) (start:=16) forgetSound forgetSlice367x16Data (by decide +kernel)

private theorem forgetRow367 : ForgetRow 367 :=
  (splice 16 forgetSlice367x0 forgetSlice367x16)

private def forgetSlice368x0Data : List ForgetWitness := [.low,.cycle [0,2,6,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [1,10,12,9,6,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,8,6],.cycle [0,2,6,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,8,6],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice368x0 : Span (ForgetGoal 368) 0 16 :=
  checked (ok:=forgetOK 368) (start:=0) forgetSound forgetSlice368x0Data (by decide +kernel)

private def forgetSlice368x16Data : List ForgetWitness := [.cycle [2,5,7,8,6,9,12,10],.cycle [0,2,6,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,9,12,7,5,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,8,6],.cycle [0,2,6,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,8,6],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice368x16 : Span (ForgetGoal 368) 16 32 :=
  checked (ok:=forgetOK 368) (start:=16) forgetSound forgetSlice368x16Data (by decide +kernel)

private theorem forgetRow368 : ForgetRow 368 :=
  (splice 16 forgetSlice368x0 forgetSlice368x16)

private def forgetSlice369x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,12,7,8,4,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11]]
private theorem forgetSlice369x0 : Span (ForgetGoal 369) 0 16 :=
  checked (ok:=forgetOK 369) (start:=0) forgetSound forgetSlice369x0Data (by decide +kernel)

private def forgetSlice369x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,6,8,7,5,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,6,8,7,5,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,6,8,7,5,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11]]
private theorem forgetSlice369x16 : Span (ForgetGoal 369) 16 32 :=
  checked (ok:=forgetOK 369) (start:=16) forgetSound forgetSlice369x16Data (by decide +kernel)

private theorem forgetRow369 : ForgetRow 369 :=
  (splice 16 forgetSlice369x0 forgetSlice369x16)

private def forgetSlice370x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [2,4,8,6],.cycle [1,4,2,10],.cycle [0,4,1,11],.low,.cycle [0,4,3,11],.cycle [1,4,3,11],.cycle [0,4,1,11],.cycle [2,4,8,6],.cycle [0,4,3,11],.cycle [1,4,2,10],.cycle [0,4,1,11]]
private theorem forgetSlice370x0 : Span (ForgetGoal 370) 0 16 :=
  checked (ok:=forgetOK 370) (start:=0) forgetSound forgetSlice370x0Data (by decide +kernel)

private def forgetSlice370x16Data : List ForgetWitness := [.low,.cycle [4,5,7,8],.cycle [4,5,7,8],.cycle [0,4,1,11],.cycle [2,4,8,6],.cycle [2,4,8,6],.cycle [1,4,2,10],.cycle [0,4,1,11],.cycle [4,5,7,8],.cycle [0,4,3,11],.cycle [1,4,3,11],.cycle [0,4,1,11],.cycle [2,4,8,6],.cycle [0,4,3,11],.cycle [1,4,2,10],.cycle [0,4,1,11]]
private theorem forgetSlice370x16 : Span (ForgetGoal 370) 16 32 :=
  checked (ok:=forgetOK 370) (start:=16) forgetSound forgetSlice370x16Data (by decide +kernel)

private theorem forgetRow370 : ForgetRow 370 :=
  (splice 16 forgetSlice370x0 forgetSlice370x16)

private def forgetSlice371x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,6,8,7,12,9],.cycle [1,5,2,10],.cycle [0,5,1,11],.low,.cycle [0,5,3,11],.cycle [1,5,3,11],.cycle [0,5,1,11],.cycle [0,9,6,8,7,5,3,11],.cycle [0,5,3,11],.cycle [1,5,2,10],.cycle [0,5,1,11]]
private theorem forgetSlice371x0 : Span (ForgetGoal 371) 0 16 :=
  checked (ok:=forgetOK 371) (start:=0) forgetSound forgetSlice371x0Data (by decide +kernel)

private def forgetSlice371x16Data : List ForgetWitness := [.low,.cycle [4,5,7,8],.cycle [4,5,7,8],.cycle [0,5,1,11],.cycle [4,5,7,8],.cycle [4,5,7,8],.cycle [1,5,2,10],.cycle [0,5,1,11],.cycle [4,5,7,8],.cycle [0,5,3,11],.cycle [1,5,3,11],.cycle [0,5,1,11],.cycle [4,5,7,8],.cycle [0,5,3,11],.cycle [1,5,2,10],.cycle [0,5,1,11]]
private theorem forgetSlice371x16 : Span (ForgetGoal 371) 16 32 :=
  checked (ok:=forgetOK 371) (start:=16) forgetSound forgetSlice371x16Data (by decide +kernel)

private theorem forgetRow371 : ForgetRow 371 :=
  (splice 16 forgetSlice371x0 forgetSlice371x16)

private def forgetSlice372x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,6,8],.cycle [0,1,11],.cycle [0,3,10,12,9,7,6,8],.cycle [0,1,11],.cycle [0,2,6,8],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice372x0 : Span (ForgetGoal 372) 0 16 :=
  checked (ok:=forgetOK 372) (start:=0) forgetSound forgetSlice372x0Data (by decide +kernel)

private def forgetSlice372x16Data : List ForgetWitness := [.cycle [0,5,7,6,2,10,12,8],.cycle [0,1,11],.cycle [0,2,6,8],.cycle [0,1,11],.cycle [0,3,10,12,8,6,7,5],.cycle [0,1,11],.cycle [0,2,6,8],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice372x16 : Span (ForgetGoal 372) 16 32 :=
  checked (ok:=forgetOK 372) (start:=16) forgetSound forgetSlice372x16Data (by decide +kernel)

private theorem forgetRow372 : ForgetRow 372 :=
  (splice 16 forgetSlice372x0 forgetSlice372x16)

private def forgetSlice373x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,10,12,8,6,7,9],.cycle [0,1,11],.cycle [0,8,6,2,10,3,1,11],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice373x0 : Span (ForgetGoal 373) 0 16 :=
  checked (ok:=forgetOK 373) (start:=0) forgetSound forgetSlice373x0Data (by decide +kernel)

private def forgetSlice373x16Data : List ForgetWitness := [.cycle [1,5,7,9],.cycle [0,1,11],.cycle [1,5,7,9],.cycle [0,1,11],.cycle [1,5,7,9],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice373x16 : Span (ForgetGoal 373) 16 32 :=
  checked (ok:=forgetOK 373) (start:=16) forgetSound forgetSlice373x16Data (by decide +kernel)

private theorem forgetRow373 : ForgetRow 373 :=
  (splice 16 forgetSlice373x0 forgetSlice373x16)

private def forgetSlice374x0Data : List ForgetWitness := [.low,.cycle [0,2,6,8],.cycle [1,2,10,12,8,6,7,9],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [1,9,12,8,6,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice374x0 : Span (ForgetGoal 374) 0 16 :=
  checked (ok:=forgetOK 374) (start:=0) forgetSound forgetSlice374x0Data (by decide +kernel)

private def forgetSlice374x16Data : List ForgetWitness := [.cycle [2,5,7,6],.cycle [0,2,6,8],.cycle [2,5,7,6],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,5,7,6],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice374x16 : Span (ForgetGoal 374) 16 32 :=
  checked (ok:=forgetOK 374) (start:=16) forgetSound forgetSlice374x16Data (by decide +kernel)

private theorem forgetRow374 : ForgetRow 374 :=
  (splice 16 forgetSlice374x0 forgetSlice374x16)

private def forgetSlice375x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.low,.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice375x0 : Span (ForgetGoal 375) 0 16 :=
  checked (ok:=forgetOK 375) (start:=0) forgetSound forgetSlice375x0Data (by decide +kernel)

private def forgetSlice375x16Data : List ForgetWitness := [.low,.cycle [0,3,10,12,9,7,6,8],.cycle [0,8,6,2,10,3,1,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,8,6,2,10,3,4,11],.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice375x16 : Span (ForgetGoal 375) 16 32 :=
  checked (ok:=forgetOK 375) (start:=16) forgetSound forgetSlice375x16Data (by decide +kernel)

private theorem forgetRow375 : ForgetRow 375 :=
  (splice 16 forgetSlice375x0 forgetSlice375x16)

private def forgetSlice376x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice376x0 : Span (ForgetGoal 376) 0 16 :=
  checked (ok:=forgetOK 376) (start:=0) forgetSound forgetSlice376x0Data (by decide +kernel)

private def forgetSlice376x16Data : List ForgetWitness := [.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,8,12,9,7,5,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,8,6,2,10,3,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice376x16 : Span (ForgetGoal 376) 16 32 :=
  checked (ok:=forgetOK 376) (start:=16) forgetSound forgetSlice376x16Data (by decide +kernel)

private theorem forgetRow376 : ForgetRow 376 :=
  (splice 16 forgetSlice376x0 forgetSlice376x16)

private def forgetSlice377x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [2,5,7,6],.cycle [1,5,7,9],.cycle [0,5,1,11],.low,.cycle [0,5,3,10,12,9,1,11],.cycle [1,5,7,9],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [1,5,7,9],.cycle [0,5,1,11]]
private theorem forgetSlice377x0 : Span (ForgetGoal 377) 0 16 :=
  checked (ok:=forgetOK 377) (start:=0) forgetSound forgetSlice377x0Data (by decide +kernel)

private def forgetSlice377x16Data : List ForgetWitness := [.low,.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,7,6],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [0,8,12,9,7,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11]]
private theorem forgetSlice377x16 : Span (ForgetGoal 377) 16 32 :=
  checked (ok:=forgetOK 377) (start:=16) forgetSound forgetSlice377x16Data (by decide +kernel)

private theorem forgetRow377 : ForgetRow 377 :=
  (splice 16 forgetSlice377x0 forgetSlice377x16)

private def forgetSlice378x0Data : List ForgetWitness := [.low,.cycle [0,1,6,9,5,10,12,7],.cycle [0,2,8,7],.cycle [0,2,8,7],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,10,5,9,6,12,7],.cycle [0,1,6,9,5,10,12,7],.cycle [0,2,8,7],.cycle [0,2,8,7],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice378x0 : Span (ForgetGoal 378) 0 16 :=
  checked (ok:=forgetOK 378) (start:=0) forgetSound forgetSlice378x0Data (by decide +kernel)

private def forgetSlice378x16Data : List ForgetWitness := [.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice378x16 : Span (ForgetGoal 378) 16 32 :=
  checked (ok:=forgetOK 378) (start:=16) forgetSound forgetSlice378x16Data (by decide +kernel)

private theorem forgetRow378 : ForgetRow 378 :=
  (splice 16 forgetSlice378x0 forgetSlice378x16)

private def forgetSlice379x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,2,8,9,6,12,7],.low,.cycle [0,1,3,11],.cycle [0,7,8,9,6,1,3,11],.cycle [0,1,3,11],.low,.cycle [0,1,4,10,5,9,8,7],.cycle [1,2,8,9,5,10,12,6],.cycle [0,1,2,8,9,6,12,7],.cycle [0,7,8,9,6,1,3,11],.cycle [0,1,3,11],.cycle [0,7,8,9,6,1,3,11],.cycle [0,1,3,11]]
private theorem forgetSlice379x0 : Span (ForgetGoal 379) 0 16 :=
  checked (ok:=forgetOK 379) (start:=0) forgetSound forgetSlice379x0Data (by decide +kernel)

private def forgetSlice379x16Data : List ForgetWitness := [.low,.cycle [0,1,5,11],.cycle [1,5,9,6],.cycle [0,1,5,11],.cycle [1,3,11,5],.cycle [0,1,3,11],.cycle [1,3,11,5],.cycle [0,1,3,11],.cycle [1,4,10,5],.cycle [0,1,5,11],.cycle [1,4,10,5],.cycle [0,1,5,11],.cycle [1,3,11,5],.cycle [0,1,3,11],.cycle [1,3,11,5],.cycle [0,1,3,11]]
private theorem forgetSlice379x16 : Span (ForgetGoal 379) 16 32 :=
  checked (ok:=forgetOK 379) (start:=16) forgetSound forgetSlice379x16Data (by decide +kernel)

private theorem forgetRow379 : ForgetRow 379 :=
  (splice 16 forgetSlice379x0 forgetSlice379x16)

private def forgetSlice380x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,8,7],.low,.cycle [0,2,3,11],.cycle [0,7,12,6,1,2,3,11],.cycle [0,2,3,11],.low,.cycle [0,2,8,7],.cycle [0,7,8,2,4,10,5,11],.cycle [0,2,8,7],.cycle [0,7,8,2,4,10,5,11],.cycle [0,2,3,11],.cycle [0,7,8,2,4,10,5,11],.cycle [0,2,3,11]]
private theorem forgetSlice380x0 : Span (ForgetGoal 380) 0 16 :=
  checked (ok:=forgetOK 380) (start:=0) forgetSound forgetSlice380x0Data (by decide +kernel)

private def forgetSlice380x16Data : List ForgetWitness := [.low,.cycle [0,2,5,11],.cycle [2,5,9,8],.cycle [0,2,5,11],.cycle [2,3,11,5],.cycle [0,2,3,11],.cycle [2,3,11,5],.cycle [0,2,3,11],.cycle [2,4,10,5],.cycle [0,2,5,11],.cycle [2,4,10,5],.cycle [0,2,5,11],.cycle [2,3,11,5],.cycle [0,2,3,11],.cycle [2,3,11,5],.cycle [0,2,3,11]]
private theorem forgetSlice380x16 : Span (ForgetGoal 380) 16 32 :=
  checked (ok:=forgetOK 380) (start:=16) forgetSound forgetSlice380x16Data (by decide +kernel)

private theorem forgetRow380 : ForgetRow 380 :=
  (splice 16 forgetSlice380x0 forgetSlice380x16)

private def forgetSlice381x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [0,7,8,9,6,1,3,11],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [0,7,8,9,6,1,3,11],.cycle [0,3,11],.cycle [2,3,4,10,12,6,9,8],.cycle [0,3,11],.cycle [0,7,8,9,6,1,3,11],.cycle [0,3,11]]
private theorem forgetSlice381x0 : Span (ForgetGoal 381) 0 16 :=
  checked (ok:=forgetOK 381) (start:=0) forgetSound forgetSlice381x0Data (by decide +kernel)

private def forgetSlice381x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11]]
private theorem forgetSlice381x16 : Span (ForgetGoal 381) 16 32 :=
  checked (ok:=forgetOK 381) (start:=16) forgetSound forgetSlice381x16Data (by decide +kernel)

private theorem forgetRow381 : ForgetRow 381 :=
  (splice 16 forgetSlice381x0 forgetSlice381x16)

private def forgetSlice382x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,6,12,10,5,11],.low,.cycle [0,4,2,8,9,6,12,7],.cycle [0,7,8,2,4,10,5,11],.cycle [0,4,1,6,12,10,5,11],.low,.cycle [0,4,3,11],.cycle [0,7,12,6,1,4,3,11],.cycle [0,4,3,11],.cycle [0,7,8,2,4,10,5,11],.cycle [0,4,3,11],.cycle [0,7,8,2,4,10,5,11],.cycle [0,4,3,11]]
private theorem forgetSlice382x0 : Span (ForgetGoal 382) 0 16 :=
  checked (ok:=forgetOK 382) (start:=0) forgetSound forgetSlice382x0Data (by decide +kernel)

private def forgetSlice382x16Data : List ForgetWitness := [.low,.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10],.cycle [4,5,10]]
private theorem forgetSlice382x16 : Span (ForgetGoal 382) 16 32 :=
  checked (ok:=forgetOK 382) (start:=16) forgetSound forgetSlice382x16Data (by decide +kernel)

private theorem forgetRow382 : ForgetRow 382 :=
  (splice 16 forgetSlice382x0 forgetSlice382x16)

private def forgetSlice383x0Data : List ForgetWitness := [.iso 29 [0,3,1,4,2,10,6,8,7,11,5,9,12],.cycle [0,5,11],.cycle [1,5,9,6],.cycle [0,5,11],.cycle [2,5,9,8],.cycle [0,5,11],.cycle [1,5,9,6],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11]]
private theorem forgetSlice383x0 : Span (ForgetGoal 383) 0 16 :=
  checked (ok:=forgetOK 383) (start:=0) forgetSound forgetSlice383x0Data (by decide +kernel)

private def forgetSlice383x16Data : List ForgetWitness := [.cycle [4,5,10],.cycle [0,5,11],.cycle [4,5,10],.cycle [0,5,11],.cycle [4,5,10],.cycle [0,5,11],.cycle [4,5,10],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11]]
private theorem forgetSlice383x16 : Span (ForgetGoal 383) 16 32 :=
  checked (ok:=forgetOK 383) (start:=16) forgetSound forgetSlice383x16Data (by decide +kernel)

private theorem forgetRow383 : ForgetRow 383 :=
  (splice 16 forgetSlice383x0 forgetSlice383x16)

theorem forgetGroup336 : Span ForgetRow 336 384 :=
  (splice 360 (splice 348 (splice 342 (splice 339 (splice 337 (rowUnit 336 forgetRow336) (splice 338 (rowUnit 337 forgetRow337) (rowUnit 338 forgetRow338))) (splice 340 (rowUnit 339 forgetRow339) (splice 341 (rowUnit 340 forgetRow340) (rowUnit 341 forgetRow341)))) (splice 345 (splice 343 (rowUnit 342 forgetRow342) (splice 344 (rowUnit 343 forgetRow343) (rowUnit 344 forgetRow344))) (splice 346 (rowUnit 345 forgetRow345) (splice 347 (rowUnit 346 forgetRow346) (rowUnit 347 forgetRow347))))) (splice 354 (splice 351 (splice 349 (rowUnit 348 forgetRow348) (splice 350 (rowUnit 349 forgetRow349) (rowUnit 350 forgetRow350))) (splice 352 (rowUnit 351 forgetRow351) (splice 353 (rowUnit 352 forgetRow352) (rowUnit 353 forgetRow353)))) (splice 357 (splice 355 (rowUnit 354 forgetRow354) (splice 356 (rowUnit 355 forgetRow355) (rowUnit 356 forgetRow356))) (splice 358 (rowUnit 357 forgetRow357) (splice 359 (rowUnit 358 forgetRow358) (rowUnit 359 forgetRow359)))))) (splice 372 (splice 366 (splice 363 (splice 361 (rowUnit 360 forgetRow360) (splice 362 (rowUnit 361 forgetRow361) (rowUnit 362 forgetRow362))) (splice 364 (rowUnit 363 forgetRow363) (splice 365 (rowUnit 364 forgetRow364) (rowUnit 365 forgetRow365)))) (splice 369 (splice 367 (rowUnit 366 forgetRow366) (splice 368 (rowUnit 367 forgetRow367) (rowUnit 368 forgetRow368))) (splice 370 (rowUnit 369 forgetRow369) (splice 371 (rowUnit 370 forgetRow370) (rowUnit 371 forgetRow371))))) (splice 378 (splice 375 (splice 373 (rowUnit 372 forgetRow372) (splice 374 (rowUnit 373 forgetRow373) (rowUnit 374 forgetRow374))) (splice 376 (rowUnit 375 forgetRow375) (splice 377 (rowUnit 376 forgetRow376) (rowUnit 377 forgetRow377)))) (splice 381 (splice 379 (rowUnit 378 forgetRow378) (splice 380 (rowUnit 379 forgetRow379) (rowUnit 380 forgetRow380))) (splice 382 (rowUnit 381 forgetRow381) (splice 383 (rowUnit 382 forgetRow382) (rowUnit 383 forgetRow383)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
