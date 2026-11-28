import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice288x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6],.cycle [0,2,11,7],.cycle [0,1,10,6],.cycle [0,3,10,6],.cycle [0,1,10,3],.cycle [0,2,11,7],.cycle [0,1,10,3],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7]]
private theorem forgetSlice288x0 : Span (ForgetGoal 288) 0 16 :=
  checked (ok:=forgetOK 288) (start:=0) forgetSound forgetSlice288x0Data (by decide +kernel)

private def forgetSlice288x16Data : List ForgetWitness := [.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,5,6],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7],.cycle [0,4,7]]
private theorem forgetSlice288x16 : Span (ForgetGoal 288) 16 32 :=
  checked (ok:=forgetOK 288) (start:=16) forgetSound forgetSlice288x16Data (by decide +kernel)

private theorem forgetRow288 : ForgetRow 288 :=
  (splice 16 forgetSlice288x0 forgetSlice288x16)

private def forgetSlice289x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,4,7,11],.cycle [0,1,4,7],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice289x0 : Span (ForgetGoal 289) 0 16 :=
  checked (ok:=forgetOK 289) (start:=0) forgetSound forgetSlice289x0Data (by decide +kernel)

private def forgetSlice289x16Data : List ForgetWitness := [.cycle [1,5,6,10],.cycle [0,1,5,6],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,4,7,11],.cycle [0,1,4,7],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice289x16 : Span (ForgetGoal 289) 16 32 :=
  checked (ok:=forgetOK 289) (start:=16) forgetSound forgetSlice289x16Data (by decide +kernel)

private theorem forgetRow289 : ForgetRow 289 :=
  (splice 16 forgetSlice289x0 forgetSlice289x16)

private def forgetSlice290x0Data : List ForgetWitness := [.low,.cycle [0,2,11,7],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,8,9],.cycle [0,2,11,7],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,4,7,11],.cycle [0,2,4,7],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,8,4],.cycle [0,2,4,7],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice290x0 : Span (ForgetGoal 290) 0 16 :=
  checked (ok:=forgetOK 290) (start:=0) forgetSound forgetSlice290x0Data (by decide +kernel)

private def forgetSlice290x16Data : List ForgetWitness := [.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice290x16 : Span (ForgetGoal 290) 16 32 :=
  checked (ok:=forgetOK 290) (start:=16) forgetSound forgetSlice290x16Data (by decide +kernel)

private theorem forgetRow290 : ForgetRow 290 :=
  (splice 16 forgetSlice290x0 forgetSlice290x16)

private def forgetSlice291x0Data : List ForgetWitness := [.low,.cycle [0,3,10,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,8,9],.cycle [0,3,10,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice291x0 : Span (ForgetGoal 291) 0 16 :=
  checked (ok:=forgetOK 291) (start:=0) forgetSound forgetSlice291x0Data (by decide +kernel)

private def forgetSlice291x16Data : List ForgetWitness := [.cycle [3,5,6,10],.cycle [0,3,5,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,5,9],.cycle [0,3,5,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice291x16 : Span (ForgetGoal 291) 16 32 :=
  checked (ok:=forgetOK 291) (start:=16) forgetSound forgetSlice291x16Data (by decide +kernel)

private theorem forgetRow291 : ForgetRow 291 :=
  (splice 16 forgetSlice291x0 forgetSlice291x16)

private def forgetSlice292x0Data : List ForgetWitness := [.low,.cycle [0,4,7],.cycle [1,4,7,11],.cycle [0,4,7],.cycle [2,4,7,11],.cycle [0,4,7],.cycle [1,4,2,11],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7]]
private theorem forgetSlice292x0 : Span (ForgetGoal 292) 0 16 :=
  checked (ok:=forgetOK 292) (start:=0) forgetSound forgetSlice292x0Data (by decide +kernel)

private def forgetSlice292x16Data : List ForgetWitness := [.cycle [4,5,9,8],.cycle [0,4,7],.cycle [1,4,7,11],.cycle [0,4,7],.cycle [2,4,5,9],.cycle [0,4,7],.cycle [1,4,2,11],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7],.cycle [3,4,8],.cycle [0,4,7]]
private theorem forgetSlice292x16 : Span (ForgetGoal 292) 16 32 :=
  checked (ok:=forgetOK 292) (start:=16) forgetSound forgetSlice292x16Data (by decide +kernel)

private theorem forgetRow292 : ForgetRow 292 :=
  (splice 16 forgetSlice292x0 forgetSlice292x16)

private def forgetSlice293x0Data : List ForgetWitness := [.low,.cycle [0,5,6],.cycle [1,5,6,10],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [3,5,6,10],.cycle [0,5,6],.cycle [1,5,3,10],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6]]
private theorem forgetSlice293x0 : Span (ForgetGoal 293) 0 16 :=
  checked (ok:=forgetOK 293) (start:=0) forgetSound forgetSlice293x0Data (by decide +kernel)

private def forgetSlice293x16Data : List ForgetWitness := [.cycle [4,5,9,8],.cycle [0,5,6],.cycle [1,5,6,10],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [3,5,4,8],.cycle [0,5,6],.cycle [1,5,3,10],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6],.cycle [2,5,9],.cycle [0,5,6]]
private theorem forgetSlice293x16 : Span (ForgetGoal 293) 16 32 :=
  checked (ok:=forgetOK 293) (start:=16) forgetSound forgetSlice293x16Data (by decide +kernel)

private theorem forgetRow293 : ForgetRow 293 :=
  (splice 16 forgetSlice293x0 forgetSlice293x16)

private def forgetSlice294x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,3,6,9],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,4,8,7,6,3,10,11],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,3,6,9],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9]]
private theorem forgetSlice294x0 : Span (ForgetGoal 294) 0 16 :=
  checked (ok:=forgetOK 294) (start:=0) forgetSound forgetSlice294x0Data (by decide +kernel)

private def forgetSlice294x16Data : List ForgetWitness := [.cycle [0,5,10,11],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,3,6,9],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,5,10,11],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9],.cycle [0,3,6,9],.cycle [0,1,9],.cycle [0,2,11],.cycle [0,1,9]]
private theorem forgetSlice294x16 : Span (ForgetGoal 294) 16 32 :=
  checked (ok:=forgetOK 294) (start:=16) forgetSound forgetSlice294x16Data (by decide +kernel)

private theorem forgetRow294 : ForgetRow 294 :=
  (splice 16 forgetSlice294x0 forgetSlice294x16)

private def forgetSlice295x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [1,2,7,8],.cycle [0,1,9],.cycle [1,3,6,9],.cycle [0,1,9],.cycle [1,2,7,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9]]
private theorem forgetSlice295x0 : Span (ForgetGoal 295) 0 16 :=
  checked (ok:=forgetOK 295) (start:=0) forgetSound forgetSlice295x0Data (by decide +kernel)

private def forgetSlice295x16Data : List ForgetWitness := [.cycle [1,5,10,11,2,7,6,9],.cycle [0,1,9],.cycle [1,2,7,8],.cycle [0,1,9],.cycle [1,3,6,9],.cycle [0,1,9],.cycle [1,2,7,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9],.cycle [1,4,8],.cycle [0,1,9]]
private theorem forgetSlice295x16 : Span (ForgetGoal 295) 16 32 :=
  checked (ok:=forgetOK 295) (start:=16) forgetSound forgetSlice295x16Data (by decide +kernel)

private theorem forgetRow295 : ForgetRow 295 :=
  (splice 16 forgetSlice295x0 forgetSlice295x16)

private def forgetSlice296x0Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,7,8],.cycle [0,2,11],.cycle [2,3,6,7],.cycle [0,2,11],.cycle [1,2,7,8],.cycle [0,2,11],.cycle [2,4,8,7],.cycle [0,2,11],.cycle [1,2,4,8],.cycle [0,2,11],.cycle [2,3,6,7],.cycle [0,2,11],.cycle [1,2,4,8],.cycle [0,2,11]]
private theorem forgetSlice296x0 : Span (ForgetGoal 296) 0 16 :=
  checked (ok:=forgetOK 296) (start:=0) forgetSound forgetSlice296x0Data (by decide +kernel)

private def forgetSlice296x16Data : List ForgetWitness := [.cycle [2,5,10,11],.cycle [0,2,11],.cycle [1,2,7,8],.cycle [0,2,11],.cycle [2,3,6,7],.cycle [0,2,11],.cycle [1,2,7,8],.cycle [0,2,11],.cycle [2,4,8,7],.cycle [0,2,11],.cycle [1,2,4,8],.cycle [0,2,11],.cycle [2,3,6,7],.cycle [0,2,11],.cycle [1,2,4,8],.cycle [0,2,11]]
private theorem forgetSlice296x16 : Span (ForgetGoal 296) 16 32 :=
  checked (ok:=forgetOK 296) (start:=16) forgetSound forgetSlice296x16Data (by decide +kernel)

private theorem forgetRow296 : ForgetRow 296 :=
  (splice 16 forgetSlice296x0 forgetSlice296x16)

private def forgetSlice297x0Data : List ForgetWitness := [.low,.cycle [0,3,6,9],.cycle [1,3,6,9],.cycle [0,3,1,9],.cycle [2,3,6,7],.cycle [0,3,2,11],.cycle [1,3,6,9],.cycle [0,3,1,9],.cycle [0,9,1,8,4,3,10,11],.cycle [0,3,6,9],.cycle [1,3,4,8],.cycle [0,3,1,9],.cycle [2,3,6,7],.cycle [0,3,2,11],.cycle [1,3,4,8],.cycle [0,3,1,9]]
private theorem forgetSlice297x0 : Span (ForgetGoal 297) 0 16 :=
  checked (ok:=forgetOK 297) (start:=0) forgetSound forgetSlice297x0Data (by decide +kernel)

private def forgetSlice297x16Data : List ForgetWitness := [.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10]]
private theorem forgetSlice297x16 : Span (ForgetGoal 297) 16 32 :=
  checked (ok:=forgetOK 297) (start:=16) forgetSound forgetSlice297x16Data (by decide +kernel)

private theorem forgetRow297 : ForgetRow 297 :=
  (splice 16 forgetSlice297x0 forgetSlice297x16)

private def forgetSlice298x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8],.low,.cycle [0,4,2,11],.cycle [1,4,8],.cycle [1,4,8],.low,.cycle [0,4,3,6,7,8,1,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,8,7],.cycle [0,4,2,11],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice298x0 : Span (ForgetGoal 298) 0 16 :=
  checked (ok:=forgetOK 298) (start:=0) forgetSound forgetSlice298x0Data (by decide +kernel)

private def forgetSlice298x16Data : List ForgetWitness := [.low,.cycle [0,4,8,7,6,3,10,11],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,8,7],.cycle [0,4,2,11],.cycle [1,4,8],.cycle [1,4,8],.cycle [3,4,5,10],.cycle [3,4,5,10],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,8,7],.cycle [0,4,2,11],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice298x16 : Span (ForgetGoal 298) 16 32 :=
  checked (ok:=forgetOK 298) (start:=16) forgetSound forgetSlice298x16Data (by decide +kernel)

private theorem forgetRow298 : ForgetRow 298 :=
  (splice 16 forgetSlice298x0 forgetSlice298x16)

private def forgetSlice299x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,9],.low,.cycle [0,5,2,11],.cycle [2,5,10,11],.cycle [0,5,1,9],.low,.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10]]
private theorem forgetSlice299x0 : Span (ForgetGoal 299) 0 16 :=
  checked (ok:=forgetOK 299) (start:=0) forgetSound forgetSlice299x0Data (by decide +kernel)

private def forgetSlice299x16Data : List ForgetWitness := [.low,.cycle [0,5,10,11],.cycle [1,5,4,8],.cycle [0,5,1,9],.cycle [2,5,10,11],.cycle [0,5,2,11],.cycle [1,5,4,8],.cycle [0,5,1,9],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10]]
private theorem forgetSlice299x16 : Span (ForgetGoal 299) 16 32 :=
  checked (ok:=forgetOK 299) (start:=16) forgetSound forgetSlice299x16Data (by decide +kernel)

private theorem forgetRow299 : ForgetRow 299 :=
  (splice 16 forgetSlice299x0 forgetSlice299x16)

private def forgetSlice300x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,5,11,1,7,6],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,9,6],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,9,6],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice300x0 : Span (ForgetGoal 300) 0 16 :=
  checked (ok:=forgetOK 300) (start:=0) forgetSound forgetSlice300x0Data (by decide +kernel)

private def forgetSlice300x16Data : List ForgetWitness := [.cycle [0,5,9,6],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,5],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,9,5],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,5],.cycle [0,1,7,6],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice300x16 : Span (ForgetGoal 300) 16 32 :=
  checked (ok:=forgetOK 300) (start:=16) forgetSound forgetSlice300x16Data (by decide +kernel)

private theorem forgetRow300 : ForgetRow 300 :=
  (splice 16 forgetSlice300x0 forgetSlice300x16)

private def forgetSlice301x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6],.cycle [1,2,10,11],.cycle [0,1,2,10],.cycle [1,3,8,7],.cycle [0,1,7,6],.cycle [1,2,10,11],.cycle [0,1,2,10],.cycle [1,4,9,6,7,8,5,11],.cycle [0,1,7,6],.cycle [1,2,10,11],.cycle [0,1,2,10],.cycle [1,3,8,7],.cycle [0,1,7,6],.cycle [1,2,10,11],.cycle [0,1,2,10]]
private theorem forgetSlice301x0 : Span (ForgetGoal 301) 0 16 :=
  checked (ok:=forgetOK 301) (start:=0) forgetSound forgetSlice301x0Data (by decide +kernel)

private def forgetSlice301x16Data : List ForgetWitness := [.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice301x16 : Span (ForgetGoal 301) 16 32 :=
  checked (ok:=forgetOK 301) (start:=16) forgetSound forgetSlice301x16Data (by decide +kernel)

private theorem forgetRow301 : ForgetRow 301 :=
  (splice 16 forgetSlice301x0 forgetSlice301x16)

private def forgetSlice302x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,10],.low,.cycle [0,2,10],.cycle [1,2,10,11],.cycle [0,2,10],.low,.cycle [0,2,10],.cycle [1,2,10,11],.cycle [0,2,10],.cycle [0,6,9,5,8,3,2,10],.cycle [0,2,10],.cycle [1,2,10,11],.cycle [0,2,10]]
private theorem forgetSlice302x0 : Span (ForgetGoal 302) 0 16 :=
  checked (ok:=forgetOK 302) (start:=0) forgetSound forgetSlice302x0Data (by decide +kernel)

private def forgetSlice302x16Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [1,2,5,11],.cycle [0,2,10],.cycle [2,3,8,5],.cycle [0,2,10],.cycle [1,2,5,11],.cycle [0,2,10],.cycle [2,4,9,5],.cycle [0,2,10],.cycle [1,2,5,11],.cycle [0,2,10],.cycle [2,3,8,5],.cycle [0,2,10],.cycle [1,2,5,11],.cycle [0,2,10]]
private theorem forgetSlice302x16 : Span (ForgetGoal 302) 16 32 :=
  checked (ok:=forgetOK 302) (start:=16) forgetSound forgetSlice302x16Data (by decide +kernel)

private theorem forgetRow302 : ForgetRow 302 :=
  (splice 16 forgetSlice302x0 forgetSlice302x16)

private def forgetSlice303x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,7],.low,.cycle [0,3,2,10],.cycle [1,3,8,7],.cycle [0,3,2,10],.low,.cycle [0,3,4,9,5,8,7,6],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [0,6,9,5,8,3,2,10],.cycle [0,3,2,10],.cycle [1,3,8,7],.cycle [0,3,2,10]]
private theorem forgetSlice303x0 : Span (ForgetGoal 303) 0 16 :=
  checked (ok:=forgetOK 303) (start:=0) forgetSound forgetSlice303x0Data (by decide +kernel)

private def forgetSlice303x16Data : List ForgetWitness := [.low,.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8]]
private theorem forgetSlice303x16 : Span (ForgetGoal 303) 16 32 :=
  checked (ok:=forgetOK 303) (start:=16) forgetSound forgetSlice303x16Data (by decide +kernel)

private theorem forgetRow303 : ForgetRow 303 :=
  (splice 16 forgetSlice303x0 forgetSlice303x16)

private def forgetSlice304x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,9,6],.low,.cycle [0,4,2,10],.cycle [1,4,2,10,11,5,8,7],.cycle [0,4,2,10],.low,.cycle [0,4,9,6],.cycle [1,4,3,8,5,9,6,7],.cycle [0,4,9,6],.cycle [0,6,7,8,3,4,2,10],.cycle [0,4,2,10],.cycle [0,6,7,8,3,4,2,10],.cycle [0,4,2,10]]
private theorem forgetSlice304x0 : Span (ForgetGoal 304) 0 16 :=
  checked (ok:=forgetOK 304) (start:=0) forgetSound forgetSlice304x0Data (by decide +kernel)

private def forgetSlice304x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice304x16 : Span (ForgetGoal 304) 16 32 :=
  checked (ok:=forgetOK 304) (start:=16) forgetSound forgetSlice304x16Data (by decide +kernel)

private theorem forgetRow304 : ForgetRow 304 :=
  (splice 16 forgetSlice304x0 forgetSlice304x16)

private def forgetSlice305x0Data : List ForgetWitness := [.iso 23 [1,0,2,4,3,7,6,11,9,8,10,5],.cycle [0,5,9,6],.cycle [1,5,11],.cycle [1,5,11],.cycle [2,5,11,10],.cycle [0,5,2,10],.cycle [1,5,11],.cycle [1,5,11],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,5,11],.cycle [1,5,11],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice305x0 : Span (ForgetGoal 305) 0 16 :=
  checked (ok:=forgetOK 305) (start:=0) forgetSound forgetSlice305x0Data (by decide +kernel)

private def forgetSlice305x16Data : List ForgetWitness := [.cycle [4,5,9],.cycle [4,5,9],.cycle [1,5,11],.cycle [1,5,11],.cycle [4,5,9],.cycle [4,5,9],.cycle [1,5,11],.cycle [1,5,11],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,5,11],.cycle [1,5,11],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice305x16 : Span (ForgetGoal 305) 16 32 :=
  checked (ok:=forgetOK 305) (start:=16) forgetSound forgetSlice305x16Data (by decide +kernel)

private theorem forgetRow305 : ForgetRow 305 :=
  (splice 16 forgetSlice305x0 forgetSlice305x16)

private def forgetSlice306x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,3,7,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,4,9,1,11,6,2,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,3,7,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11]]
private theorem forgetSlice306x0 : Span (ForgetGoal 306) 0 16 :=
  checked (ok:=forgetOK 306) (start:=0) forgetSound forgetSlice306x0Data (by decide +kernel)

private def forgetSlice306x16Data : List ForgetWitness := [.cycle [0,5,8,3,7,9,1,11],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,3,7,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,4,9,1,11,6,2,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11],.cycle [0,3,7,10],.cycle [0,1,11],.cycle [0,2,10],.cycle [0,1,11]]
private theorem forgetSlice306x16 : Span (ForgetGoal 306) 16 32 :=
  checked (ok:=forgetOK 306) (start:=16) forgetSound forgetSlice306x16Data (by decide +kernel)

private theorem forgetRow306 : ForgetRow 306 :=
  (splice 16 forgetSlice306x0 forgetSlice306x16)

private def forgetSlice307x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,6,11],.cycle [0,1,11],.cycle [1,3,7,9],.cycle [0,1,11],.cycle [1,2,6,11],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11]]
private theorem forgetSlice307x0 : Span (ForgetGoal 307) 0 16 :=
  checked (ok:=forgetOK 307) (start:=0) forgetSound forgetSlice307x0Data (by decide +kernel)

private def forgetSlice307x16Data : List ForgetWitness := [.cycle [0,10,2,6,8,5,1,11],.cycle [0,1,11],.cycle [1,2,6,11],.cycle [0,1,11],.cycle [1,3,7,9],.cycle [0,1,11],.cycle [1,2,6,11],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11],.cycle [1,4,9],.cycle [0,1,11]]
private theorem forgetSlice307x16 : Span (ForgetGoal 307) 16 32 :=
  checked (ok:=forgetOK 307) (start:=16) forgetSound forgetSlice307x16Data (by decide +kernel)

private theorem forgetRow307 : ForgetRow 307 :=
  (splice 16 forgetSlice307x0 forgetSlice307x16)

private def forgetSlice308x0Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [1,2,6,11],.cycle [0,2,10],.cycle [2,3,7,10],.cycle [0,2,10],.cycle [1,2,6,11],.cycle [0,2,10],.cycle [0,10,7,9,4,2,6,11],.cycle [0,2,10],.cycle [1,2,4,9],.cycle [0,2,10],.cycle [2,3,7,10],.cycle [0,2,10],.cycle [1,2,4,9],.cycle [0,2,10]]
private theorem forgetSlice308x0 : Span (ForgetGoal 308) 0 16 :=
  checked (ok:=forgetOK 308) (start:=0) forgetSound forgetSlice308x0Data (by decide +kernel)

private def forgetSlice308x16Data : List ForgetWitness := [.cycle [2,5,8,6],.cycle [0,2,10],.cycle [1,2,6,11],.cycle [0,2,10],.cycle [2,3,7,10],.cycle [0,2,10],.cycle [1,2,6,11],.cycle [0,2,10],.cycle [2,5,8,6],.cycle [0,2,10],.cycle [1,2,4,9],.cycle [0,2,10],.cycle [2,3,7,10],.cycle [0,2,10],.cycle [1,2,4,9],.cycle [0,2,10]]
private theorem forgetSlice308x16 : Span (ForgetGoal 308) 16 32 :=
  checked (ok:=forgetOK 308) (start:=16) forgetSound forgetSlice308x16Data (by decide +kernel)

private theorem forgetRow308 : ForgetRow 308 :=
  (splice 16 forgetSlice308x0 forgetSlice308x16)

private def forgetSlice309x0Data : List ForgetWitness := [.low,.cycle [0,3,7,10],.cycle [1,3,7,9],.cycle [0,3,1,11],.cycle [2,3,7,10],.cycle [0,3,2,10],.cycle [1,3,7,9],.cycle [0,3,1,11],.cycle [3,4,9,7],.cycle [0,3,7,10],.cycle [1,3,4,9],.cycle [0,3,1,11],.cycle [2,3,7,10],.cycle [0,3,2,10],.cycle [1,3,4,9],.cycle [0,3,1,11]]
private theorem forgetSlice309x0 : Span (ForgetGoal 309) 0 16 :=
  checked (ok:=forgetOK 309) (start:=0) forgetSound forgetSlice309x0Data (by decide +kernel)

private def forgetSlice309x16Data : List ForgetWitness := [.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8]]
private theorem forgetSlice309x16 : Span (ForgetGoal 309) 16 32 :=
  checked (ok:=forgetOK 309) (start:=16) forgetSound forgetSlice309x16Data (by decide +kernel)

private theorem forgetRow309 : ForgetRow 309 :=
  (splice 16 forgetSlice309x0 forgetSlice309x16)

private def forgetSlice310x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9],.low,.cycle [0,4,2,10],.cycle [1,4,9],.cycle [1,4,9],.low,.cycle [3,4,9,7],.cycle [1,4,9],.cycle [1,4,9],.cycle [3,4,9,7],.cycle [0,4,2,10],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice310x0 : Span (ForgetGoal 310) 0 16 :=
  checked (ok:=forgetOK 310) (start:=0) forgetSound forgetSlice310x0Data (by decide +kernel)

private def forgetSlice310x16Data : List ForgetWitness := [.low,.cycle [0,4,9,1,11,6,2,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [0,10,2,4,5,8,6,11],.cycle [0,4,2,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [3,4,5,8],.cycle [3,4,5,8],.cycle [1,4,9],.cycle [1,4,9],.cycle [3,4,5,8],.cycle [0,4,2,10],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice310x16 : Span (ForgetGoal 310) 16 32 :=
  checked (ok:=forgetOK 310) (start:=16) forgetSound forgetSlice310x16Data (by decide +kernel)

private theorem forgetRow310 : ForgetRow 310 :=
  (splice 16 forgetSlice310x0 forgetSlice310x16)

private def forgetSlice311x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,10],.cycle [2,5,8,6],.cycle [0,5,1,11],.low,.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8]]
private theorem forgetSlice311x0 : Span (ForgetGoal 311) 0 16 :=
  checked (ok:=forgetOK 311) (start:=0) forgetSound forgetSlice311x0Data (by decide +kernel)

private def forgetSlice311x16Data : List ForgetWitness := [.low,.cycle [0,5,8,3,7,9,1,11],.cycle [1,5,4,9],.cycle [0,5,1,11],.cycle [2,5,8,6],.cycle [0,5,2,10],.cycle [1,5,4,9],.cycle [0,5,1,11],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8]]
private theorem forgetSlice311x16 : Span (ForgetGoal 311) 16 32 :=
  checked (ok:=forgetOK 311) (start:=16) forgetSound forgetSlice311x16Data (by decide +kernel)

private theorem forgetRow311 : ForgetRow 311 :=
  (splice 16 forgetSlice311x0 forgetSlice311x16)

private def forgetSlice312x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,2],.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,9,2,8,7,6,4],.cycle [0,2,8,3],.cycle [0,1,9,2]]
private theorem forgetSlice312x0 : Span (ForgetGoal 312) 0 16 :=
  checked (ok:=forgetOK 312) (start:=0) forgetSound forgetSlice312x0Data (by decide +kernel)

private def forgetSlice312x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,3,10,5],.cycle [0,2,8,3],.cycle [0,1,9,2],.low,.cycle [0,1,9,2,8,3,10,5],.cycle [0,2,8,3,10,11,6,4],.cycle [0,1,9,2],.cycle [0,3,10,5],.cycle [0,3,10,5],.cycle [0,2,8,3],.cycle [0,1,9,2]]
private theorem forgetSlice312x16 : Span (ForgetGoal 312) 16 32 :=
  checked (ok:=forgetOK 312) (start:=16) forgetSound forgetSlice312x16Data (by decide +kernel)

private theorem forgetRow312 : ForgetRow 312 :=
  (splice 16 forgetSlice312x0 forgetSlice312x16)

private def forgetSlice313x0Data : List ForgetWitness := [.low,.iso 24 [3,2,5,0,4,6,1,9,8,10,7,11],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,6,7],.cycle [1,4,6,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice313x0 : Span (ForgetGoal 313) 0 16 :=
  checked (ok:=forgetOK 313) (start:=0) forgetSound forgetSlice313x0Data (by decide +kernel)

private def forgetSlice313x16Data : List ForgetWitness := [.cycle [1,5,10,11,9,2,8,7],.cycle [1,5,10,11,9,2,8,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,6,7],.cycle [1,4,6,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice313x16 : Span (ForgetGoal 313) 16 32 :=
  checked (ok:=forgetOK 313) (start:=16) forgetSound forgetSlice313x16Data (by decide +kernel)

private theorem forgetRow313 : ForgetRow 313 :=
  (splice 16 forgetSlice313x0 forgetSlice313x16)

private def forgetSlice314x0Data : List ForgetWitness := [.low,.iso 25 [1,3,5,4,0,7,8,6,2,9,10,11],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,7,8,2,4,6,11,9],.cycle [1,7,8,2,4,6,11,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice314x0 : Span (ForgetGoal 314) 0 16 :=
  checked (ok:=forgetOK 314) (start:=0) forgetSound forgetSlice314x0Data (by decide +kernel)

private def forgetSlice314x16Data : List ForgetWitness := [.cycle [1,7,6,11,10,5,2,9],.cycle [1,7,6,11,10,5,2,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,7,6,11,10,5,2,9],.cycle [1,7,6,11,10,5,2,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice314x16 : Span (ForgetGoal 314) 16 32 :=
  checked (ok:=forgetOK 314) (start:=16) forgetSound forgetSlice314x16Data (by decide +kernel)

private theorem forgetRow314 : ForgetRow 314 :=
  (splice 16 forgetSlice314x0 forgetSlice314x16)

private def forgetSlice315x0Data : List ForgetWitness := [.low,.iso 26 [2,1,5,4,0,7,8,10,6,3,9,11],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [1,7,6,4,3,8,2,9],.cycle [1,7,6,4,3,8,2,9],.cycle [1,3,8,7],.cycle [1,3,8,7],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8]]
private theorem forgetSlice315x0 : Span (ForgetGoal 315) 0 16 :=
  checked (ok:=forgetOK 315) (start:=0) forgetSound forgetSlice315x0Data (by decide +kernel)

private def forgetSlice315x16Data : List ForgetWitness := [.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8]]
private theorem forgetSlice315x16 : Span (ForgetGoal 315) 16 32 :=
  checked (ok:=forgetOK 315) (start:=16) forgetSound forgetSlice315x16Data (by decide +kernel)

private theorem forgetRow315 : ForgetRow 315 :=
  (splice 16 forgetSlice315x0 forgetSlice315x16)

private def forgetSlice316x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,6,7],.low,.cycle [1,7,8,2,4,6,11,9],.cycle [1,4,2,9],.cycle [1,4,2,9],.low,.cycle [1,7,6,4,3,8,2,9],.cycle [1,4,6,7],.cycle [1,4,6,7],.cycle [2,4,3,8],.cycle [2,4,3,8],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice316x0 : Span (ForgetGoal 316) 0 16 :=
  checked (ok:=forgetOK 316) (start:=0) forgetSound forgetSlice316x0Data (by decide +kernel)

private def forgetSlice316x16Data : List ForgetWitness := [.low,.cycle [1,7,6,4,5,10,11,9],.cycle [1,4,6,7],.cycle [1,4,6,7],.cycle [1,7,6,4,5,10,11,9],.cycle [1,7,6,4,5,10,11,9],.cycle [1,4,2,9],.cycle [1,4,2,9],.cycle [3,4,5,10],.cycle [3,4,5,10],.cycle [1,4,6,7],.cycle [1,4,6,7],.cycle [2,4,3,8],.cycle [2,4,3,8],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice316x16 : Span (ForgetGoal 316) 16 32 :=
  checked (ok:=forgetOK 316) (start:=16) forgetSound forgetSlice316x16Data (by decide +kernel)

private theorem forgetRow316 : ForgetRow 316 :=
  (splice 16 forgetSlice316x0 forgetSlice316x16)

private def forgetSlice317x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,11,9,2,8,7],.low,.cycle [1,7,6,11,10,5,2,9],.cycle [1,5,2,9],.cycle [1,5,2,9],.low,.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10]]
private theorem forgetSlice317x0 : Span (ForgetGoal 317) 0 16 :=
  checked (ok:=forgetOK 317) (start:=0) forgetSound forgetSlice317x0Data (by decide +kernel)

private def forgetSlice317x16Data : List ForgetWitness := [.low,.cycle [1,7,6,4,5,10,11,9],.cycle [1,5,4,6,7,8,2,9],.cycle [1,5,4,6,7,8,2,9],.cycle [1,7,6,4,5,10,11,9],.cycle [1,7,6,4,5,10,11,9],.cycle [1,5,2,9],.cycle [1,5,2,9],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10],.cycle [3,5,10]]
private theorem forgetSlice317x16 : Span (ForgetGoal 317) 16 32 :=
  checked (ok:=forgetOK 317) (start:=16) forgetSound forgetSlice317x16Data (by decide +kernel)

private theorem forgetRow317 : ForgetRow 317 :=
  (splice 16 forgetSlice317x0 forgetSlice317x16)

private def forgetSlice318x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,10,3],.low,.low,.low,.cycle [0,1,7,10,2,8,9,4],.low,.cycle [0,1,7,9,8,2,10,3],.cycle [0,2,10,3],.cycle [0,2,10,3]]
private theorem forgetSlice318x0 : Span (ForgetGoal 318) 0 16 :=
  checked (ok:=forgetOK 318) (start:=0) forgetSound forgetSlice318x0Data (by decide +kernel)

private def forgetSlice318x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,11,5],.low,.cycle [0,1,11,5],.cycle [0,2,10,3],.cycle [0,1,11,5],.low,.cycle [0,1,11,5],.cycle [0,2,8,9,7,1,11,5],.cycle [0,1,11,5],.cycle [0,3,6,11,1,7,9,4],.cycle [0,1,11,5],.cycle [0,2,10,3],.cycle [0,1,11,5]]
private theorem forgetSlice318x16 : Span (ForgetGoal 318) 16 32 :=
  checked (ok:=forgetOK 318) (start:=16) forgetSound forgetSlice318x16Data (by decide +kernel)

private theorem forgetRow318 : ForgetRow 318 :=
  (splice 16 forgetSlice318x0 forgetSlice318x16)

private def forgetSlice319x0Data : List ForgetWitness := [.low,.iso 26 [3,2,0,4,5,8,6,1,9,11,10,7],.cycle [1,2,10,7],.cycle [1,2,10,7],.cycle [1,3,6,11],.cycle [1,3,6,11],.cycle [1,2,10,3],.cycle [1,2,10,3],.cycle [1,4,9,7],.cycle [1,4,9,7],.cycle [1,2,10,7],.cycle [1,2,10,7],.cycle [1,3,6,11],.cycle [1,3,6,11],.cycle [1,2,10,3],.cycle [1,2,10,3]]
private theorem forgetSlice319x0 : Span (ForgetGoal 319) 0 16 :=
  checked (ok:=forgetOK 319) (start:=0) forgetSound forgetSlice319x0Data (by decide +kernel)

private def forgetSlice319x16Data : List ForgetWitness := [.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice319x16 : Span (ForgetGoal 319) 16 32 :=
  checked (ok:=forgetOK 319) (start:=16) forgetSound forgetSlice319x16Data (by decide +kernel)

private theorem forgetRow319 : ForgetRow 319 :=
  (splice 16 forgetSlice319x0 forgetSlice319x16)

private def forgetSlice320x0Data : List ForgetWitness := [.low,.iso 23 [3,1,5,4,0,10,7,6,9,2,11,8],.cycle [1,2,10,7],.cycle [1,2,10,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,2,10,7],.cycle [1,2,10,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice320x0 : Span (ForgetGoal 320) 0 16 :=
  checked (ok:=forgetOK 320) (start:=0) forgetSound forgetSlice320x0Data (by decide +kernel)

private def forgetSlice320x16Data : List ForgetWitness := [.cycle [2,5,11,6,8,9,7,10],.cycle [2,5,11,6,8,9,7,10],.cycle [1,2,5,11],.cycle [1,2,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,2,5,11],.cycle [1,2,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice320x16 : Span (ForgetGoal 320) 16 32 :=
  checked (ok:=forgetOK 320) (start:=16) forgetSound forgetSlice320x16Data (by decide +kernel)

private theorem forgetRow320 : ForgetRow 320 :=
  (splice 16 forgetSlice320x0 forgetSlice320x16)

private def forgetSlice321x0Data : List ForgetWitness := [.low,.iso 25 [2,1,5,0,4,10,7,3,9,8,11,6],.cycle [1,3,6,11],.cycle [1,3,6,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,8,6,3,4,9,7,10],.cycle [2,8,6,3,4,9,7,10],.cycle [1,3,6,11],.cycle [1,3,6,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice321x0 : Span (ForgetGoal 321) 0 16 :=
  checked (ok:=forgetOK 321) (start:=0) forgetSound forgetSlice321x0Data (by decide +kernel)

private def forgetSlice321x16Data : List ForgetWitness := [.cycle [3,5,11,6],.cycle [3,5,11,6],.cycle [1,3,5,11],.cycle [1,3,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [3,5,11,6],.cycle [3,5,11,6],.cycle [1,3,5,11],.cycle [1,3,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice321x16 : Span (ForgetGoal 321) 16 32 :=
  checked (ok:=forgetOK 321) (start:=16) forgetSound forgetSlice321x16Data (by decide +kernel)

private theorem forgetRow321 : ForgetRow 321 :=
  (splice 16 forgetSlice321x0 forgetSlice321x16)

private def forgetSlice322x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,7],.low,.cycle [2,4,9,8],.cycle [1,4,9,7],.cycle [1,4,9,7],.low,.cycle [2,8,6,3,4,9,7,10],.cycle [1,4,9,7],.cycle [1,4,9,7],.cycle [2,4,3,10],.cycle [2,4,3,10],.cycle [1,4,9,7],.cycle [1,4,9,7]]
private theorem forgetSlice322x0 : Span (ForgetGoal 322) 0 16 :=
  checked (ok:=forgetOK 322) (start:=0) forgetSound forgetSlice322x0Data (by decide +kernel)

private def forgetSlice322x16Data : List ForgetWitness := [.low,.cycle [3,6,11,5,4,9,7,10],.cycle [1,4,5,11],.cycle [1,4,5,11],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,4,5,11],.cycle [1,4,5,11],.cycle [2,8,6,3,4,9,7,10],.cycle [2,8,6,3,4,9,7,10],.cycle [1,4,5,11],.cycle [1,4,5,11],.cycle [2,4,3,10],.cycle [2,4,3,10],.cycle [1,4,5,11],.cycle [1,4,5,11]]
private theorem forgetSlice322x16 : Span (ForgetGoal 322) 16 32 :=
  checked (ok:=forgetOK 322) (start:=16) forgetSound forgetSlice322x16Data (by decide +kernel)

private theorem forgetRow322 : ForgetRow 322 :=
  (splice 16 forgetSlice322x0 forgetSlice322x16)

private def forgetSlice323x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,11],.low,.cycle [2,5,11,6,8,9,7,10],.cycle [1,5,11],.cycle [1,5,11],.low,.cycle [3,5,11,6],.cycle [1,5,11],.cycle [1,5,11],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice323x0 : Span (ForgetGoal 323) 0 16 :=
  checked (ok:=forgetOK 323) (start:=0) forgetSound forgetSlice323x0Data (by decide +kernel)

private def forgetSlice323x16Data : List ForgetWitness := [.low,.cycle [3,6,11,5,4,9,7,10],.cycle [1,5,11],.cycle [1,5,11],.cycle [2,5,4,9,8,6,3,10],.cycle [2,5,4,9,8,6,3,10],.cycle [1,5,11],.cycle [1,5,11],.cycle [3,5,11,6],.cycle [3,5,11,6],.cycle [1,5,11],.cycle [1,5,11],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [1,5,11],.cycle [1,5,11]]
private theorem forgetSlice323x16 : Span (ForgetGoal 323) 16 32 :=
  checked (ok:=forgetOK 323) (start:=16) forgetSound forgetSlice323x16Data (by decide +kernel)

private theorem forgetRow323 : ForgetRow 323 :=
  (splice 16 forgetSlice323x0 forgetSlice323x16)

private def forgetSlice324x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,10,3],.low,.low,.low,.cycle [0,1,6,10,2,8,9,4],.low,.cycle [0,1,6,9,8,2,10,3],.cycle [0,2,10,3],.cycle [0,2,10,3]]
private theorem forgetSlice324x0 : Span (ForgetGoal 324) 0 16 :=
  checked (ok:=forgetOK 324) (start:=0) forgetSound forgetSlice324x0Data (by decide +kernel)

private def forgetSlice324x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,9,8,7,11,5],.low,.cycle [0,3,11,5],.cycle [0,2,10,3],.cycle [0,2,10,3],.low,.cycle [0,1,6,9,8,7,11,5],.cycle [0,2,8,7,1,6,9,4],.cycle [0,1,6,9,8,7,11,5],.cycle [0,3,11,5],.cycle [0,3,11,5],.cycle [0,2,10,3],.cycle [0,2,10,3]]
private theorem forgetSlice324x16 : Span (ForgetGoal 324) 16 32 :=
  checked (ok:=forgetOK 324) (start:=16) forgetSound forgetSlice324x16Data (by decide +kernel)

private theorem forgetRow324 : ForgetRow 324 :=
  (splice 16 forgetSlice324x0 forgetSlice324x16)

private def forgetSlice325x0Data : List ForgetWitness := [.low,.iso 24 [3,2,5,4,0,1,9,8,10,11,6,7],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,7],.cycle [1,2,8,7]]
private theorem forgetSlice325x0 : Span (ForgetGoal 325) 0 16 :=
  checked (ok:=forgetOK 325) (start:=0) forgetSound forgetSlice325x0Data (by decide +kernel)

private def forgetSlice325x16Data : List ForgetWitness := [.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,7],.cycle [1,2,8,7]]
private theorem forgetSlice325x16 : Span (ForgetGoal 325) 16 32 :=
  checked (ok:=forgetOK 325) (start:=16) forgetSound forgetSlice325x16Data (by decide +kernel)

private theorem forgetRow325 : ForgetRow 325 :=
  (splice 16 forgetSlice325x0 forgetSlice325x16)

private def forgetSlice326x0Data : List ForgetWitness := [.low,.iso 23 [1,3,5,0,4,6,10,7,2,9,11,8],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice326x0 : Span (ForgetGoal 326) 0 16 :=
  checked (ok:=forgetOK 326) (start:=0) forgetSound forgetSlice326x0Data (by decide +kernel)

private def forgetSlice326x16Data : List ForgetWitness := [.cycle [1,6,9,8,2,5,11,7],.cycle [1,6,9,8,2,5,11,7],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,2,8,7],.cycle [1,2,8,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice326x16 : Span (ForgetGoal 326) 16 32 :=
  checked (ok:=forgetOK 326) (start:=16) forgetSound forgetSlice326x16Data (by decide +kernel)

private theorem forgetRow326 : ForgetRow 326 :=
  (splice 16 forgetSlice326x0 forgetSlice326x16)

private def forgetSlice327x0Data : List ForgetWitness := [.low,.iso 27 [1,2,0,5,4,7,10,8,6,3,11,9],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [1,6,10,3,4,9,8,7],.cycle [1,6,10,3,4,9,8,7],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice327x0 : Span (ForgetGoal 327) 0 16 :=
  checked (ok:=forgetOK 327) (start:=0) forgetSound forgetSlice327x0Data (by decide +kernel)

private def forgetSlice327x16Data : List ForgetWitness := [.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice327x16 : Span (ForgetGoal 327) 16 32 :=
  checked (ok:=forgetOK 327) (start:=16) forgetSound forgetSlice327x16Data (by decide +kernel)

private theorem forgetRow327 : ForgetRow 327 :=
  (splice 16 forgetSlice327x0 forgetSlice327x16)

private def forgetSlice328x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,6],.low,.cycle [2,4,9,8],.cycle [1,4,9,6],.cycle [1,4,9,6],.low,.cycle [1,6,10,3,4,9,8,7],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [2,4,3,10],.cycle [2,4,3,10],.cycle [1,4,9,6],.cycle [1,4,9,6]]
private theorem forgetSlice328x0 : Span (ForgetGoal 328) 0 16 :=
  checked (ok:=forgetOK 328) (start:=0) forgetSound forgetSlice328x0Data (by decide +kernel)

private def forgetSlice328x16Data : List ForgetWitness := [.low,.cycle [2,8,9,4,5,11,3,10],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [3,4,5,11],.cycle [3,4,5,11],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [2,4,3,10],.cycle [2,4,3,10],.cycle [1,4,9,6],.cycle [1,4,9,6]]
private theorem forgetSlice328x16 : Span (ForgetGoal 328) 16 32 :=
  checked (ok:=forgetOK 328) (start:=16) forgetSound forgetSlice328x16Data (by decide +kernel)

private theorem forgetRow328 : ForgetRow 328 :=
  (splice 16 forgetSlice328x0 forgetSlice328x16)

private def forgetSlice329x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,11,7],.low,.cycle [1,6,9,8,2,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.low,.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11]]
private theorem forgetSlice329x0 : Span (ForgetGoal 329) 0 16 :=
  checked (ok:=forgetOK 329) (start:=0) forgetSound forgetSlice329x0Data (by decide +kernel)

private def forgetSlice329x16Data : List ForgetWitness := [.low,.cycle [2,8,9,4,5,11,3,10],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,6,9,4,5,2,8,7],.cycle [1,6,9,4,5,2,8,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11],.cycle [3,5,11]]
private theorem forgetSlice329x16 : Span (ForgetGoal 329) 16 32 :=
  checked (ok:=forgetOK 329) (start:=16) forgetSound forgetSlice329x16Data (by decide +kernel)

private theorem forgetRow329 : ForgetRow 329 :=
  (splice 16 forgetSlice329x0 forgetSlice329x16)

private def forgetSlice330x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,8,9,7,11,6,2],.low,.low,.low,.cycle [0,1,8,6,11,7,9,4],.low,.cycle [0,1,8,6,11,7,9,4],.cycle [0,3,7,11,6,8,9,4],.cycle [0,1,8,6,11,7,9,4]]
private theorem forgetSlice330x0 : Span (ForgetGoal 330) 0 16 :=
  checked (ok:=forgetOK 330) (start:=0) forgetSound forgetSlice330x0Data (by decide +kernel)

private def forgetSlice330x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,10,5],.low,.cycle [0,1,10,5],.cycle [0,3,7,9,8,1,10,5],.cycle [0,1,10,5],.low,.cycle [0,1,10,5],.cycle [0,4,9,8,6,11,10,5],.cycle [0,1,10,5],.cycle [0,3,7,9,8,1,10,5],.cycle [0,1,10,5],.cycle [0,3,7,9,8,1,10,5],.cycle [0,1,10,5]]
private theorem forgetSlice330x16 : Span (ForgetGoal 330) 16 32 :=
  checked (ok:=forgetOK 330) (start:=16) forgetSound forgetSlice330x16Data (by decide +kernel)

private theorem forgetRow330 : ForgetRow 330 :=
  (splice 16 forgetSlice330x0 forgetSlice330x16)

private def forgetSlice331x0Data : List ForgetWitness := [.low,.iso 28 [4,0,5,3,2,7,10,1,9,6,8,11],.cycle [1,2,6,8],.cycle [1,2,6,8],.cycle [1,3,7,9,8,6,11,10],.cycle [1,3,7,9,8,6,11,10],.cycle [1,2,6,8],.cycle [1,2,6,8],.cycle [1,4,9,8],.cycle [1,4,9,8],.cycle [1,2,6,8],.cycle [1,2,6,8],.cycle [1,4,9,8],.cycle [1,4,9,8],.cycle [1,2,6,8],.cycle [1,2,6,8]]
private theorem forgetSlice331x0 : Span (ForgetGoal 331) 0 16 :=
  checked (ok:=forgetOK 331) (start:=0) forgetSound forgetSlice331x0Data (by decide +kernel)

private def forgetSlice331x16Data : List ForgetWitness := [.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice331x16 : Span (ForgetGoal 331) 16 32 :=
  checked (ok:=forgetOK 331) (start:=16) forgetSound forgetSlice331x16Data (by decide +kernel)

private theorem forgetRow331 : ForgetRow 331 :=
  (splice 16 forgetSlice331x0 forgetSlice331x16)

private def forgetSlice332x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,6,8],.low,.cycle [1,8,6,2,3,7,11,10],.cycle [1,2,6,8],.cycle [1,2,6,8],.low,.cycle [1,8,9,4,2,6,11,10],.cycle [1,2,6,8],.cycle [1,2,6,8],.cycle [1,8,6,2,3,7,11,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,2,6,8],.cycle [1,2,6,8]]
private theorem forgetSlice332x0 : Span (ForgetGoal 332) 0 16 :=
  checked (ok:=forgetOK 332) (start:=0) forgetSound forgetSlice332x0Data (by decide +kernel)

private def forgetSlice332x16Data : List ForgetWitness := [.low,.cycle [2,5,10,11,7,9,8,6],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,8,9,4,2,6,11,10],.cycle [1,8,9,4,2,6,11,10],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,2,5,10],.cycle [1,2,5,10]]
private theorem forgetSlice332x16 : Span (ForgetGoal 332) 16 32 :=
  checked (ok:=forgetOK 332) (start:=16) forgetSound forgetSlice332x16Data (by decide +kernel)

private theorem forgetRow332 : ForgetRow 332 :=
  (splice 16 forgetSlice332x0 forgetSlice332x16)

private def forgetSlice333x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,7,9,8,6,11,10],.low,.cycle [1,8,6,2,3,7,11,10],.cycle [1,3,2,6,11,7,9,8],.cycle [1,3,2,6,11,7,9,8],.low,.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [3,4,9,7]]
private theorem forgetSlice333x0 : Span (ForgetGoal 333) 0 16 :=
  checked (ok:=forgetOK 333) (start:=0) forgetSound forgetSlice333x0Data (by decide +kernel)

private def forgetSlice333x16Data : List ForgetWitness := [.low,.cycle [1,8,6,11,7,3,5,10],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,8,6,2,3,7,11,10],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [1,3,5,10],.cycle [1,3,5,10]]
private theorem forgetSlice333x16 : Span (ForgetGoal 333) 16 32 :=
  checked (ok:=forgetOK 333) (start:=16) forgetSound forgetSlice333x16Data (by decide +kernel)

private theorem forgetRow333 : ForgetRow 333 :=
  (splice 16 forgetSlice333x0 forgetSlice333x16)

private def forgetSlice334x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,8],.low,.cycle [1,8,9,4,2,6,11,10],.cycle [1,4,9,8],.cycle [1,4,9,8],.low,.cycle [3,4,9,7],.cycle [1,4,9,8],.cycle [1,4,9,8],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [1,4,9,8],.cycle [1,4,9,8]]
private theorem forgetSlice334x0 : Span (ForgetGoal 334) 0 16 :=
  checked (ok:=forgetOK 334) (start:=0) forgetSound forgetSlice334x0Data (by decide +kernel)

private def forgetSlice334x16Data : List ForgetWitness := [.low,.iso 24 [5,1,0,2,3,7,6,8,10,4,11,9],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [1,8,9,4,2,6,11,10],.cycle [1,8,9,4,2,6,11,10],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [3,4,9,7],.cycle [3,4,9,7],.cycle [1,4,5,10],.cycle [1,4,5,10]]
private theorem forgetSlice334x16 : Span (ForgetGoal 334) 16 32 :=
  checked (ok:=forgetOK 334) (start:=16) forgetSound forgetSlice334x16Data (by decide +kernel)

private theorem forgetRow334 : ForgetRow 334 :=
  (splice 16 forgetSlice334x0 forgetSlice334x16)

private def forgetSlice335x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10],.low,.cycle [2,5,10,11,7,9,8,6],.cycle [1,5,10],.cycle [1,5,10],.low,.cycle [1,8,6,11,7,3,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice335x0 : Span (ForgetGoal 335) 0 16 :=
  checked (ok:=forgetOK 335) (start:=0) forgetSound forgetSlice335x0Data (by decide +kernel)

private def forgetSlice335x16Data : List ForgetWitness := [.low,.iso 23 [1,4,0,3,2,8,9,10,7,6,5,11],.cycle [1,5,10],.cycle [1,5,10],.cycle [2,5,10,11,7,9,8,6],.cycle [2,5,10,11,7,9,8,6],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,8,6,11,7,3,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice335x16 : Span (ForgetGoal 335) 16 32 :=
  checked (ok:=forgetOK 335) (start:=16) forgetSound forgetSlice335x16Data (by decide +kernel)

private theorem forgetRow335 : ForgetRow 335 :=
  (splice 16 forgetSlice335x0 forgetSlice335x16)

theorem forgetGroup288 : Span ForgetRow 288 336 :=
  (splice 312 (splice 300 (splice 294 (splice 291 (splice 289 (rowUnit 288 forgetRow288) (splice 290 (rowUnit 289 forgetRow289) (rowUnit 290 forgetRow290))) (splice 292 (rowUnit 291 forgetRow291) (splice 293 (rowUnit 292 forgetRow292) (rowUnit 293 forgetRow293)))) (splice 297 (splice 295 (rowUnit 294 forgetRow294) (splice 296 (rowUnit 295 forgetRow295) (rowUnit 296 forgetRow296))) (splice 298 (rowUnit 297 forgetRow297) (splice 299 (rowUnit 298 forgetRow298) (rowUnit 299 forgetRow299))))) (splice 306 (splice 303 (splice 301 (rowUnit 300 forgetRow300) (splice 302 (rowUnit 301 forgetRow301) (rowUnit 302 forgetRow302))) (splice 304 (rowUnit 303 forgetRow303) (splice 305 (rowUnit 304 forgetRow304) (rowUnit 305 forgetRow305)))) (splice 309 (splice 307 (rowUnit 306 forgetRow306) (splice 308 (rowUnit 307 forgetRow307) (rowUnit 308 forgetRow308))) (splice 310 (rowUnit 309 forgetRow309) (splice 311 (rowUnit 310 forgetRow310) (rowUnit 311 forgetRow311)))))) (splice 324 (splice 318 (splice 315 (splice 313 (rowUnit 312 forgetRow312) (splice 314 (rowUnit 313 forgetRow313) (rowUnit 314 forgetRow314))) (splice 316 (rowUnit 315 forgetRow315) (splice 317 (rowUnit 316 forgetRow316) (rowUnit 317 forgetRow317)))) (splice 321 (splice 319 (rowUnit 318 forgetRow318) (splice 320 (rowUnit 319 forgetRow319) (rowUnit 320 forgetRow320))) (splice 322 (rowUnit 321 forgetRow321) (splice 323 (rowUnit 322 forgetRow322) (rowUnit 323 forgetRow323))))) (splice 330 (splice 327 (splice 325 (rowUnit 324 forgetRow324) (splice 326 (rowUnit 325 forgetRow325) (rowUnit 326 forgetRow326))) (splice 328 (rowUnit 327 forgetRow327) (splice 329 (rowUnit 328 forgetRow328) (rowUnit 329 forgetRow329)))) (splice 333 (splice 331 (rowUnit 330 forgetRow330) (splice 332 (rowUnit 331 forgetRow331) (rowUnit 332 forgetRow332))) (splice 334 (rowUnit 333 forgetRow333) (splice 335 (rowUnit 334 forgetRow334) (rowUnit 335 forgetRow335)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
