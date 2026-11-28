import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice480x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,12,10,13,8,3],.low,.low,.low,.cycle [0,1,7,11,9,12,10,2],.low,.cycle [0,1,6,12,10,13,8,3],.cycle [0,2,10,13,7,11,9,4],.cycle [0,1,6,12,10,13,8,3]]
private theorem forgetSlice480x0 : Span (ForgetGoal 480) 0 16 :=
  checked (ok:=forgetOK 480) (start:=0) forgetSound forgetSlice480x0Data (by decide +kernel)

private def forgetSlice480x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,8,13,7,11,5],.low,.cycle [0,1,6,8,13,7,11,5],.cycle [0,3,8,6,1,7,11,5],.cycle [0,1,6,8,13,7,11,5],.low,.cycle [0,1,6,8,13,7,11,5],.cycle [0,2,10,13,7,11,9,4],.cycle [0,1,6,8,13,7,11,5],.cycle [0,3,8,6,1,7,11,5],.cycle [0,1,6,8,13,7,11,5],.cycle [0,2,10,13,7,11,9,4],.cycle [0,1,6,8,13,7,11,5]]
private theorem forgetSlice480x16 : Span (ForgetGoal 480) 16 32 :=
  checked (ok:=forgetOK 480) (start:=16) forgetSound forgetSlice480x16Data (by decide +kernel)

private theorem forgetRow480 : ForgetRow 480 :=
  (splice 16 forgetSlice480x0 forgetSlice480x16)

private def forgetSlice481x0Data : List ForgetWitness := [.low,.iso 32 [5,4,3,0,2,9,11,8,1,10,7,12,13,6],.cycle [1,2,10,12,6,8,13,7],.cycle [1,2,10,12,6,8,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,4,9,11,7,13,8,6],.cycle [1,4,9,11,7,13,8,6],.cycle [1,2,10,12,6,8,13,7],.cycle [1,2,10,12,6,8,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice481x0 : Span (ForgetGoal 481) 0 16 :=
  checked (ok:=forgetOK 481) (start:=0) forgetSound forgetSlice481x0Data (by decide +kernel)

private def forgetSlice481x16Data : List ForgetWitness := [.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice481x16 : Span (ForgetGoal 481) 16 32 :=
  checked (ok:=forgetOK 481) (start:=16) forgetSound forgetSlice481x16Data (by decide +kernel)

private theorem forgetRow481 : ForgetRow 481 :=
  (splice 16 forgetSlice481x0 forgetSlice481x16)

private def forgetSlice482x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,10,12,6,8,13,7],.low,.cycle [1,6,8,3,2,10,13,7],.cycle [1,2,3,8,13,10,12,6],.cycle [1,2,3,8,13,10,12,6],.low,.cycle [2,4,9,12,6,8,13,10],.cycle [1,2,4,9,12,10,13,7],.cycle [1,2,4,9,12,10,13,7],.cycle [1,6,8,3,2,10,13,7],.cycle [1,6,8,3,2,10,13,7],.cycle [1,2,3,8,13,10,12,6],.cycle [1,2,3,8,13,10,12,6]]
private theorem forgetSlice482x0 : Span (ForgetGoal 482) 0 16 :=
  checked (ok:=forgetOK 482) (start:=0) forgetSound forgetSlice482x0Data (by decide +kernel)

private def forgetSlice482x16Data : List ForgetWitness := [.low,.cycle [1,6,12,10,2,5,11,7],.cycle [1,2,5,11,7,13,8,6],.cycle [1,2,5,11,7,13,8,6],.cycle [1,6,8,3,2,5,11,7],.cycle [1,6,8,3,2,5,11,7],.cycle [1,2,3,8,13,10,12,6],.cycle [1,2,3,8,13,10,12,6],.cycle [1,6,12,10,2,5,11,7],.cycle [1,6,12,10,2,5,11,7],.cycle [1,2,4,9,12,10,13,7],.cycle [1,2,4,9,12,10,13,7],.cycle [1,6,8,3,2,5,11,7],.cycle [1,6,8,3,2,5,11,7],.cycle [1,2,3,8,13,10,12,6],.cycle [1,2,3,8,13,10,12,6]]
private theorem forgetSlice482x16 : Span (ForgetGoal 482) 16 32 :=
  checked (ok:=forgetOK 482) (start:=16) forgetSound forgetSlice482x16Data (by decide +kernel)

private theorem forgetRow482 : ForgetRow 482 :=
  (splice 16 forgetSlice482x0 forgetSlice482x16)

private def forgetSlice483x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,6],.low,.cycle [1,6,8,3,2,10,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.low,.cycle [1,6,8,3,4,9,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,8,3,2,10,13,7],.cycle [1,6,8,3,2,10,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice483x0 : Span (ForgetGoal 483) 0 16 :=
  checked (ok:=forgetOK 483) (start:=0) forgetSound forgetSlice483x0Data (by decide +kernel)

private def forgetSlice483x16Data : List ForgetWitness := [.low,.cycle [3,5,11,9,12,10,13,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,8,3,2,10,13,7],.cycle [1,6,8,3,2,10,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,8,3,4,9,11,7],.cycle [1,6,8,3,4,9,11,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,8,3,2,10,13,7],.cycle [1,6,8,3,2,10,13,7],.cycle [1,3,8,6],.cycle [1,3,8,6]]
private theorem forgetSlice483x16 : Span (ForgetGoal 483) 16 32 :=
  checked (ok:=forgetOK 483) (start:=16) forgetSound forgetSlice483x16Data (by decide +kernel)

private theorem forgetRow483 : ForgetRow 483 :=
  (splice 16 forgetSlice483x0 forgetSlice483x16)

private def forgetSlice484x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,11,7,13,8,6],.low,.cycle [2,4,9,12,6,8,13,10],.cycle [1,4,2,10,12,9,11,7],.cycle [1,4,2,10,12,9,11,7],.low,.cycle [1,6,8,3,4,9,11,7],.cycle [1,4,3,8,13,10,12,6],.cycle [1,4,3,8,13,10,12,6],.cycle [1,6,8,3,4,9,11,7],.cycle [1,6,8,3,4,9,11,7],.cycle [1,4,2,10,12,9,11,7],.cycle [1,4,2,10,12,9,11,7]]
private theorem forgetSlice484x0 : Span (ForgetGoal 484) 0 16 :=
  checked (ok:=forgetOK 484) (start:=0) forgetSound forgetSlice484x0Data (by decide +kernel)

private def forgetSlice484x16Data : List ForgetWitness := [.low,.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [4,5,11,9]]
private theorem forgetSlice484x16 : Span (ForgetGoal 484) 16 32 :=
  checked (ok:=forgetOK 484) (start:=16) forgetSound forgetSlice484x16Data (by decide +kernel)

private theorem forgetRow484 : ForgetRow 484 :=
  (splice 16 forgetSlice484x0 forgetSlice484x16)

private def forgetSlice485x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,11,7],.low,.cycle [1,6,12,10,2,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7],.low,.cycle [3,5,11,9,12,10,13,8],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [1,6,12,10,2,5,11,7],.cycle [1,6,12,10,2,5,11,7],.cycle [1,5,11,7],.cycle [1,5,11,7]]
private theorem forgetSlice485x0 : Span (ForgetGoal 485) 0 16 :=
  checked (ok:=forgetOK 485) (start:=0) forgetSound forgetSlice485x0Data (by decide +kernel)

private def forgetSlice485x16Data : List ForgetWitness := [.low,.cycle [4,5,11,9],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [1,5,11,7],.cycle [1,5,11,7],.cycle [4,5,11,9],.cycle [4,5,11,9],.cycle [1,5,11,7],.cycle [1,5,11,7]]
private theorem forgetSlice485x16 : Span (ForgetGoal 485) 16 32 :=
  checked (ok:=forgetOK 485) (start:=16) forgetSound forgetSlice485x16Data (by decide +kernel)

private theorem forgetRow485 : ForgetRow 485 :=
  (splice 16 forgetSlice485x0 forgetSlice485x16)

private def forgetSlice486x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,8,12,10,11,2],.low,.low,.low,.cycle [0,1,6,8,12,10,11,2],.low,.cycle [0,1,7,9,13,6,8,4],.cycle [0,3,10,11,13,6,8,4],.cycle [0,1,6,8,12,10,11,2]]
private theorem forgetSlice486x0 : Span (ForgetGoal 486) 0 16 :=
  checked (ok:=forgetOK 486) (start:=0) forgetSound forgetSlice486x0Data (by decide +kernel)

private def forgetSlice486x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,8,12,7,9,5],.low,.cycle [0,1,6,8,12,7,9,5],.cycle [0,2,11,10,12,7,9,5],.cycle [0,1,6,8,12,7,9,5],.low,.cycle [0,1,6,8,12,7,9,5],.cycle [0,2,11,10,12,7,9,5],.cycle [0,1,6,8,12,7,9,5],.cycle [0,3,10,11,13,6,8,4],.cycle [0,1,6,8,12,7,9,5],.cycle [0,2,11,10,12,7,9,5],.cycle [0,1,6,8,12,7,9,5]]
private theorem forgetSlice486x16 : Span (ForgetGoal 486) 16 32 :=
  checked (ok:=forgetOK 486) (start:=16) forgetSound forgetSlice486x16Data (by decide +kernel)

private theorem forgetRow486 : ForgetRow 486 :=
  (splice 16 forgetSlice486x0 forgetSlice486x16)

private def forgetSlice487x0Data : List ForgetWitness := [.low,.iso 32 [3,2,0,4,5,11,10,1,8,9,12,13,7,6],.cycle [1,2,11,13,6,8,12,7],.cycle [1,2,11,13,6,8,12,7],.cycle [1,3,10,12,7,9,13,6],.cycle [1,3,10,12,7,9,13,6],.cycle [1,2,11,13,6,8,12,7],.cycle [1,2,11,13,6,8,12,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice487x0 : Span (ForgetGoal 487) 0 16 :=
  checked (ok:=forgetOK 487) (start:=0) forgetSound forgetSlice487x0Data (by decide +kernel)

private def forgetSlice487x16Data : List ForgetWitness := [.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice487x16 : Span (ForgetGoal 487) 16 32 :=
  checked (ok:=forgetOK 487) (start:=16) forgetSound forgetSlice487x16Data (by decide +kernel)

private theorem forgetRow487 : ForgetRow 487 :=
  (splice 16 forgetSlice487x0 forgetSlice487x16)

private def forgetSlice488x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,11,13,6,8,12,7],.low,.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.low,.cycle [2,4,8,12,7,9,13,11],.cycle [1,2,4,8,6,13,9,7],.cycle [1,2,4,8,6,13,9,7],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11]]
private theorem forgetSlice488x0 : Span (ForgetGoal 488) 0 16 :=
  checked (ok:=forgetOK 488) (start:=0) forgetSound forgetSlice488x0Data (by decide +kernel)

private def forgetSlice488x16Data : List ForgetWitness := [.low,.cycle [1,6,13,11,2,5,9,7],.cycle [1,2,5,9,7,12,8,6],.cycle [1,2,5,9,7,12,8,6],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [1,6,8,4,2,5,9,7],.cycle [1,6,8,4,2,5,9,7],.cycle [1,2,4,8,6,13,9,7],.cycle [1,2,4,8,6,13,9,7],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11]]
private theorem forgetSlice488x16 : Span (ForgetGoal 488) 16 32 :=
  checked (ok:=forgetOK 488) (start:=16) forgetSound forgetSlice488x16Data (by decide +kernel)

private theorem forgetRow488 : ForgetRow 488 :=
  (splice 16 forgetSlice488x0 forgetSlice488x16)

private def forgetSlice489x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,10,12,7,9,13,6],.low,.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.low,.cycle [1,6,8,4,3,10,12,7],.cycle [1,3,4,8,6,13,9,7],.cycle [1,3,4,8,6,13,9,7],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11]]
private theorem forgetSlice489x0 : Span (ForgetGoal 489) 0 16 :=
  checked (ok:=forgetOK 489) (start:=0) forgetSound forgetSlice489x0Data (by decide +kernel)

private def forgetSlice489x16Data : List ForgetWitness := [.low,.cycle [3,5,9,13,6,8,12,10],.cycle [1,3,5,9,7,12,8,6],.cycle [1,3,5,9,7,12,8,6],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [1,6,8,4,3,5,9,7],.cycle [1,6,8,4,3,5,9,7],.cycle [1,3,4,8,6,13,9,7],.cycle [1,3,4,8,6,13,9,7],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11],.cycle [2,3,10,11]]
private theorem forgetSlice489x16 : Span (ForgetGoal 489) 16 32 :=
  checked (ok:=forgetOK 489) (start:=16) forgetSound forgetSlice489x16Data (by decide +kernel)

private theorem forgetRow489 : ForgetRow 489 :=
  (splice 16 forgetSlice489x0 forgetSlice489x16)

private def forgetSlice490x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [2,4,8,12,7,9,13,11],.cycle [1,4,8,6],.cycle [1,4,8,6],.low,.cycle [1,6,8,4,3,10,12,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,6,8,4,3,10,12,7],.cycle [1,6,8,4,3,10,12,7],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice490x0 : Span (ForgetGoal 490) 0 16 :=
  checked (ok:=forgetOK 490) (start:=0) forgetSound forgetSlice490x0Data (by decide +kernel)

private def forgetSlice490x16Data : List ForgetWitness := [.low,.cycle [4,5,9,13,11,10,12,8],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,5,9,7,12,10,11],.cycle [2,4,5,9,7,12,10,11],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,6,8,4,3,10,12,7],.cycle [1,6,8,4,3,10,12,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,6,8,4,3,10,12,7],.cycle [1,6,8,4,3,10,12,7],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice490x16 : Span (ForgetGoal 490) 16 32 :=
  checked (ok:=forgetOK 490) (start:=16) forgetSound forgetSlice490x16Data (by decide +kernel)

private theorem forgetRow490 : ForgetRow 490 :=
  (splice 16 forgetSlice490x0 forgetSlice490x16)

private def forgetSlice491x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,7],.low,.cycle [1,6,13,11,2,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.low,.cycle [3,5,9,13,6,8,12,10],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7]]
private theorem forgetSlice491x0 : Span (ForgetGoal 491) 0 16 :=
  checked (ok:=forgetOK 491) (start:=0) forgetSound forgetSlice491x0Data (by decide +kernel)

private def forgetSlice491x16Data : List ForgetWitness := [.low,.cycle [4,5,9,13,11,10,12,8],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [3,5,4,8,6,13,11,10],.cycle [3,5,4,8,6,13,11,10],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,6,13,11,2,5,9,7],.cycle [1,5,9,7],.cycle [1,5,9,7]]
private theorem forgetSlice491x16 : Span (ForgetGoal 491) 16 32 :=
  checked (ok:=forgetOK 491) (start:=16) forgetSound forgetSlice491x16Data (by decide +kernel)

private theorem forgetRow491 : ForgetRow 491 :=
  (splice 16 forgetSlice491x0 forgetSlice491x16)

private def forgetSlice492x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,9,14,7,12,13,8],.cycle [0,1,11],.cycle [0,3,10,2,9,6,13,8],.cycle [0,1,11],.cycle [0,2,10,3],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice492x0 : Span (ForgetGoal 492) 0 16 :=
  checked (ok:=forgetOK 492) (start:=0) forgetSound forgetSlice492x0Data (by decide +kernel)

private def forgetSlice492x16Data : List ForgetWitness := [.cycle [0,5,6,9,14,7,1,11],.cycle [0,1,11],.cycle [0,2,9,14,7,12,13,8],.cycle [0,1,11],.cycle [0,3,10,2,9,6,13,8],.cycle [0,1,11],.cycle [0,2,10,3],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice492x16 : Span (ForgetGoal 492) 16 32 :=
  checked (ok:=forgetOK 492) (start:=16) forgetSound forgetSlice492x16Data (by decide +kernel)

private theorem forgetRow492 : ForgetRow 492 :=
  (splice 16 forgetSlice492x0 forgetSlice492x16)

private def forgetSlice493x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,8,13,6,9,2,1,11],.cycle [0,1,11],.cycle [0,8,13,12,10,3,1,11],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice493x0 : Span (ForgetGoal 493) 0 16 :=
  checked (ok:=forgetOK 493) (start:=0) forgetSound forgetSlice493x0Data (by decide +kernel)

private def forgetSlice493x16Data : List ForgetWitness := [.cycle [0,8,14,9,6,5,1,11],.cycle [0,1,11],.cycle [0,8,13,6,9,2,1,11],.cycle [0,1,11],.cycle [0,8,13,12,10,3,1,11],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice493x16 : Span (ForgetGoal 493) 16 32 :=
  checked (ok:=forgetOK 493) (start:=16) forgetSound forgetSlice493x16Data (by decide +kernel)

private theorem forgetRow493 : ForgetRow 493 :=
  (splice 16 forgetSlice493x0 forgetSlice493x16)

private def forgetSlice494x0Data : List ForgetWitness := [.low,.cycle [0,2,9,14,7,12,13,8],.cycle [0,8,13,6,9,2,1,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,8,13,6,9,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice494x0 : Span (ForgetGoal 494) 0 16 :=
  checked (ok:=forgetOK 494) (start:=0) forgetSound forgetSlice494x0Data (by decide +kernel)

private def forgetSlice494x16Data : List ForgetWitness := [.cycle [2,5,6,9],.cycle [2,5,6,9],.cycle [2,5,6,9],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,5,6,9],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice494x16 : Span (ForgetGoal 494) 16 32 :=
  checked (ok:=forgetOK 494) (start:=16) forgetSound forgetSlice494x16Data (by decide +kernel)

private theorem forgetRow494 : ForgetRow 494 :=
  (splice 16 forgetSlice494x0 forgetSlice494x16)

private def forgetSlice495x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.low,.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice495x0 : Span (ForgetGoal 495) 0 16 :=
  checked (ok:=forgetOK 495) (start:=0) forgetSound forgetSlice495x0Data (by decide +kernel)

private def forgetSlice495x16Data : List ForgetWitness := [.low,.cycle [0,3,10,2,9,6,13,8],.cycle [0,8,13,6,5,3,1,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,8,13,6,5,3,4,11],.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice495x16 : Span (ForgetGoal 495) 16 32 :=
  checked (ok:=forgetOK 495) (start:=16) forgetSound forgetSlice495x16Data (by decide +kernel)

private theorem forgetRow495 : ForgetRow 495 :=
  (splice 16 forgetSlice495x0 forgetSlice495x16)

private def forgetSlice496x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice496x0 : Span (ForgetGoal 496) 0 16 :=
  checked (ok:=forgetOK 496) (start:=0) forgetSound forgetSlice496x0Data (by decide +kernel)

private def forgetSlice496x16Data : List ForgetWitness := [.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,8,13,6,9,2,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,8,13,12,10,3,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice496x16 : Span (ForgetGoal 496) 16 32 :=
  checked (ok:=forgetOK 496) (start:=16) forgetSound forgetSlice496x16Data (by decide +kernel)

private theorem forgetRow496 : ForgetRow 496 :=
  (splice 16 forgetSlice496x0 forgetSlice496x16)

private def forgetSlice497x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [2,5,6,9],.cycle [2,5,6,9],.cycle [0,5,1,11],.low,.cycle [0,5,3,10,2,9,14,8],.cycle [0,8,14,9,6,5,1,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [0,5,1,11]]
private theorem forgetSlice497x0 : Span (ForgetGoal 497) 0 16 :=
  checked (ok:=forgetOK 497) (start:=0) forgetSound forgetSlice497x0Data (by decide +kernel)

private def forgetSlice497x16Data : List ForgetWitness := [.low,.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,6,9],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [0,8,14,9,6,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11]]
private theorem forgetSlice497x16 : Span (ForgetGoal 497) 16 32 :=
  checked (ok:=forgetOK 497) (start:=16) forgetSound forgetSlice497x16Data (by decide +kernel)

private theorem forgetRow497 : ForgetRow 497 :=
  (splice 16 forgetSlice497x0 forgetSlice497x16)

private def forgetSlice498x0Data : List ForgetWitness := [.low,.cycle [0,1,8,10],.cycle [0,2,9,14,10,8,13,11],.cycle [0,1,8,10],.cycle [0,3,12,2,9,7,13,11],.cycle [0,1,8,10],.cycle [0,2,12,3],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,2,12,3],.cycle [0,1,8,10]]
private theorem forgetSlice498x0 : Span (ForgetGoal 498) 0 16 :=
  checked (ok:=forgetOK 498) (start:=0) forgetSound forgetSlice498x0Data (by decide +kernel)

private def forgetSlice498x16Data : List ForgetWitness := [.cycle [0,5,7,13,11,6,14,10],.cycle [0,1,8,10],.cycle [0,2,9,14,10,8,13,11],.cycle [0,1,8,10],.cycle [0,3,12,1,8,13,7,5],.cycle [0,1,8,10],.cycle [0,2,12,3],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,4,6,11],.cycle [0,1,8,10],.cycle [0,2,12,3],.cycle [0,1,8,10]]
private theorem forgetSlice498x16 : Span (ForgetGoal 498) 16 32 :=
  checked (ok:=forgetOK 498) (start:=16) forgetSound forgetSlice498x16Data (by decide +kernel)

private theorem forgetRow498 : ForgetRow 498 :=
  (splice 16 forgetSlice498x0 forgetSlice498x16)

private def forgetSlice499x0Data : List ForgetWitness := [.low,.cycle [0,1,8,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,6,14,9,7,13,8],.cycle [0,1,8,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice499x0 : Span (ForgetGoal 499) 0 16 :=
  checked (ok:=forgetOK 499) (start:=0) forgetSound forgetSlice499x0Data (by decide +kernel)

private def forgetSlice499x16Data : List ForgetWitness := [.cycle [0,10,8,1,5,7,13,11],.cycle [0,1,8,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,8,1,5,7,13,11],.cycle [0,1,8,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice499x16 : Span (ForgetGoal 499) 16 32 :=
  checked (ok:=forgetOK 499) (start:=16) forgetSound forgetSlice499x16Data (by decide +kernel)

private theorem forgetRow499 : ForgetRow 499 :=
  (splice 16 forgetSlice499x0 forgetSlice499x16)

private def forgetSlice500x0Data : List ForgetWitness := [.low,.cycle [0,2,9,14,10,8,13,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,14,9,2,4,6,11],.cycle [0,2,4,6,11,13,8,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice500x0 : Span (ForgetGoal 500) 0 16 :=
  checked (ok:=forgetOK 500) (start:=0) forgetSound forgetSlice500x0Data (by decide +kernel)

private def forgetSlice500x16Data : List ForgetWitness := [.cycle [2,5,7,9],.cycle [2,5,7,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,5,7,9],.cycle [2,5,7,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice500x16 : Span (ForgetGoal 500) 16 32 :=
  checked (ok:=forgetOK 500) (start:=16) forgetSound forgetSlice500x16Data (by decide +kernel)

private theorem forgetRow500 : ForgetRow 500 :=
  (splice 16 forgetSlice500x0 forgetSlice500x16)

private def forgetSlice501x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12],.low,.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.low,.cycle [0,3,4,6,11,13,8,10],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice501x0 : Span (ForgetGoal 501) 0 16 :=
  checked (ok:=forgetOK 501) (start:=0) forgetSound forgetSlice501x0Data (by decide +kernel)

private def forgetSlice501x16Data : List ForgetWitness := [.low,.cycle [0,3,5,7,9,14,6,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,8,10,14,6,4,3,12],.cycle [0,3,4,6,11,13,8,10],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice501x16 : Span (ForgetGoal 501) 16 32 :=
  checked (ok:=forgetOK 501) (start:=16) forgetSound forgetSlice501x16Data (by decide +kernel)

private theorem forgetRow501 : ForgetRow 501 :=
  (splice 16 forgetSlice501x0 forgetSlice501x16)

private def forgetSlice502x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,6,11],.low,.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11],.low,.cycle [0,4,6,11],.cycle [1,4,3,12],.cycle [0,4,6,11],.cycle [2,4,3,12],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11]]
private theorem forgetSlice502x0 : Span (ForgetGoal 502) 0 16 :=
  checked (ok:=forgetOK 502) (start:=0) forgetSound forgetSlice502x0Data (by decide +kernel)

private def forgetSlice502x16Data : List ForgetWitness := [.low,.cycle [0,4,6,11],.cycle [1,4,5,7,9,14,10,8],.cycle [0,4,6,11],.cycle [0,10,14,9,2,4,6,11],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11],.cycle [1,8,10,14,6,4,3,12],.cycle [0,4,6,11],.cycle [1,4,3,12],.cycle [0,4,6,11],.cycle [2,4,3,12],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11]]
private theorem forgetSlice502x16 : Span (ForgetGoal 502) 16 32 :=
  checked (ok:=forgetOK 502) (start:=16) forgetSound forgetSlice502x16Data (by decide +kernel)

private theorem forgetRow502 : ForgetRow 502 :=
  (splice 16 forgetSlice502x0 forgetSlice502x16)

private def forgetSlice503x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,8,10,14,6,11],.low,.cycle [2,5,7,9],.cycle [1,5,2,12],.cycle [1,5,2,12],.low,.cycle [0,5,3,12,1,8,13,11],.cycle [1,5,3,12],.cycle [1,5,3,12],.cycle [2,5,3,12],.cycle [2,5,3,12],.cycle [1,5,2,12],.cycle [1,5,2,12]]
private theorem forgetSlice503x0 : Span (ForgetGoal 503) 0 16 :=
  checked (ok:=forgetOK 503) (start:=0) forgetSound forgetSlice503x0Data (by decide +kernel)

private def forgetSlice503x16Data : List ForgetWitness := [.low,.cycle [0,5,4,6,11,13,8,10],.cycle [0,10,8,1,5,4,6,11],.cycle [0,5,1,8,10,14,6,11],.cycle [2,5,7,9],.cycle [2,5,7,9],.cycle [1,5,2,12],.cycle [1,5,2,12],.cycle [2,9,14,6,4,5,3,12],.cycle [0,5,3,12,1,8,13,11],.cycle [1,5,3,12],.cycle [1,5,3,12],.cycle [2,5,3,12],.cycle [2,5,3,12],.cycle [1,5,2,12],.cycle [1,5,2,12]]
private theorem forgetSlice503x16 : Span (ForgetGoal 503) 16 32 :=
  checked (ok:=forgetOK 503) (start:=16) forgetSound forgetSlice503x16Data (by decide +kernel)

private theorem forgetRow503 : ForgetRow 503 :=
  (splice 16 forgetSlice503x0 forgetSlice503x16)

private def forgetSlice504x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6,11,14,8,9],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,3,12,2,6,10,13,9],.cycle [0,1,12,3],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,4,7,13,9,8,14,11],.cycle [0,1,10,6,11,14,7,4],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,3,12,1,10,13,7,4],.cycle [0,1,12,3],.cycle [0,2,6,11],.cycle [0,1,12,2]]
private theorem forgetSlice504x0 : Span (ForgetGoal 504) 0 16 :=
  checked (ok:=forgetOK 504) (start:=0) forgetSound forgetSlice504x0Data (by decide +kernel)

private def forgetSlice504x16Data : List ForgetWitness := [.cycle [0,5,8,9],.cycle [0,5,8,9],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,1,12,3],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,5,8,9],.cycle [0,2,6,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,1,12,3],.cycle [0,2,6,11],.cycle [0,1,12,2]]
private theorem forgetSlice504x16 : Span (ForgetGoal 504) 16 32 :=
  checked (ok:=forgetOK 504) (start:=16) forgetSound forgetSlice504x16Data (by decide +kernel)

private theorem forgetRow504 : ForgetRow 504 :=
  (splice 16 forgetSlice504x0 forgetSlice504x16)

private def forgetSlice505x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6,11,14,8,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,7,13,10,6,2,12],.cycle [0,1,4,7,13,10,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice505x0 : Span (ForgetGoal 505) 0 16 :=
  checked (ok:=forgetOK 505) (start:=0) forgetSound forgetSlice505x0Data (by decide +kernel)

private def forgetSlice505x16Data : List ForgetWitness := [.cycle [0,9,8,5,1,10,6,11],.cycle [0,1,5,8,14,7,13,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,8,5,1,10,6,11],.cycle [0,1,4,7,13,10,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice505x16 : Span (ForgetGoal 505) 16 32 :=
  checked (ok:=forgetOK 505) (start:=16) forgetSound forgetSlice505x16Data (by decide +kernel)

private theorem forgetRow505 : ForgetRow 505 :=
  (splice 16 forgetSlice505x0 forgetSlice505x16)

private def forgetSlice506x0Data : List ForgetWitness := [.low,.cycle [0,2,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,13,7,4,2,6,11],.cycle [0,2,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice506x0 : Span (ForgetGoal 506) 0 16 :=
  checked (ok:=forgetOK 506) (start:=0) forgetSound forgetSlice506x0Data (by decide +kernel)

private def forgetSlice506x16Data : List ForgetWitness := [.cycle [1,10,13,9,8,5,2,12],.cycle [0,2,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,13,7,4,2,6,11],.cycle [0,2,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice506x16 : Span (ForgetGoal 506) 16 32 :=
  checked (ok:=forgetOK 506) (start:=16) forgetSound forgetSlice506x16Data (by decide +kernel)

private theorem forgetRow506 : ForgetRow 506 :=
  (splice 16 forgetSlice506x0 forgetSlice506x16)

private def forgetSlice507x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12],.low,.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.low,.cycle [0,3,4,7,13,10,6,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice507x0 : Span (ForgetGoal 507) 0 16 :=
  checked (ok:=forgetOK 507) (start:=0) forgetSound forgetSlice507x0Data (by decide +kernel)

private def forgetSlice507x16Data : List ForgetWitness := [.low,.cycle [0,3,5,8,14,7,13,9],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,10,13,9,8,5,3,12],.cycle [0,3,4,7,13,10,6,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice507x16 : Span (ForgetGoal 507) 16 32 :=
  checked (ok:=forgetOK 507) (start:=16) forgetSound forgetSlice507x16Data (by decide +kernel)

private theorem forgetRow507 : ForgetRow 507 :=
  (splice 16 forgetSlice507x0 forgetSlice507x16)

private def forgetSlice508x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,10,13,7,14,11],.low,.cycle [0,4,2,6,11,14,8,9],.cycle [1,4,2,12],.cycle [1,4,2,12],.low,.cycle [0,4,3,12,1,10,6,11],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice508x0 : Span (ForgetGoal 508) 0 16 :=
  checked (ok:=forgetOK 508) (start:=0) forgetSound forgetSlice508x0Data (by decide +kernel)

private def forgetSlice508x16Data : List ForgetWitness := [.low,.cycle [0,4,5,8,14,7,13,9],.cycle [0,9,8,5,4,7,14,11],.cycle [0,4,1,10,13,7,14,11],.cycle [0,9,8,5,4,2,6,11],.cycle [0,4,2,6,11,14,8,9],.cycle [1,4,2,12],.cycle [1,4,2,12],.cycle [0,9,8,5,4,7,14,11],.cycle [0,4,3,12,1,10,6,11],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice508x16 : Span (ForgetGoal 508) 16 32 :=
  checked (ok:=forgetOK 508) (start:=16) forgetSound forgetSlice508x16Data (by decide +kernel)

private theorem forgetRow508 : ForgetRow 508 :=
  (splice 16 forgetSlice508x0 forgetSlice508x16)

private def forgetSlice509x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,8,9],.low,.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9],.low,.cycle [0,5,8,9],.cycle [1,5,3,12],.cycle [0,5,8,9],.cycle [2,5,3,12],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9]]
private theorem forgetSlice509x0 : Span (ForgetGoal 509) 0 16 :=
  checked (ok:=forgetOK 509) (start:=0) forgetSound forgetSlice509x0Data (by decide +kernel)

private def forgetSlice509x16Data : List ForgetWitness := [.low,.cycle [0,5,8,9],.cycle [0,9,8,5,1,10,6,11],.cycle [0,5,8,9],.cycle [0,9,8,5,4,7,14,11],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9],.cycle [0,9,8,5,4,7,14,11],.cycle [0,5,8,9],.cycle [1,5,3,12],.cycle [0,5,8,9],.cycle [2,5,3,12],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9]]
private theorem forgetSlice509x16 : Span (ForgetGoal 509) 16 32 :=
  checked (ok:=forgetOK 509) (start:=16) forgetSound forgetSlice509x16Data (by decide +kernel)

private theorem forgetRow509 : ForgetRow 509 :=
  (splice 16 forgetSlice509x0 forgetSlice509x16)

private def forgetSlice510x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,10,12,6,14,8,9],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice510x0 : Span (ForgetGoal 510) 0 16 :=
  checked (ok:=forgetOK 510) (start:=0) forgetSound forgetSlice510x0Data (by decide +kernel)

private def forgetSlice510x16Data : List ForgetWitness := [.cycle [0,5,6,12,10,2,8,9],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,10,2,8,14,6,5],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11],.cycle [0,4,11],.cycle [0,1,11]]
private theorem forgetSlice510x16 : Span (ForgetGoal 510) 16 32 :=
  checked (ok:=forgetOK 510) (start:=16) forgetSound forgetSlice510x16Data (by decide +kernel)

private theorem forgetRow510 : ForgetRow 510 :=
  (splice 16 forgetSlice510x0 forgetSlice510x16)

private def forgetSlice511x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,9,13,12,10,2,1,11],.cycle [0,1,11],.cycle [0,9,8,2,10,3,1,11],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice511x0 : Span (ForgetGoal 511) 0 16 :=
  checked (ok:=forgetOK 511) (start:=0) forgetSound forgetSlice511x0Data (by decide +kernel)

private def forgetSlice511x16Data : List ForgetWitness := [.cycle [0,9,8,14,6,5,1,11],.cycle [0,1,11],.cycle [0,9,8,14,6,5,1,11],.cycle [0,1,11],.cycle [0,9,8,2,10,3,1,11],.cycle [0,1,11],.cycle [1,2,10,3],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11],.cycle [1,4,11],.cycle [0,1,11]]
private theorem forgetSlice511x16 : Span (ForgetGoal 511) 16 32 :=
  checked (ok:=forgetOK 511) (start:=16) forgetSound forgetSlice511x16Data (by decide +kernel)

private theorem forgetRow511 : ForgetRow 511 :=
  (splice 16 forgetSlice511x0 forgetSlice511x16)

private def forgetSlice512x0Data : List ForgetWitness := [.low,.cycle [0,2,8,9],.cycle [0,9,13,12,10,2,1,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,9,13,12,10,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice512x0 : Span (ForgetGoal 512) 0 16 :=
  checked (ok:=forgetOK 512) (start:=0) forgetSound forgetSlice512x0Data (by decide +kernel)

private def forgetSlice512x16Data : List ForgetWitness := [.cycle [2,5,6,12,13,7,14,8],.cycle [0,2,8,9],.cycle [0,9,13,12,10,2,1,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,9,13,12,10,2,4,11],.cycle [0,2,4,11],.cycle [1,2,4,11],.cycle [0,2,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice512x16 : Span (ForgetGoal 512) 16 32 :=
  checked (ok:=forgetOK 512) (start:=16) forgetSound forgetSlice512x16Data (by decide +kernel)

private theorem forgetRow512 : ForgetRow 512 :=
  (splice 16 forgetSlice512x0 forgetSlice512x16)

private def forgetSlice513x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.low,.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice513x0 : Span (ForgetGoal 513) 0 16 :=
  checked (ok:=forgetOK 513) (start:=0) forgetSound forgetSlice513x0Data (by decide +kernel)

private def forgetSlice513x16Data : List ForgetWitness := [.low,.cycle [0,3,5,6,14,7,1,11],.cycle [0,9,8,2,10,3,1,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [0,9,8,2,10,3,4,11],.cycle [0,3,4,11],.cycle [1,3,4,11],.cycle [0,3,1,11],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice513x16 : Span (ForgetGoal 513) 16 32 :=
  checked (ok:=forgetOK 513) (start:=16) forgetSound forgetSlice513x16Data (by decide +kernel)

private theorem forgetRow513 : ForgetRow 513 :=
  (splice 16 forgetSlice513x0 forgetSlice513x16)

private def forgetSlice514x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice514x0 : Span (ForgetGoal 514) 0 16 :=
  checked (ok:=forgetOK 514) (start:=0) forgetSound forgetSlice514x0Data (by decide +kernel)

private def forgetSlice514x16Data : List ForgetWitness := [.low,.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,9,8,14,6,5,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [0,9,8,2,10,3,4,11],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11],.cycle [2,4,3,10],.cycle [0,4,11],.cycle [1,4,11],.cycle [0,4,11]]
private theorem forgetSlice514x16 : Span (ForgetGoal 514) 16 32 :=
  checked (ok:=forgetOK 514) (start:=16) forgetSound forgetSlice514x16Data (by decide +kernel)

private theorem forgetRow514 : ForgetRow 514 :=
  (splice 16 forgetSlice514x0 forgetSlice514x16)

private def forgetSlice515x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,8,14,7,1,11],.cycle [0,9,8,14,6,5,1,11],.cycle [0,5,1,11],.low,.cycle [0,5,6,12,10,2,8,9],.cycle [0,9,8,14,6,5,1,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [2,5,3,10],.cycle [0,5,1,11]]
private theorem forgetSlice515x0 : Span (ForgetGoal 515) 0 16 :=
  checked (ok:=forgetOK 515) (start:=0) forgetSound forgetSlice515x0Data (by decide +kernel)

private def forgetSlice515x16Data : List ForgetWitness := [.low,.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [0,9,8,14,6,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [0,9,8,14,6,5,4,11],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11],.cycle [2,5,3,10],.cycle [0,5,4,11],.cycle [1,5,4,11],.cycle [0,5,1,11]]
private theorem forgetSlice515x16 : Span (ForgetGoal 515) 16 32 :=
  checked (ok:=forgetOK 515) (start:=16) forgetSound forgetSlice515x16Data (by decide +kernel)

private theorem forgetRow515 : ForgetRow 515 :=
  (splice 16 forgetSlice515x0 forgetSlice515x16)

private def forgetSlice516x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,4,6,12,10,2,8,9],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11]]
private theorem forgetSlice516x0 : Span (ForgetGoal 516) 0 16 :=
  checked (ok:=forgetOK 516) (start:=0) forgetSound forgetSlice516x0Data (by decide +kernel)

private def forgetSlice516x16Data : List ForgetWitness := [.cycle [0,5,7,13,12,10,1,11],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,4,6,12,10,2,8,9],.cycle [0,1,11],.cycle [0,2,8,9],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11],.cycle [0,3,11],.cycle [0,1,11]]
private theorem forgetSlice516x16 : Span (ForgetGoal 516) 16 32 :=
  checked (ok:=forgetOK 516) (start:=16) forgetSound forgetSlice516x16Data (by decide +kernel)

private theorem forgetRow516 : ForgetRow 516 :=
  (splice 16 forgetSlice516x0 forgetSlice516x16)

private def forgetSlice517x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [0,9,8,14,6,4,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11]]
private theorem forgetSlice517x0 : Span (ForgetGoal 517) 0 16 :=
  checked (ok:=forgetOK 517) (start:=0) forgetSound forgetSlice517x0Data (by decide +kernel)

private def forgetSlice517x16Data : List ForgetWitness := [.cycle [0,9,8,14,7,5,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [0,9,8,14,6,4,1,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11],.cycle [1,3,11],.cycle [0,1,11],.cycle [1,2,10],.cycle [0,1,11]]
private theorem forgetSlice517x16 : Span (ForgetGoal 517) 16 32 :=
  checked (ok:=forgetOK 517) (start:=16) forgetSound forgetSlice517x16Data (by decide +kernel)

private theorem forgetRow517 : ForgetRow 517 :=
  (splice 16 forgetSlice517x0 forgetSlice517x16)

private def forgetSlice518x0Data : List ForgetWitness := [.low,.cycle [0,2,8,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,9,13,12,10,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,6,12,13,7,14,8],.cycle [0,2,8,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,9,13,12,10,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice518x0 : Span (ForgetGoal 518) 0 16 :=
  checked (ok:=forgetOK 518) (start:=0) forgetSound forgetSlice518x0Data (by decide +kernel)

private def forgetSlice518x16Data : List ForgetWitness := [.cycle [2,5,7,13,12,6,14,8],.cycle [0,2,8,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,9,13,7,5,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,6,12,13,7,14,8],.cycle [0,2,8,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [0,9,13,7,5,2,3,11],.cycle [0,2,3,11],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice518x16 : Span (ForgetGoal 518) 16 32 :=
  checked (ok:=forgetOK 518) (start:=16) forgetSound forgetSlice518x16Data (by decide +kernel)

private theorem forgetRow518 : ForgetRow 518 :=
  (splice 16 forgetSlice518x0 forgetSlice518x16)

private def forgetSlice519x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11]]
private theorem forgetSlice519x0 : Span (ForgetGoal 519) 0 16 :=
  checked (ok:=forgetOK 519) (start:=0) forgetSound forgetSlice519x0Data (by decide +kernel)

private def forgetSlice519x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,8,14,7,5,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,3,11],.cycle [1,3,11],.cycle [0,3,11]]
private theorem forgetSlice519x16 : Span (ForgetGoal 519) 16 32 :=
  checked (ok:=forgetOK 519) (start:=16) forgetSound forgetSlice519x16Data (by decide +kernel)

private theorem forgetRow519 : ForgetRow 519 :=
  (splice 16 forgetSlice519x0 forgetSlice519x16)

private def forgetSlice520x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,8,14,7,13,9],.cycle [1,4,2,10],.cycle [0,4,1,11],.low,.cycle [0,4,3,11],.cycle [1,4,3,11],.cycle [0,4,1,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,4,3,11],.cycle [1,4,2,10],.cycle [0,4,1,11]]
private theorem forgetSlice520x0 : Span (ForgetGoal 520) 0 16 :=
  checked (ok:=forgetOK 520) (start:=0) forgetSound forgetSlice520x0Data (by decide +kernel)

private def forgetSlice520x16Data : List ForgetWitness := [.low,.cycle [0,4,6,12,10,2,8,9],.cycle [0,9,8,14,6,4,1,11],.cycle [0,4,1,11],.cycle [2,4,5,7,14,6,12,10],.cycle [0,4,2,8,14,7,13,9],.cycle [1,4,2,10],.cycle [0,4,1,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,4,3,11],.cycle [1,4,3,11],.cycle [0,4,1,11],.cycle [0,9,8,14,6,4,3,11],.cycle [0,4,3,11],.cycle [1,4,2,10],.cycle [0,4,1,11]]
private theorem forgetSlice520x16 : Span (ForgetGoal 520) 16 32 :=
  checked (ok:=forgetOK 520) (start:=16) forgetSound forgetSlice520x16Data (by decide +kernel)

private theorem forgetRow520 : ForgetRow 520 :=
  (splice 16 forgetSlice520x0 forgetSlice520x16)

private def forgetSlice521x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,8,14,7,13,9],.cycle [1,5,2,10],.cycle [0,5,1,11],.low,.cycle [0,5,3,11],.cycle [1,5,3,11],.cycle [0,5,1,11],.cycle [0,9,8,14,7,5,3,11],.cycle [0,5,3,11],.cycle [1,5,2,10],.cycle [0,5,1,11]]
private theorem forgetSlice521x0 : Span (ForgetGoal 521) 0 16 :=
  checked (ok:=forgetOK 521) (start:=0) forgetSound forgetSlice521x0Data (by decide +kernel)

private def forgetSlice521x16Data : List ForgetWitness := [.low,.cycle [0,5,4,6,12,10,1,11],.cycle [0,9,8,14,7,5,1,11],.cycle [0,5,1,11],.cycle [2,5,4,6,12,13,9,8],.cycle [0,5,2,8,14,7,13,9],.cycle [1,5,2,10],.cycle [0,5,1,11],.cycle [0,9,8,14,7,5,3,11],.cycle [0,5,3,11],.cycle [1,5,3,11],.cycle [0,5,1,11],.cycle [0,9,8,14,7,5,3,11],.cycle [0,5,3,11],.cycle [1,5,2,10],.cycle [0,5,1,11]]
private theorem forgetSlice521x16 : Span (ForgetGoal 521) 16 32 :=
  checked (ok:=forgetOK 521) (start:=16) forgetSound forgetSlice521x16Data (by decide +kernel)

private theorem forgetRow521 : ForgetRow 521 :=
  (splice 16 forgetSlice521x0 forgetSlice521x16)

private def forgetSlice522x0Data : List ForgetWitness := [.low,.cycle [0,1,6,11],.cycle [0,2,9,14,10,7,13,11],.cycle [0,1,6,11],.cycle [0,3,12,1,6,8,14,10],.cycle [0,1,6,11],.cycle [0,2,12,3],.cycle [0,1,6,11],.cycle [0,4,8,6,11,13,7,10],.cycle [0,1,6,11],.cycle [0,2,9,13,11,6,8,4],.cycle [0,1,6,11],.cycle [0,3,12,1,6,8,14,10],.cycle [0,1,6,11],.cycle [0,2,12,3],.cycle [0,1,6,11]]
private theorem forgetSlice522x0 : Span (ForgetGoal 522) 0 16 :=
  checked (ok:=forgetOK 522) (start:=0) forgetSound forgetSlice522x0Data (by decide +kernel)

private def forgetSlice522x16Data : List ForgetWitness := [.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,2,12,3],.cycle [0,1,6,11],.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,5,7,10],.cycle [0,1,6,11],.cycle [0,2,12,3],.cycle [0,1,6,11]]
private theorem forgetSlice522x16 : Span (ForgetGoal 522) 16 32 :=
  checked (ok:=forgetOK 522) (start:=16) forgetSound forgetSlice522x16Data (by decide +kernel)

private theorem forgetRow522 : ForgetRow 522 :=
  (splice 16 forgetSlice522x0 forgetSlice522x16)

private def forgetSlice523x0Data : List ForgetWitness := [.low,.cycle [0,1,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,8,6],.cycle [0,1,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice523x0 : Span (ForgetGoal 523) 0 16 :=
  checked (ok:=forgetOK 523) (start:=0) forgetSound forgetSlice523x0Data (by decide +kernel)

private def forgetSlice523x16Data : List ForgetWitness := [.cycle [1,5,7,10,14,9,2,12],.cycle [0,1,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,8,6],.cycle [0,1,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice523x16 : Span (ForgetGoal 523) 16 32 :=
  checked (ok:=forgetOK 523) (start:=16) forgetSound forgetSlice523x16Data (by decide +kernel)

private theorem forgetRow523 : ForgetRow 523 :=
  (splice 16 forgetSlice523x0 forgetSlice523x16)

private def forgetSlice524x0Data : List ForgetWitness := [.low,.cycle [0,2,9,14,10,7,13,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,4,8,14,10,7,13,9],.cycle [0,2,4,8,14,9,13,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice524x0 : Span (ForgetGoal 524) 0 16 :=
  checked (ok:=forgetOK 524) (start:=0) forgetSound forgetSlice524x0Data (by decide +kernel)

private def forgetSlice524x16Data : List ForgetWitness := [.cycle [0,10,7,5,2,9,13,11],.cycle [0,2,5,7,13,9,14,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,7,5,2,9,13,11],.cycle [0,2,4,8,14,9,13,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice524x16 : Span (ForgetGoal 524) 16 32 :=
  checked (ok:=forgetOK 524) (start:=16) forgetSound forgetSlice524x16Data (by decide +kernel)

private theorem forgetRow524 : ForgetRow 524 :=
  (splice 16 forgetSlice524x0 forgetSlice524x16)

private def forgetSlice525x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12],.low,.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.low,.cycle [0,3,4,8,14,9,13,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice525x0 : Span (ForgetGoal 525) 0 16 :=
  checked (ok:=forgetOK 525) (start:=0) forgetSound forgetSlice525x0Data (by decide +kernel)

private def forgetSlice525x16Data : List ForgetWitness := [.low,.cycle [0,3,5,7,13,9,14,10],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,6,11,13,7,5,3,12],.cycle [0,3,4,8,14,9,13,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice525x16 : Span (ForgetGoal 525) 16 32 :=
  checked (ok:=forgetOK 525) (start:=16) forgetSound forgetSlice525x16Data (by decide +kernel)

private theorem forgetRow525 : ForgetRow 525 :=
  (splice 16 forgetSlice525x0 forgetSlice525x16)

private def forgetSlice526x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [0,4,2,9,14,8,6,11],.cycle [1,4,2,12],.cycle [1,4,2,12],.low,.cycle [0,4,3,12,2,9,13,11],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice526x0 : Span (ForgetGoal 526) 0 16 :=
  checked (ok:=forgetOK 526) (start:=0) forgetSound forgetSlice526x0Data (by decide +kernel)

private def forgetSlice526x16Data : List ForgetWitness := [.low,.cycle [0,4,5,7,13,9,14,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [0,10,7,5,4,8,6,11],.cycle [0,4,2,9,14,8,6,11],.cycle [1,4,2,12],.cycle [1,4,2,12],.cycle [0,10,7,5,4,8,6,11],.cycle [0,4,3,12,2,9,13,11],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice526x16 : Span (ForgetGoal 526) 16 32 :=
  checked (ok:=forgetOK 526) (start:=16) forgetSound forgetSlice526x16Data (by decide +kernel)

private theorem forgetRow526 : ForgetRow 526 :=
  (splice 16 forgetSlice526x0 forgetSlice526x16)

private def forgetSlice527x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [1,5,3,12],.cycle [0,5,7,10],.cycle [2,5,3,12],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10]]
private theorem forgetSlice527x0 : Span (ForgetGoal 527) 0 16 :=
  checked (ok:=forgetOK 527) (start:=0) forgetSound forgetSlice527x0Data (by decide +kernel)

private def forgetSlice527x16Data : List ForgetWitness := [.low,.cycle [0,5,7,10],.cycle [0,10,7,5,4,8,6,11],.cycle [0,5,7,10],.cycle [0,10,7,5,2,9,13,11],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10],.cycle [0,10,7,5,4,8,6,11],.cycle [0,5,7,10],.cycle [1,5,3,12],.cycle [0,5,7,10],.cycle [2,5,3,12],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10]]
private theorem forgetSlice527x16 : Span (ForgetGoal 527) 16 32 :=
  checked (ok:=forgetOK 527) (start:=16) forgetSound forgetSlice527x16Data (by decide +kernel)

private theorem forgetRow527 : ForgetRow 527 :=
  (splice 16 forgetSlice527x0 forgetSlice527x16)

theorem forgetGroup480 : Span ForgetRow 480 528 :=
  (splice 504 (splice 492 (splice 486 (splice 483 (splice 481 (rowUnit 480 forgetRow480) (splice 482 (rowUnit 481 forgetRow481) (rowUnit 482 forgetRow482))) (splice 484 (rowUnit 483 forgetRow483) (splice 485 (rowUnit 484 forgetRow484) (rowUnit 485 forgetRow485)))) (splice 489 (splice 487 (rowUnit 486 forgetRow486) (splice 488 (rowUnit 487 forgetRow487) (rowUnit 488 forgetRow488))) (splice 490 (rowUnit 489 forgetRow489) (splice 491 (rowUnit 490 forgetRow490) (rowUnit 491 forgetRow491))))) (splice 498 (splice 495 (splice 493 (rowUnit 492 forgetRow492) (splice 494 (rowUnit 493 forgetRow493) (rowUnit 494 forgetRow494))) (splice 496 (rowUnit 495 forgetRow495) (splice 497 (rowUnit 496 forgetRow496) (rowUnit 497 forgetRow497)))) (splice 501 (splice 499 (rowUnit 498 forgetRow498) (splice 500 (rowUnit 499 forgetRow499) (rowUnit 500 forgetRow500))) (splice 502 (rowUnit 501 forgetRow501) (splice 503 (rowUnit 502 forgetRow502) (rowUnit 503 forgetRow503)))))) (splice 516 (splice 510 (splice 507 (splice 505 (rowUnit 504 forgetRow504) (splice 506 (rowUnit 505 forgetRow505) (rowUnit 506 forgetRow506))) (splice 508 (rowUnit 507 forgetRow507) (splice 509 (rowUnit 508 forgetRow508) (rowUnit 509 forgetRow509)))) (splice 513 (splice 511 (rowUnit 510 forgetRow510) (splice 512 (rowUnit 511 forgetRow511) (rowUnit 512 forgetRow512))) (splice 514 (rowUnit 513 forgetRow513) (splice 515 (rowUnit 514 forgetRow514) (rowUnit 515 forgetRow515))))) (splice 522 (splice 519 (splice 517 (rowUnit 516 forgetRow516) (splice 518 (rowUnit 517 forgetRow517) (rowUnit 518 forgetRow518))) (splice 520 (rowUnit 519 forgetRow519) (splice 521 (rowUnit 520 forgetRow520) (rowUnit 521 forgetRow521)))) (splice 525 (splice 523 (rowUnit 522 forgetRow522) (splice 524 (rowUnit 523 forgetRow523) (rowUnit 524 forgetRow524))) (splice 526 (rowUnit 525 forgetRow525) (splice 527 (rowUnit 526 forgetRow526) (rowUnit 527 forgetRow527)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
