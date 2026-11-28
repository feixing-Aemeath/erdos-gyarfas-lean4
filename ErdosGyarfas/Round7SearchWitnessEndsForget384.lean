import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice384x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6],.cycle [0,2,8,6],.cycle [0,1,7,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,9,10,7,1,12,11],.cycle [0,1,7,6],.cycle [0,2,8,6],.cycle [0,1,7,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice384x0 : Span (ForgetGoal 384) 0 16 :=
  checked (ok:=forgetOK 384) (start:=0) forgetSound forgetSlice384x0Data (by decide +kernel)

private def forgetSlice384x16Data : List ForgetWitness := [.cycle [0,5,10,9,8,2,12,11],.cycle [0,1,7,6],.cycle [0,2,8,6],.cycle [0,1,7,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,9,8,6,7,10,5],.cycle [0,1,7,6],.cycle [0,2,8,6],.cycle [0,1,7,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice384x16 : Span (ForgetGoal 384) 16 32 :=
  checked (ok:=forgetOK 384) (start:=16) forgetSound forgetSlice384x16Data (by decide +kernel)

private theorem forgetRow384 : ForgetRow 384 :=
  (splice 16 forgetSlice384x0 forgetSlice384x16)

private def forgetSlice385x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,6,8,9,4,1,12,11],.cycle [0,1,7,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice385x0 : Span (ForgetGoal 385) 0 16 :=
  checked (ok:=forgetOK 385) (start:=0) forgetSound forgetSlice385x0Data (by decide +kernel)

private def forgetSlice385x16Data : List ForgetWitness := [.cycle [1,5,10,7],.cycle [0,1,7,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,5,10,7],.cycle [0,1,7,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice385x16 : Span (ForgetGoal 385) 16 32 :=
  checked (ok:=forgetOK 385) (start:=16) forgetSound forgetSlice385x16Data (by decide +kernel)

private theorem forgetRow385 : ForgetRow 385 :=
  (splice 16 forgetSlice385x0 forgetSlice385x16)

private def forgetSlice386x0Data : List ForgetWitness := [.low,.cycle [0,2,8,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,4,9,8],.cycle [0,2,8,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice386x0 : Span (ForgetGoal 386) 0 16 :=
  checked (ok:=forgetOK 386) (start:=0) forgetSound forgetSlice386x0Data (by decide +kernel)

private def forgetSlice386x16Data : List ForgetWitness := [.cycle [0,6,7,10,5,2,12,11],.cycle [0,2,8,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,4,9,8],.cycle [0,2,8,6],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice386x16 : Span (ForgetGoal 386) 16 32 :=
  checked (ok:=forgetOK 386) (start:=16) forgetSound forgetSlice386x16Data (by decide +kernel)

private theorem forgetRow386 : ForgetRow 386 :=
  (splice 16 forgetSlice386x0 forgetSlice386x16)

private def forgetSlice387x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11]]
private theorem forgetSlice387x0 : Span (ForgetGoal 387) 0 16 :=
  checked (ok:=forgetOK 387) (start:=0) forgetSound forgetSlice387x0Data (by decide +kernel)

private def forgetSlice387x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11],.cycle [0,6,7,10,9,4,3,11],.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11]]
private theorem forgetSlice387x16 : Span (ForgetGoal 387) 16 32 :=
  checked (ok:=forgetOK 387) (start:=16) forgetSound forgetSlice387x16Data (by decide +kernel)

private theorem forgetRow387 : ForgetRow 387 :=
  (splice 16 forgetSlice387x0 forgetSlice387x16)

private def forgetSlice388x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7,10,9,8,6],.low,.cycle [2,4,9,8],.cycle [1,4,2,12],.cycle [1,4,2,12],.low,.cycle [0,4,3,11],.cycle [0,6,7,10,9,4,3,11],.cycle [0,4,3,11],.cycle [2,4,9,8],.cycle [0,4,3,11],.cycle [1,4,2,12],.cycle [0,4,3,11]]
private theorem forgetSlice388x0 : Span (ForgetGoal 388) 0 16 :=
  checked (ok:=forgetOK 388) (start:=0) forgetSound forgetSlice388x0Data (by decide +kernel)

private def forgetSlice388x16Data : List ForgetWitness := [.low,.cycle [4,5,10,9],.cycle [4,5,10,9],.cycle [4,5,10,9],.cycle [2,4,9,8],.cycle [2,4,9,8],.cycle [1,4,2,12],.cycle [1,4,2,12],.cycle [4,5,10,9],.cycle [0,4,3,11],.cycle [4,5,10,9],.cycle [0,4,3,11],.cycle [2,4,9,8],.cycle [0,4,3,11],.cycle [1,4,2,12],.cycle [0,4,3,11]]
private theorem forgetSlice388x16 : Span (ForgetGoal 388) 16 32 :=
  checked (ok:=forgetOK 388) (start:=16) forgetSound forgetSlice388x16Data (by decide +kernel)

private theorem forgetRow388 : ForgetRow 388 :=
  (splice 16 forgetSlice388x0 forgetSlice388x16)

private def forgetSlice389x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,7],.low,.cycle [0,5,2,8,9,10,7,6],.cycle [1,5,2,12],.cycle [1,5,2,12],.low,.cycle [0,5,3,11],.cycle [1,5,10,7],.cycle [0,5,3,11],.cycle [0,6,7,10,5,2,12,11],.cycle [0,5,3,11],.cycle [1,5,2,12],.cycle [0,5,3,11]]
private theorem forgetSlice389x0 : Span (ForgetGoal 389) 0 16 :=
  checked (ok:=forgetOK 389) (start:=0) forgetSound forgetSlice389x0Data (by decide +kernel)

private def forgetSlice389x16Data : List ForgetWitness := [.low,.cycle [4,5,10,9],.cycle [1,5,10,7],.cycle [1,5,10,7],.cycle [4,5,10,9],.cycle [4,5,10,9],.cycle [1,5,2,12],.cycle [1,5,2,12],.cycle [4,5,10,9],.cycle [0,5,3,11],.cycle [1,5,10,7],.cycle [0,5,3,11],.cycle [4,5,10,9],.cycle [0,5,3,11],.cycle [1,5,2,12],.cycle [0,5,3,11]]
private theorem forgetSlice389x16 : Span (ForgetGoal 389) 16 32 :=
  checked (ok:=forgetOK 389) (start:=16) forgetSound forgetSlice389x16Data (by decide +kernel)

private theorem forgetRow389 : ForgetRow 389 :=
  (splice 16 forgetSlice389x0 forgetSlice389x16)

private def forgetSlice390x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,8,12,6,9,10,2],.low,.low,.low,.cycle [0,1,8,11,2,10,7,4],.low,.cycle [0,1,8,11,2,10,7,4],.cycle [0,2,10,9,6,12,7,4],.cycle [0,1,8,11,2,10,7,4]]
private theorem forgetSlice390x0 : Span (ForgetGoal 390) 0 16 :=
  checked (ok:=forgetOK 390) (start:=0) forgetSound forgetSlice390x0Data (by decide +kernel)

private def forgetSlice390x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11,5],.low,.cycle [0,1,9,6,12,8,11,5],.cycle [0,2,11,5],.cycle [0,2,11,5],.low,.cycle [0,1,8,11,2,10,7,4],.cycle [0,2,11,5],.cycle [0,2,11,5],.cycle [0,3,6,9,1,8,11,5],.cycle [0,1,8,11,2,10,7,4],.cycle [0,2,11,5],.cycle [0,2,11,5]]
private theorem forgetSlice390x16 : Span (ForgetGoal 390) 16 32 :=
  checked (ok:=forgetOK 390) (start:=16) forgetSound forgetSlice390x16Data (by decide +kernel)

private theorem forgetRow390 : ForgetRow 390 :=
  (splice 16 forgetSlice390x0 forgetSlice390x16)

private def forgetSlice391x0Data : List ForgetWitness := [.low,.iso 29 [2,5,3,0,4,1,6,7,10,11,8,12,9],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,4,7,10,9,6,12,8],.cycle [1,4,7,10,9,6,12,8],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,2,10,9],.cycle [1,2,10,9]]
private theorem forgetSlice391x0 : Span (ForgetGoal 391) 0 16 :=
  checked (ok:=forgetOK 391) (start:=0) forgetSound forgetSlice391x0Data (by decide +kernel)

private def forgetSlice391x16Data : List ForgetWitness := [.cycle [1,5,11,8],.cycle [1,5,11,8],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,5,11,8],.cycle [1,5,11,8],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,2,10,9],.cycle [1,2,10,9]]
private theorem forgetSlice391x16 : Span (ForgetGoal 391) 16 32 :=
  checked (ok:=forgetOK 391) (start:=16) forgetSound forgetSlice391x16Data (by decide +kernel)

private theorem forgetRow391 : ForgetRow 391 :=
  (splice 16 forgetSlice391x0 forgetSlice391x16)

private def forgetSlice392x0Data : List ForgetWitness := [.low,.iso 30 [1,4,5,0,3,6,2,8,9,11,7,10,12],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [1,8,12,6,3,2,10,9],.cycle [1,8,12,6,3,2,10,9],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [2,4,7,10],.cycle [2,4,7,10],.cycle [1,2,10,9],.cycle [1,2,10,9],.cycle [2,4,7,10],.cycle [2,4,7,10],.cycle [1,2,10,9],.cycle [1,2,10,9]]
private theorem forgetSlice392x0 : Span (ForgetGoal 392) 0 16 :=
  checked (ok:=forgetOK 392) (start:=0) forgetSound forgetSlice392x0Data (by decide +kernel)

private def forgetSlice392x16Data : List ForgetWitness := [.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice392x16 : Span (ForgetGoal 392) 16 32 :=
  checked (ok:=forgetOK 392) (start:=16) forgetSound forgetSlice392x16Data (by decide +kernel)

private theorem forgetRow392 : ForgetRow 392 :=
  (splice 16 forgetSlice392x0 forgetSlice392x16)

private def forgetSlice393x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6,9],.low,.cycle [1,8,12,6,3,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.low,.cycle [1,8,12,7,4,3,6,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,8,12,6,3,2,10,9],.cycle [1,8,12,6,3,2,10,9],.cycle [1,3,6,9],.cycle [1,3,6,9]]
private theorem forgetSlice393x0 : Span (ForgetGoal 393) 0 16 :=
  checked (ok:=forgetOK 393) (start:=0) forgetSound forgetSlice393x0Data (by decide +kernel)

private def forgetSlice393x16Data : List ForgetWitness := [.low,.cycle [2,10,7,12,6,3,5,11],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [2,3,5,11],.cycle [2,3,5,11],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [1,8,12,7,4,3,6,9],.cycle [1,8,12,7,4,3,6,9],.cycle [1,3,6,9],.cycle [1,3,6,9],.cycle [2,3,5,11],.cycle [2,3,5,11],.cycle [1,3,6,9],.cycle [1,3,6,9]]
private theorem forgetSlice393x16 : Span (ForgetGoal 393) 16 32 :=
  checked (ok:=forgetOK 393) (start:=16) forgetSound forgetSlice393x16Data (by decide +kernel)

private theorem forgetRow393 : ForgetRow 393 :=
  (splice 16 forgetSlice393x0 forgetSlice393x16)

private def forgetSlice394x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7,10,9,6,12,8],.low,.cycle [2,4,7,10],.cycle [2,4,7,10],.cycle [2,4,7,10],.low,.cycle [1,8,12,7,4,3,6,9],.cycle [1,4,3,6,12,7,10,9],.cycle [1,4,3,6,12,7,10,9],.cycle [2,4,7,10],.cycle [2,4,7,10],.cycle [2,4,7,10],.cycle [2,4,7,10]]
private theorem forgetSlice394x0 : Span (ForgetGoal 394) 0 16 :=
  checked (ok:=forgetOK 394) (start:=0) forgetSound forgetSlice394x0Data (by decide +kernel)

private def forgetSlice394x16Data : List ForgetWitness := [.low,.cycle [1,8,11,5,4,7,10,9],.cycle [1,4,5,11,8,12,6,9],.cycle [1,4,5,11,8,12,6,9],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [1,8,11,5,4,3,6,9],.cycle [1,8,11,5,4,3,6,9],.cycle [1,4,3,6,12,7,10,9],.cycle [1,4,3,6,12,7,10,9],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [2,4,5,11]]
private theorem forgetSlice394x16 : Span (ForgetGoal 394) 16 32 :=
  checked (ok:=forgetOK 394) (start:=16) forgetSound forgetSlice394x16Data (by decide +kernel)

private theorem forgetRow394 : ForgetRow 394 :=
  (splice 16 forgetSlice394x0 forgetSlice394x16)

private def forgetSlice395x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,11,8],.low,.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.low,.cycle [2,10,7,12,6,3,5,11],.cycle [1,5,11,8],.cycle [1,5,11,8],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice395x0 : Span (ForgetGoal 395) 0 16 :=
  checked (ok:=forgetOK 395) (start:=0) forgetSound forgetSlice395x0Data (by decide +kernel)

private def forgetSlice395x16Data : List ForgetWitness := [.low,.cycle [1,8,11,5,4,7,10,9],.cycle [1,5,11,8],.cycle [1,5,11,8],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [1,8,11,5,4,7,10,9],.cycle [1,8,11,5,4,7,10,9],.cycle [1,5,11,8],.cycle [1,5,11,8],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice395x16 : Span (ForgetGoal 395) 16 32 :=
  checked (ok:=forgetOK 395) (start:=16) forgetSound forgetSlice395x16Data (by decide +kernel)

private theorem forgetRow395 : ForgetRow 395 :=
  (splice 16 forgetSlice395x0 forgetSlice395x16)

private def forgetSlice396x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,2],.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,6,11,8,12,7,4],.cycle [0,2,9,1,6,11,8,3],.cycle [0,1,9,2]]
private theorem forgetSlice396x0 : Span (ForgetGoal 396) 0 16 :=
  checked (ok:=forgetOK 396) (start:=0) forgetSound forgetSlice396x0Data (by decide +kernel)

private def forgetSlice396x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,9,2,10,11,8,3],.cycle [0,2,10,5],.cycle [0,1,9,2],.low,.cycle [0,1,6,11,8,12,7,4],.cycle [0,2,10,5],.cycle [0,1,9,2],.cycle [0,3,8,12,9,2,10,5],.cycle [0,1,6,11,8,12,7,4],.cycle [0,2,10,5],.cycle [0,1,9,2]]
private theorem forgetSlice396x16 : Span (ForgetGoal 396) 16 32 :=
  checked (ok:=forgetOK 396) (start:=16) forgetSound forgetSlice396x16Data (by decide +kernel)

private theorem forgetRow396 : ForgetRow 396 :=
  (splice 16 forgetSlice396x0 forgetSlice396x16)

private def forgetSlice397x0Data : List ForgetWitness := [.low,.iso 29 [2,5,4,3,0,8,7,1,9,10,11,6,12],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,11,6,7,12,9],.cycle [1,3,8,11,6,7,12,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice397x0 : Span (ForgetGoal 397) 0 16 :=
  checked (ok:=forgetOK 397) (start:=0) forgetSound forgetSlice397x0Data (by decide +kernel)

private def forgetSlice397x16Data : List ForgetWitness := [.cycle [1,5,10,2,9,12,7,6],.cycle [1,5,10,2,9,12,7,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,11,6,7,12,9],.cycle [1,3,8,11,6,7,12,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice397x16 : Span (ForgetGoal 397) 16 32 :=
  checked (ok:=forgetOK 397) (start:=16) forgetSound forgetSlice397x16Data (by decide +kernel)

private theorem forgetRow397 : ForgetRow 397 :=
  (splice 16 forgetSlice397x0 forgetSlice397x16)

private def forgetSlice398x0Data : List ForgetWitness := [.low,.iso 30 [1,3,0,5,4,7,10,9,6,2,8,11,12],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,6,7,12,8,3,2,9],.cycle [1,6,7,12,8,3,2,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,7,6,11,8,12,9],.cycle [2,4,7,6,11,8,12,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,6,7,12,8,3,2,9],.cycle [1,6,7,12,8,3,2,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice398x0 : Span (ForgetGoal 398) 0 16 :=
  checked (ok:=forgetOK 398) (start:=0) forgetSound forgetSlice398x0Data (by decide +kernel)

private def forgetSlice398x16Data : List ForgetWitness := [.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice398x16 : Span (ForgetGoal 398) 16 32 :=
  checked (ok:=forgetOK 398) (start:=16) forgetSound forgetSlice398x16Data (by decide +kernel)

private theorem forgetRow398 : ForgetRow 398 :=
  (splice 16 forgetSlice398x0 forgetSlice398x16)

private def forgetSlice399x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,11,6,7,12,9],.low,.cycle [1,6,7,12,8,3,2,9],.cycle [1,3,2,9],.cycle [1,3,2,9],.low,.cycle [1,6,7,4,3,8,12,9],.cycle [1,3,4,7,12,8,11,6],.cycle [1,3,4,7,12,8,11,6],.cycle [1,6,7,4,3,8,12,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,3,2,9],.cycle [1,3,2,9]]
private theorem forgetSlice399x0 : Span (ForgetGoal 399) 0 16 :=
  checked (ok:=forgetOK 399) (start:=0) forgetSound forgetSlice399x0Data (by decide +kernel)

private def forgetSlice399x16Data : List ForgetWitness := [.low,.cycle [3,5,10,11,6,7,12,8],.cycle [1,3,5,10,11,8,12,9],.cycle [1,3,5,10,11,8,12,9],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,2,9],.cycle [1,3,2,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,3,4,7,12,8,11,6],.cycle [1,3,4,7,12,8,11,6],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,2,9],.cycle [1,3,2,9]]
private theorem forgetSlice399x16 : Span (ForgetGoal 399) 16 32 :=
  checked (ok:=forgetOK 399) (start:=16) forgetSound forgetSlice399x16Data (by decide +kernel)

private theorem forgetRow399 : ForgetRow 399 :=
  (splice 16 forgetSlice399x0 forgetSlice399x16)

private def forgetSlice400x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7,6],.low,.cycle [2,4,7,6,11,8,12,9],.cycle [1,4,2,9],.cycle [1,4,2,9],.low,.cycle [1,6,7,4,3,8,12,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,6,7,4,3,8,12,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice400x0 : Span (ForgetGoal 400) 0 16 :=
  checked (ok:=forgetOK 400) (start:=0) forgetSound forgetSlice400x0Data (by decide +kernel)

private def forgetSlice400x16Data : List ForgetWitness := [.low,.cycle [1,6,7,4,5,10,2,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,2,9],.cycle [1,4,2,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,6,7,4,3,8,12,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice400x16 : Span (ForgetGoal 400) 16 32 :=
  checked (ok:=forgetOK 400) (start:=16) forgetSound forgetSlice400x16Data (by decide +kernel)

private theorem forgetRow400 : ForgetRow 400 :=
  (splice 16 forgetSlice400x0 forgetSlice400x16)

private def forgetSlice401x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,2,9,12,7,6],.low,.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.low,.cycle [3,5,10,11,6,7,12,8],.cycle [1,5,3,8,11,10,2,9],.cycle [1,5,3,8,11,10,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice401x0 : Span (ForgetGoal 401) 0 16 :=
  checked (ok:=forgetOK 401) (start:=0) forgetSound forgetSlice401x0Data (by decide +kernel)

private def forgetSlice401x16Data : List ForgetWitness := [.low,.cycle [1,6,7,4,5,10,2,9],.cycle [1,5,4,7,12,8,11,6],.cycle [1,5,4,7,12,8,11,6],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,6,7,4,5,10,2,9],.cycle [1,6,7,4,5,10,2,9],.cycle [1,5,3,8,11,10,2,9],.cycle [1,5,3,8,11,10,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice401x16 : Span (ForgetGoal 401) 16 32 :=
  checked (ok:=forgetOK 401) (start:=16) forgetSound forgetSlice401x16Data (by decide +kernel)

private theorem forgetRow401 : ForgetRow 401 :=
  (splice 16 forgetSlice401x0 forgetSlice401x16)

private def forgetSlice402x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,12,7,9,8,2],.low,.low,.low,.cycle [0,1,6,10,8,9,7,4],.low,.cycle [0,1,6,10,8,9,7,4],.cycle [0,2,8,9,1,6,10,3],.cycle [0,1,6,10,8,9,7,4]]
private theorem forgetSlice402x0 : Span (ForgetGoal 402) 0 16 :=
  checked (ok:=forgetOK 402) (start:=0) forgetSound forgetSlice402x0Data (by decide +kernel)

private def forgetSlice402x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11,5],.low,.cycle [0,1,6,10,8,2,11,5],.cycle [0,2,11,5],.cycle [0,2,11,5],.low,.cycle [0,1,6,10,8,2,11,5],.cycle [0,2,11,5],.cycle [0,2,11,5],.cycle [0,3,10,6,1,9,7,4],.cycle [0,1,6,10,8,2,11,5],.cycle [0,2,11,5],.cycle [0,2,11,5]]
private theorem forgetSlice402x16 : Span (ForgetGoal 402) 16 32 :=
  checked (ok:=forgetOK 402) (start:=16) forgetSound forgetSlice402x16Data (by decide +kernel)

private theorem forgetRow402 : ForgetRow 402 :=
  (splice 16 forgetSlice402x0 forgetSlice402x16)

private def forgetSlice403x0Data : List ForgetWitness := [.low,.iso 29 [2,5,0,4,3,7,1,10,8,11,12,6,9],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,9],.cycle [1,2,8,9]]
private theorem forgetSlice403x0 : Span (ForgetGoal 403) 0 16 :=
  checked (ok:=forgetOK 403) (start:=0) forgetSound forgetSlice403x0Data (by decide +kernel)

private def forgetSlice403x16Data : List ForgetWitness := [.cycle [1,5,11,12,6,10,8,9],.cycle [1,5,11,12,6,10,8,9],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [1,2,8,9],.cycle [1,2,8,9]]
private theorem forgetSlice403x16 : Span (ForgetGoal 403) 16 32 :=
  checked (ok:=forgetOK 403) (start:=16) forgetSound forgetSlice403x16Data (by decide +kernel)

private theorem forgetRow403 : ForgetRow 403 :=
  (splice 16 forgetSlice403x0 forgetSlice403x16)

private def forgetSlice404x0Data : List ForgetWitness := [.low,.iso 31 [1,5,0,3,4,7,10,11,2,6,9,12,8],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [2,3,10,8],.cycle [2,3,10,8],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [1,6,10,8,2,4,7,9],.cycle [1,6,10,8,2,4,7,9],.cycle [1,2,8,9],.cycle [1,2,8,9],.cycle [2,3,10,8],.cycle [2,3,10,8],.cycle [1,2,8,9],.cycle [1,2,8,9]]
private theorem forgetSlice404x0 : Span (ForgetGoal 404) 0 16 :=
  checked (ok:=forgetOK 404) (start:=0) forgetSound forgetSlice404x0Data (by decide +kernel)

private def forgetSlice404x16Data : List ForgetWitness := [.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice404x16 : Span (ForgetGoal 404) 16 32 :=
  checked (ok:=forgetOK 404) (start:=16) forgetSound forgetSlice404x16Data (by decide +kernel)

private theorem forgetRow404 : ForgetRow 404 :=
  (splice 16 forgetSlice404x0 forgetSlice404x16)

private def forgetSlice405x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,10,6],.low,.cycle [2,3,10,8],.cycle [1,3,10,6],.cycle [1,3,10,6],.low,.cycle [2,8,10,3,4,7,12,11],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,3,10,8],.cycle [2,3,10,8],.cycle [1,3,10,6],.cycle [1,3,10,6]]
private theorem forgetSlice405x0 : Span (ForgetGoal 405) 0 16 :=
  checked (ok:=forgetOK 405) (start:=0) forgetSound forgetSlice405x0Data (by decide +kernel)

private def forgetSlice405x16Data : List ForgetWitness := [.low,.cycle [3,5,11,12,7,9,8,10],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,3,5,11],.cycle [2,3,5,11],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,8,9,7,4,3,5,11],.cycle [2,8,9,7,4,3,5,11],.cycle [1,3,10,6],.cycle [1,3,10,6],.cycle [2,3,5,11],.cycle [2,3,5,11],.cycle [1,3,10,6],.cycle [1,3,10,6]]
private theorem forgetSlice405x16 : Span (ForgetGoal 405) 16 32 :=
  checked (ok:=forgetOK 405) (start:=16) forgetSound forgetSlice405x16Data (by decide +kernel)

private theorem forgetRow405 : ForgetRow 405 :=
  (splice 16 forgetSlice405x0 forgetSlice405x16)

private def forgetSlice406x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7,9],.low,.cycle [1,6,10,8,2,4,7,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.low,.cycle [2,8,10,3,4,7,12,11],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,6,10,3,4,2,8,9],.cycle [1,6,10,3,4,2,8,9],.cycle [1,4,7,9],.cycle [1,4,7,9]]
private theorem forgetSlice406x0 : Span (ForgetGoal 406) 0 16 :=
  checked (ok:=forgetOK 406) (start:=0) forgetSound forgetSlice406x0Data (by decide +kernel)

private def forgetSlice406x16Data : List ForgetWitness := [.low,.cycle [1,6,12,11,5,4,7,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,6,12,11,5,4,7,9],.cycle [1,6,12,11,5,4,7,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [2,4,5,11],.cycle [2,4,5,11],.cycle [1,4,7,9],.cycle [1,4,7,9]]
private theorem forgetSlice406x16 : Span (ForgetGoal 406) 16 32 :=
  checked (ok:=forgetOK 406) (start:=16) forgetSound forgetSlice406x16Data (by decide +kernel)

private theorem forgetRow406 : ForgetRow 406 :=
  (splice 16 forgetSlice406x0 forgetSlice406x16)

private def forgetSlice407x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,11,12,6,10,8,9],.low,.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.low,.cycle [3,5,11,12,7,9,8,10],.cycle [1,5,3,10,6,12,7,9],.cycle [1,5,3,10,6,12,7,9],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice407x0 : Span (ForgetGoal 407) 0 16 :=
  checked (ok:=forgetOK 407) (start:=0) forgetSound forgetSlice407x0Data (by decide +kernel)

private def forgetSlice407x16Data : List ForgetWitness := [.low,.cycle [1,6,12,11,5,4,7,9],.cycle [1,5,4,7,9,8,10,6],.cycle [1,5,4,7,9,8,10,6],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [1,6,10,3,5,4,7,9],.cycle [1,6,10,3,5,4,7,9],.cycle [1,5,3,10,6,12,7,9],.cycle [1,5,3,10,6,12,7,9],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11],.cycle [2,5,11]]
private theorem forgetSlice407x16 : Span (ForgetGoal 407) 16 32 :=
  checked (ok:=forgetOK 407) (start:=16) forgetSound forgetSlice407x16Data (by decide +kernel)

private theorem forgetRow407 : ForgetRow 407 :=
  (splice 16 forgetSlice407x0 forgetSlice407x16)

private def forgetSlice408x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,11,2],.low,.low,.low,.cycle [0,1,11,2],.low,.cycle [0,1,9,8,7,12,6,4],.cycle [0,2,11,1,9,8,7,3],.cycle [0,1,11,2]]
private theorem forgetSlice408x0 : Span (ForgetGoal 408) 0 16 :=
  checked (ok:=forgetOK 408) (start:=0) forgetSound forgetSlice408x0Data (by decide +kernel)

private def forgetSlice408x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,11,2],.low,.cycle [0,1,9,10,6,12,7,3],.cycle [0,2,8,7,12,6,10,5],.cycle [0,1,11,2],.low,.cycle [0,1,9,8,7,12,6,4],.cycle [0,2,8,7,12,6,10,5],.cycle [0,1,11,2],.cycle [0,3,7,8,9,10,6,4],.cycle [0,1,9,8,7,12,6,4],.cycle [0,2,8,7,12,6,10,5],.cycle [0,1,11,2]]
private theorem forgetSlice408x16 : Span (ForgetGoal 408) 16 32 :=
  checked (ok:=forgetOK 408) (start:=16) forgetSound forgetSlice408x16Data (by decide +kernel)

private theorem forgetRow408 : ForgetRow 408 :=
  (splice 16 forgetSlice408x0 forgetSlice408x16)

private def forgetSlice409x0Data : List ForgetWitness := [.low,.iso 31 [2,5,4,3,0,1,7,10,6,8,11,9,12],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,7,12,11,2,8,9],.cycle [1,3,7,12,11,2,8,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,4,6,10,9,8,2,11],.cycle [1,4,6,10,9,8,2,11],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,3,7,8,9,10,6,4],.cycle [1,3,7,8,9,10,6,4],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice409x0 : Span (ForgetGoal 409) 0 16 :=
  checked (ok:=forgetOK 409) (start:=0) forgetSound forgetSlice409x0Data (by decide +kernel)

private def forgetSlice409x16Data : List ForgetWitness := [.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice409x16 : Span (ForgetGoal 409) 16 32 :=
  checked (ok:=forgetOK 409) (start:=16) forgetSound forgetSlice409x16Data (by decide +kernel)

private theorem forgetRow409 : ForgetRow 409 :=
  (splice 16 forgetSlice409x0 forgetSlice409x16)

private def forgetSlice410x0Data : List ForgetWitness := [.low,.iso 30 [1,3,5,4,0,2,6,9,11,10,7,12,8],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,9,8,2,4,6,12,11],.cycle [1,9,8,2,4,6,12,11],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice410x0 : Span (ForgetGoal 410) 0 16 :=
  checked (ok:=forgetOK 410) (start:=0) forgetSound forgetSlice410x0Data (by decide +kernel)

private def forgetSlice410x16Data : List ForgetWitness := [.cycle [2,5,10,9,8,7,12,11],.cycle [2,5,10,9,8,7,12,11],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,2,11],.cycle [1,2,11],.cycle [1,9,8,2,4,6,12,11],.cycle [1,9,8,2,4,6,12,11],.cycle [1,2,11],.cycle [1,2,11],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,2,11],.cycle [1,2,11]]
private theorem forgetSlice410x16 : Span (ForgetGoal 410) 16 32 :=
  checked (ok:=forgetOK 410) (start:=16) forgetSound forgetSlice410x16Data (by decide +kernel)

private theorem forgetRow410 : ForgetRow 410 :=
  (splice 16 forgetSlice410x0 forgetSlice410x16)

private def forgetSlice411x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,7,12,11,2,8,9],.low,.cycle [2,3,7,8],.cycle [1,3,2,11],.cycle [1,3,2,11],.low,.cycle [2,8,7,3,4,6,12,11],.cycle [1,3,4,6,12,7,8,9],.cycle [1,3,4,6,12,7,8,9],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,3,2,11],.cycle [1,3,2,11]]
private theorem forgetSlice411x0 : Span (ForgetGoal 411) 0 16 :=
  checked (ok:=forgetOK 411) (start:=0) forgetSound forgetSlice411x0Data (by decide +kernel)

private def forgetSlice411x16Data : List ForgetWitness := [.low,.cycle [1,9,10,5,3,7,12,11],.cycle [1,3,5,10,9,8,2,11],.cycle [1,3,5,10,9,8,2,11],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,3,2,11],.cycle [1,3,2,11],.cycle [1,9,10,5,3,7,12,11],.cycle [1,9,10,5,3,7,12,11],.cycle [1,3,4,6,12,7,8,9],.cycle [1,3,4,6,12,7,8,9],.cycle [2,3,7,8],.cycle [2,3,7,8],.cycle [1,3,2,11],.cycle [1,3,2,11]]
private theorem forgetSlice411x16 : Span (ForgetGoal 411) 16 32 :=
  checked (ok:=forgetOK 411) (start:=16) forgetSound forgetSlice411x16Data (by decide +kernel)

private theorem forgetRow411 : ForgetRow 411 :=
  (splice 16 forgetSlice411x0 forgetSlice411x16)

private def forgetSlice412x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,6,10,9,8,2,11],.low,.cycle [1,9,8,2,4,6,12,11],.cycle [1,4,2,11],.cycle [1,4,2,11],.low,.cycle [2,8,7,3,4,6,12,11],.cycle [1,4,3,7,12,6,10,9],.cycle [1,4,3,7,12,6,10,9],.cycle [1,9,8,2,4,6,12,11],.cycle [1,9,8,2,4,6,12,11],.cycle [1,4,2,11],.cycle [1,4,2,11]]
private theorem forgetSlice412x0 : Span (ForgetGoal 412) 0 16 :=
  checked (ok:=forgetOK 412) (start:=0) forgetSound forgetSlice412x0Data (by decide +kernel)

private def forgetSlice412x16Data : List ForgetWitness := [.low,.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [1,4,2,11],.cycle [1,4,2,11],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [1,4,2,11],.cycle [1,4,2,11]]
private theorem forgetSlice412x16 : Span (ForgetGoal 412) 16 32 :=
  checked (ok:=forgetOK 412) (start:=16) forgetSound forgetSlice412x16Data (by decide +kernel)

private theorem forgetRow412 : ForgetRow 412 :=
  (splice 16 forgetSlice412x0 forgetSlice412x16)

private def forgetSlice413x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,9],.low,.cycle [2,5,10,9,8,7,12,11],.cycle [1,5,2,11],.cycle [1,5,2,11],.low,.cycle [1,9,10,5,3,7,12,11],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [1,9,8,7,3,5,2,11],.cycle [1,9,8,7,3,5,2,11],.cycle [1,5,2,11],.cycle [1,5,2,11]]
private theorem forgetSlice413x0 : Span (ForgetGoal 413) 0 16 :=
  checked (ok:=forgetOK 413) (start:=0) forgetSound forgetSlice413x0Data (by decide +kernel)

private def forgetSlice413x16Data : List ForgetWitness := [.low,.cycle [4,5,10,6],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [1,5,2,11],.cycle [1,5,2,11],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [1,5,10,9],.cycle [1,5,10,9],.cycle [4,5,10,6],.cycle [4,5,10,6],.cycle [1,5,2,11],.cycle [1,5,2,11]]
private theorem forgetSlice413x16 : Span (ForgetGoal 413) 16 32 :=
  checked (ok:=forgetOK 413) (start:=16) forgetSound forgetSlice413x16Data (by decide +kernel)

private theorem forgetRow413 : ForgetRow 413 :=
  (splice 16 forgetSlice413x0 forgetSlice413x16)

private def forgetSlice414x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,9,2,7,12,3],.low,.low,.low,.cycle [0,1,8,7,2,9,11,4],.low,.cycle [0,1,6,9,2,7,12,3],.cycle [0,2,7,8,1,6,12,3],.cycle [0,1,6,9,2,7,12,3]]
private theorem forgetSlice414x0 : Span (ForgetGoal 414) 0 16 :=
  checked (ok:=forgetOK 414) (start:=0) forgetSound forgetSlice414x0Data (by decide +kernel)

private def forgetSlice414x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,12,7,8,10,5],.low,.cycle [0,1,6,9,2,7,12,3],.cycle [0,2,7,8,1,6,12,3],.cycle [0,1,6,9,2,7,12,3],.low,.cycle [0,1,6,12,7,8,10,5],.cycle [0,2,7,12,6,9,11,4],.cycle [0,1,6,12,7,8,10,5],.cycle [0,3,12,6,1,8,10,5],.cycle [0,1,6,9,2,7,12,3],.cycle [0,2,7,8,1,6,12,3],.cycle [0,1,6,9,2,7,12,3]]
private theorem forgetSlice414x16 : Span (ForgetGoal 414) 16 32 :=
  checked (ok:=forgetOK 414) (start:=16) forgetSound forgetSlice414x16Data (by decide +kernel)

private theorem forgetRow414 : ForgetRow 414 :=
  (splice 16 forgetSlice414x0 forgetSlice414x16)

private def forgetSlice415x0Data : List ForgetWitness := [.low,.iso 30 [2,0,4,5,3,12,10,9,7,11,1,8,6],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,4,11,9,2,7,12,6],.cycle [1,4,11,9,2,7,12,6],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [1,2,7,8],.cycle [1,2,7,8]]
private theorem forgetSlice415x0 : Span (ForgetGoal 415) 0 16 :=
  checked (ok:=forgetOK 415) (start:=0) forgetSound forgetSlice415x0Data (by decide +kernel)

private def forgetSlice415x16Data : List ForgetWitness := [.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [1,2,7,8],.cycle [1,2,7,8]]
private theorem forgetSlice415x16 : Span (ForgetGoal 415) 16 32 :=
  checked (ok:=forgetOK 415) (start:=16) forgetSound forgetSlice415x16Data (by decide +kernel)

private theorem forgetRow415 : ForgetRow 415 :=
  (splice 16 forgetSlice415x0 forgetSlice415x16)

private def forgetSlice416x0Data : List ForgetWitness := [.low,.iso 30 [1,0,5,4,3,12,11,8,6,10,2,9,7],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,2,7,8],.cycle [1,2,7,8]]
private theorem forgetSlice416x0 : Span (ForgetGoal 416) 0 16 :=
  checked (ok:=forgetOK 416) (start:=0) forgetSound forgetSlice416x0Data (by decide +kernel)

private def forgetSlice416x16Data : List ForgetWitness := [.cycle [1,6,12,7,2,5,10,8],.cycle [1,6,12,7,2,5,10,8],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [1,2,7,8],.cycle [1,2,7,8],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,2,7,8],.cycle [1,2,7,8]]
private theorem forgetSlice416x16 : Span (ForgetGoal 416) 16 32 :=
  checked (ok:=forgetOK 416) (start:=16) forgetSound forgetSlice416x16Data (by decide +kernel)

private theorem forgetRow416 : ForgetRow 416 :=
  (splice 16 forgetSlice416x0 forgetSlice416x16)

private def forgetSlice417x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12,6],.low,.cycle [2,3,12,7],.cycle [1,3,12,6],.cycle [1,3,12,6],.low,.cycle [1,6,12,3,4,11,10,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,3,12,6],.cycle [1,3,12,6]]
private theorem forgetSlice417x0 : Span (ForgetGoal 417) 0 16 :=
  checked (ok:=forgetOK 417) (start:=0) forgetSound forgetSlice417x0Data (by decide +kernel)

private def forgetSlice417x16Data : List ForgetWitness := [.low,.cycle [2,7,12,3,5,10,11,9],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [1,6,12,3,4,11,10,8],.cycle [1,6,12,3,4,11,10,8],.cycle [1,3,12,6],.cycle [1,3,12,6],.cycle [2,3,12,7],.cycle [2,3,12,7],.cycle [1,3,12,6],.cycle [1,3,12,6]]
private theorem forgetSlice417x16 : Span (ForgetGoal 417) 16 32 :=
  checked (ok:=forgetOK 417) (start:=16) forgetSound forgetSlice417x16Data (by decide +kernel)

private theorem forgetRow417 : ForgetRow 417 :=
  (splice 16 forgetSlice417x0 forgetSlice417x16)

private def forgetSlice418x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,11,9,2,7,12,6],.low,.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9],.low,.cycle [1,6,12,3,4,11,10,8],.cycle [1,4,3,12,7,2,9,6],.cycle [1,4,3,12,7,2,9,6],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9]]
private theorem forgetSlice418x0 : Span (ForgetGoal 418) 0 16 :=
  checked (ok:=forgetOK 418) (start:=0) forgetSound forgetSlice418x0Data (by decide +kernel)

private def forgetSlice418x16Data : List ForgetWitness := [.low,.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9],.cycle [2,4,11,9]]
private theorem forgetSlice418x16 : Span (ForgetGoal 418) 16 32 :=
  checked (ok:=forgetOK 418) (start:=16) forgetSound forgetSlice418x16Data (by decide +kernel)

private theorem forgetRow418 : ForgetRow 418 :=
  (splice 16 forgetSlice418x0 forgetSlice418x16)

private def forgetSlice419x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,8],.low,.cycle [1,6,12,7,2,5,10,8],.cycle [1,5,10,8],.cycle [1,5,10,8],.low,.cycle [2,7,12,3,5,10,11,9],.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [1,6,12,3,5,2,7,8],.cycle [1,6,12,3,5,2,7,8],.cycle [1,5,10,8],.cycle [1,5,10,8]]
private theorem forgetSlice419x0 : Span (ForgetGoal 419) 0 16 :=
  checked (ok:=forgetOK 419) (start:=0) forgetSound forgetSlice419x0Data (by decide +kernel)

private def forgetSlice419x16Data : List ForgetWitness := [.low,.cycle [4,5,10,11],.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [1,5,10,8],.cycle [1,5,10,8],.cycle [4,5,10,11],.cycle [4,5,10,11],.cycle [1,5,10,8],.cycle [1,5,10,8]]
private theorem forgetSlice419x16 : Span (ForgetGoal 419) 16 32 :=
  checked (ok:=forgetOK 419) (start:=16) forgetSound forgetSlice419x16Data (by decide +kernel)

private theorem forgetRow419 : ForgetRow 419 :=
  (splice 16 forgetSlice419x0 forgetSlice419x16)

private def forgetSlice420x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,7,8,12,9,6,3],.low,.low,.low,.cycle [0,2,7,11,10,12,8,4],.low,.cycle [0,3,6,11,10,12,8,4],.cycle [0,2,7,8,12,9,6,3],.cycle [0,2,7,8,12,9,6,3]]
private theorem forgetSlice420x0 : Span (ForgetGoal 420) 0 16 :=
  checked (ok:=forgetOK 420) (start:=0) forgetSound forgetSlice420x0Data (by decide +kernel)

private def forgetSlice420x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,7,11,10,12,9,5],.low,.cycle [0,3,6,11,10,12,9,5],.cycle [0,2,7,8,12,9,6,3],.cycle [0,2,7,8,12,9,6,3],.low,.cycle [0,4,8,7,11,6,9,5],.cycle [0,2,7,11,10,12,8,4],.cycle [0,2,7,11,10,12,8,4],.cycle [0,3,6,11,10,12,8,4],.cycle [0,3,6,11,10,12,8,4],.cycle [0,2,7,8,12,9,6,3],.cycle [0,2,7,8,12,9,6,3]]
private theorem forgetSlice420x16 : Span (ForgetGoal 420) 16 32 :=
  checked (ok:=forgetOK 420) (start:=16) forgetSound forgetSlice420x16Data (by decide +kernel)

private theorem forgetRow420 : ForgetRow 420 :=
  (splice 16 forgetSlice420x0 forgetSlice420x16)

private def forgetSlice421x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7,11,6,9,12,10],.low,.cycle [1,3,6,11,7,8,12,10],.cycle [1,2,7,8,12,9,6,3],.cycle [1,2,7,8,12,9,6,3],.low,.cycle [1,4,8,12,9,6,11,10],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,2,7,8,12,9,6,3],.cycle [1,2,7,8,12,9,6,3]]
private theorem forgetSlice421x0 : Span (ForgetGoal 421) 0 16 :=
  checked (ok:=forgetOK 421) (start:=0) forgetSound forgetSlice421x0Data (by decide +kernel)

private def forgetSlice421x16Data : List ForgetWitness := [.low,.cycle [1,5,9,12,8,7,11,10],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,2,7,8,12,9,6,3],.cycle [1,2,7,8,12,9,6,3],.cycle [1,4,8,7,11,6,9,5],.cycle [1,4,8,7,11,6,9,5],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [1,2,7,8,12,9,6,3],.cycle [1,2,7,8,12,9,6,3]]
private theorem forgetSlice421x16 : Span (ForgetGoal 421) 16 32 :=
  checked (ok:=forgetOK 421) (start:=16) forgetSound forgetSlice421x16Data (by decide +kernel)

private theorem forgetRow421 : ForgetRow 421 :=
  (splice 16 forgetSlice421x0 forgetSlice421x16)

private def forgetSlice422x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7,11,6,9,12,10],.low,.cycle [2,3,6,9,12,10,11,7],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.low,.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7]]
private theorem forgetSlice422x0 : Span (ForgetGoal 422) 0 16 :=
  checked (ok:=forgetOK 422) (start:=0) forgetSound forgetSlice422x0Data (by decide +kernel)

private def forgetSlice422x16Data : List ForgetWitness := [.low,.iso 29 [5,0,1,4,3,8,10,6,9,2,7,11,12],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.cycle [2,3,6,9,12,10,11,7],.cycle [2,3,6,9,12,10,11,7],.cycle [1,2,7,11,6,9,12,10],.cycle [1,2,7,11,6,9,12,10],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7]]
private theorem forgetSlice422x16 : Span (ForgetGoal 422) 16 32 :=
  checked (ok:=forgetOK 422) (start:=16) forgetSound forgetSlice422x16Data (by decide +kernel)

private theorem forgetRow422 : ForgetRow 422 :=
  (splice 16 forgetSlice422x0 forgetSlice422x16)

private def forgetSlice423x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6,11,7,8,12,10],.low,.cycle [2,3,6,9,12,10,11,7],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10],.low,.iso 29 [4,0,1,5,2,9,10,7,8,3,6,11,12],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10],.cycle [2,3,4,8,12,10,11,7],.cycle [2,3,4,8,12,10,11,7],.cycle [1,3,6,11,7,8,12,10],.cycle [1,3,6,11,7,8,12,10]]
private theorem forgetSlice423x0 : Span (ForgetGoal 423) 0 16 :=
  checked (ok:=forgetOK 423) (start:=0) forgetSound forgetSlice423x0Data (by decide +kernel)

private def forgetSlice423x16Data : List ForgetWitness := [.low,.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6]]
private theorem forgetSlice423x16 : Span (ForgetGoal 423) 16 32 :=
  checked (ok:=forgetOK 423) (start:=16) forgetSound forgetSlice423x16Data (by decide +kernel)

private theorem forgetRow423 : ForgetRow 423 :=
  (splice 16 forgetSlice423x0 forgetSlice423x16)

private def forgetSlice424x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,12,9,6,11,10],.low,.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.low,.iso 29 [3,0,1,2,5,7,10,9,6,4,8,12,11],.cycle [1,4,8,12,9,6,11,10],.cycle [1,4,8,12,9,6,11,10],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7]]
private theorem forgetSlice424x0 : Span (ForgetGoal 424) 0 16 :=
  checked (ok:=forgetOK 424) (start:=0) forgetSound forgetSlice424x0Data (by decide +kernel)

private def forgetSlice424x16Data : List ForgetWitness := [.low,.cycle [4,5,9,6,11,10,12,8],.cycle [1,4,8,12,9,6,11,10],.cycle [1,4,8,12,9,6,11,10],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [3,4,5,9,12,10,11,6],.cycle [3,4,5,9,12,10,11,6],.cycle [1,4,8,12,9,6,11,10],.cycle [1,4,8,12,9,6,11,10],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7],.cycle [2,4,8,7]]
private theorem forgetSlice424x16 : Span (ForgetGoal 424) 16 32 :=
  checked (ok:=forgetOK 424) (start:=16) forgetSound forgetSlice424x16Data (by decide +kernel)

private theorem forgetRow424 : ForgetRow 424 :=
  (splice 16 forgetSlice424x0 forgetSlice424x16)

private def forgetSlice425x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,12,8,7,11,10],.low,.iso 29 [2,0,1,3,4,6,10,8,7,5,9,12,11],.cycle [1,5,9,12,8,7,11,10],.cycle [1,5,9,12,8,7,11,10],.low,.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6]]
private theorem forgetSlice425x0 : Span (ForgetGoal 425) 0 16 :=
  checked (ok:=forgetOK 425) (start:=0) forgetSound forgetSlice425x0Data (by decide +kernel)

private def forgetSlice425x16Data : List ForgetWitness := [.low,.cycle [4,5,9,6,11,10,12,8],.cycle [1,5,9,12,8,7,11,10],.cycle [1,5,9,12,8,7,11,10],.cycle [2,5,4,8,12,10,11,7],.cycle [2,5,4,8,12,10,11,7],.cycle [1,5,9,12,8,7,11,10],.cycle [1,5,9,12,8,7,11,10],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6],.cycle [3,5,9,6]]
private theorem forgetSlice425x16 : Span (ForgetGoal 425) 16 32 :=
  checked (ok:=forgetOK 425) (start:=16) forgetSound forgetSlice425x16Data (by decide +kernel)

private theorem forgetRow425 : ForgetRow 425 :=
  (splice 16 forgetSlice425x0 forgetSlice425x16)

private def forgetSlice426x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,2,6,9],.cycle [0,1,12],.cycle [0,3,7,6,2,8,13,9],.cycle [0,1,12],.cycle [0,2,6,9],.cycle [0,1,12],.cycle [0,4,11,3,7,10,1,12],.cycle [0,1,12],.cycle [0,2,6,9],.cycle [0,1,12],.cycle [0,3,11,4],.cycle [0,1,12],.cycle [0,2,6,9],.cycle [0,1,12]]
private theorem forgetSlice426x0 : Span (ForgetGoal 426) 0 16 :=
  checked (ok:=forgetOK 426) (start:=0) forgetSound forgetSlice426x0Data (by decide +kernel)

private def forgetSlice426x16Data : List ForgetWitness := [.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12],.cycle [0,5,12],.cycle [0,1,12]]
private theorem forgetSlice426x16 : Span (ForgetGoal 426) 16 32 :=
  checked (ok:=forgetOK 426) (start:=16) forgetSound forgetSlice426x16Data (by decide +kernel)

private theorem forgetRow426 : ForgetRow 426 :=
  (splice 16 forgetSlice426x0 forgetSlice426x16)

private def forgetSlice427x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [1,2,8,13,9,6,7,10],.cycle [0,1,12],.cycle [1,3,7,10],.cycle [0,1,12],.cycle [1,3,7,10],.cycle [0,1,12],.cycle [0,9,13,8,11,4,1,12],.cycle [0,1,12],.cycle [0,9,13,8,11,4,1,12],.cycle [0,1,12],.cycle [1,3,7,10],.cycle [0,1,12],.cycle [1,3,7,10],.cycle [0,1,12]]
private theorem forgetSlice427x0 : Span (ForgetGoal 427) 0 16 :=
  checked (ok:=forgetOK 427) (start:=0) forgetSound forgetSlice427x0Data (by decide +kernel)

private def forgetSlice427x16Data : List ForgetWitness := [.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12],.cycle [1,5,12],.cycle [0,1,12]]
private theorem forgetSlice427x16 : Span (ForgetGoal 427) 16 32 :=
  checked (ok:=forgetOK 427) (start:=16) forgetSound forgetSlice427x16Data (by decide +kernel)

private theorem forgetRow427 : ForgetRow 427 :=
  (splice 16 forgetSlice427x0 forgetSlice427x16)

private def forgetSlice428x0Data : List ForgetWitness := [.low,.cycle [0,2,6,9],.cycle [1,2,8,13,9,6,7,10],.cycle [0,2,1,12],.cycle [2,3,7,6],.cycle [0,2,6,9],.cycle [2,3,7,6],.cycle [0,2,1,12],.cycle [2,4,11,8],.cycle [0,2,6,9],.cycle [2,4,11,8],.cycle [0,2,1,12],.cycle [2,3,7,6],.cycle [0,2,6,9],.cycle [2,3,7,6],.cycle [0,2,1,12]]
private theorem forgetSlice428x0 : Span (ForgetGoal 428) 0 16 :=
  checked (ok:=forgetOK 428) (start:=0) forgetSound forgetSlice428x0Data (by decide +kernel)

private def forgetSlice428x16Data : List ForgetWitness := [.cycle [1,10,13,9,6,2,5,12],.cycle [0,2,5,12],.cycle [1,2,5,12],.cycle [0,2,1,12],.cycle [2,3,7,6],.cycle [0,2,5,12],.cycle [1,2,5,12],.cycle [0,2,1,12],.cycle [2,4,11,8],.cycle [0,2,5,12],.cycle [1,2,5,12],.cycle [0,2,1,12],.cycle [2,3,7,6],.cycle [0,2,5,12],.cycle [1,2,5,12],.cycle [0,2,1,12]]
private theorem forgetSlice428x16 : Span (ForgetGoal 428) 16 32 :=
  checked (ok:=forgetOK 428) (start:=16) forgetSound forgetSlice428x16Data (by decide +kernel)

private theorem forgetRow428 : ForgetRow 428 :=
  (splice 16 forgetSlice428x0 forgetSlice428x16)

private def forgetSlice429x0Data : List ForgetWitness := [.low,.cycle [0,3,7,6,2,8,13,9],.cycle [1,3,7,10],.cycle [0,3,1,12],.cycle [2,3,7,6],.cycle [2,3,7,6],.cycle [1,3,7,10],.cycle [0,3,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice429x0 : Span (ForgetGoal 429) 0 16 :=
  checked (ok:=forgetOK 429) (start:=0) forgetSound forgetSlice429x0Data (by decide +kernel)

private def forgetSlice429x16Data : List ForgetWitness := [.cycle [0,9,13,8,11,3,5,12],.cycle [0,3,5,12],.cycle [1,3,5,12],.cycle [0,3,1,12],.cycle [2,3,7,6],.cycle [0,3,5,12],.cycle [1,3,5,12],.cycle [0,3,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice429x16 : Span (ForgetGoal 429) 16 32 :=
  checked (ok:=forgetOK 429) (start:=16) forgetSound forgetSlice429x16Data (by decide +kernel)

private theorem forgetRow429 : ForgetRow 429 :=
  (splice 16 forgetSlice429x0 forgetSlice429x16)

private def forgetSlice430x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,12],.low,.cycle [2,4,11,8],.cycle [2,4,11,8],.cycle [0,4,1,12],.low,.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice430x0 : Span (ForgetGoal 430) 0 16 :=
  checked (ok:=forgetOK 430) (start:=0) forgetSound forgetSlice430x0Data (by decide +kernel)

private def forgetSlice430x16Data : List ForgetWitness := [.low,.cycle [0,4,5,12],.cycle [1,4,5,12],.cycle [0,4,1,12],.cycle [2,4,11,8],.cycle [0,4,5,12],.cycle [1,4,5,12],.cycle [0,4,1,12],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11],.cycle [3,4,11]]
private theorem forgetSlice430x16 : Span (ForgetGoal 430) 16 32 :=
  checked (ok:=forgetOK 430) (start:=16) forgetSound forgetSlice430x16Data (by decide +kernel)

private theorem forgetRow430 : ForgetRow 430 :=
  (splice 16 forgetSlice430x0 forgetSlice430x16)

private def forgetSlice431x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [0,9,13,8,11,3,5,12],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice431x0 : Span (ForgetGoal 431) 0 16 :=
  checked (ok:=forgetOK 431) (start:=0) forgetSound forgetSlice431x0Data (by decide +kernel)

private def forgetSlice431x16Data : List ForgetWitness := [.low,.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [0,9,13,8,11,4,5,12],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [3,5,4,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12],.cycle [3,5,4,11],.cycle [0,5,12],.cycle [1,5,12],.cycle [0,5,12]]
private theorem forgetSlice431x16 : Span (ForgetGoal 431) 16 32 :=
  checked (ok:=forgetOK 431) (start:=16) forgetSound forgetSlice431x16Data (by decide +kernel)

private theorem forgetRow431 : ForgetRow 431 :=
  (splice 16 forgetSlice431x0 forgetSlice431x16)

theorem forgetGroup384 : Span ForgetRow 384 432 :=
  (splice 408 (splice 396 (splice 390 (splice 387 (splice 385 (rowUnit 384 forgetRow384) (splice 386 (rowUnit 385 forgetRow385) (rowUnit 386 forgetRow386))) (splice 388 (rowUnit 387 forgetRow387) (splice 389 (rowUnit 388 forgetRow388) (rowUnit 389 forgetRow389)))) (splice 393 (splice 391 (rowUnit 390 forgetRow390) (splice 392 (rowUnit 391 forgetRow391) (rowUnit 392 forgetRow392))) (splice 394 (rowUnit 393 forgetRow393) (splice 395 (rowUnit 394 forgetRow394) (rowUnit 395 forgetRow395))))) (splice 402 (splice 399 (splice 397 (rowUnit 396 forgetRow396) (splice 398 (rowUnit 397 forgetRow397) (rowUnit 398 forgetRow398))) (splice 400 (rowUnit 399 forgetRow399) (splice 401 (rowUnit 400 forgetRow400) (rowUnit 401 forgetRow401)))) (splice 405 (splice 403 (rowUnit 402 forgetRow402) (splice 404 (rowUnit 403 forgetRow403) (rowUnit 404 forgetRow404))) (splice 406 (rowUnit 405 forgetRow405) (splice 407 (rowUnit 406 forgetRow406) (rowUnit 407 forgetRow407)))))) (splice 420 (splice 414 (splice 411 (splice 409 (rowUnit 408 forgetRow408) (splice 410 (rowUnit 409 forgetRow409) (rowUnit 410 forgetRow410))) (splice 412 (rowUnit 411 forgetRow411) (splice 413 (rowUnit 412 forgetRow412) (rowUnit 413 forgetRow413)))) (splice 417 (splice 415 (rowUnit 414 forgetRow414) (splice 416 (rowUnit 415 forgetRow415) (rowUnit 416 forgetRow416))) (splice 418 (rowUnit 417 forgetRow417) (splice 419 (rowUnit 418 forgetRow418) (rowUnit 419 forgetRow419))))) (splice 426 (splice 423 (splice 421 (rowUnit 420 forgetRow420) (splice 422 (rowUnit 421 forgetRow421) (rowUnit 422 forgetRow422))) (splice 424 (rowUnit 423 forgetRow423) (splice 425 (rowUnit 424 forgetRow424) (rowUnit 425 forgetRow425)))) (splice 429 (splice 427 (rowUnit 426 forgetRow426) (splice 428 (rowUnit 427 forgetRow427) (rowUnit 428 forgetRow428))) (splice 430 (rowUnit 429 forgetRow429) (splice 431 (rowUnit 430 forgetRow430) (rowUnit 431 forgetRow431)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
