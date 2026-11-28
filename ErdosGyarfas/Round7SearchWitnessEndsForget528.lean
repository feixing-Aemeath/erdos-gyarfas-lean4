import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice528x0Data : List ForgetWitness := [.low,.cycle [0,1,7,14,11,10,13,9],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,3,12,1,7,13,10,11],.cycle [0,1,12,3],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,4,6,8,9,13,10,11],.cycle [0,1,7,13,9,8,6,4],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,3,12,1,7,13,10,11],.cycle [0,1,12,3],.cycle [0,2,10,11],.cycle [0,1,12,2]]
private theorem forgetSlice528x0 : Span (ForgetGoal 528) 0 16 :=
  checked (ok:=forgetOK 528) (start:=0) forgetSound forgetSlice528x0Data (by decide +kernel)

private def forgetSlice528x16Data : List ForgetWitness := [.cycle [0,5,8,9],.cycle [0,5,8,9],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,1,12,3],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,5,8,9],.cycle [0,2,10,11],.cycle [0,1,12,2],.cycle [0,5,8,9],.cycle [0,1,12,3],.cycle [0,2,10,11],.cycle [0,1,12,2]]
private theorem forgetSlice528x16 : Span (ForgetGoal 528) 16 32 :=
  checked (ok:=forgetOK 528) (start:=16) forgetSound forgetSlice528x16Data (by decide +kernel)

private theorem forgetRow528 : ForgetRow 528 :=
  (splice 16 forgetSlice528x0 forgetSlice528x16)

private def forgetSlice529x0Data : List ForgetWitness := [.low,.cycle [0,1,7,14,11,10,13,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,6,14,11,10,2,12],.cycle [0,1,4,6,14,7,13,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice529x0 : Span (ForgetGoal 529) 0 16 :=
  checked (ok:=forgetOK 529) (start:=0) forgetSound forgetSlice529x0Data (by decide +kernel)

private def forgetSlice529x16Data : List ForgetWitness := [.cycle [0,9,8,5,1,7,14,11],.cycle [0,1,5,8,9,13,10,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,8,5,1,7,14,11],.cycle [0,1,4,6,14,7,13,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice529x16 : Span (ForgetGoal 529) 16 32 :=
  checked (ok:=forgetOK 529) (start:=16) forgetSound forgetSlice529x16Data (by decide +kernel)

private theorem forgetRow529 : ForgetRow 529 :=
  (splice 16 forgetSlice529x0 forgetSlice529x16)

private def forgetSlice530x0Data : List ForgetWitness := [.low,.cycle [0,2,10,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,8,6,4,2,10,11],.cycle [0,2,10,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice530x0 : Span (ForgetGoal 530) 0 16 :=
  checked (ok:=forgetOK 530) (start:=0) forgetSound forgetSlice530x0Data (by decide +kernel)

private def forgetSlice530x16Data : List ForgetWitness := [.cycle [1,7,13,9,8,5,2,12],.cycle [0,2,10,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,9,8,6,4,2,10,11],.cycle [0,2,10,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice530x16 : Span (ForgetGoal 530) 16 32 :=
  checked (ok:=forgetOK 530) (start:=16) forgetSound forgetSlice530x16Data (by decide +kernel)

private theorem forgetRow530 : ForgetRow 530 :=
  (splice 16 forgetSlice530x0 forgetSlice530x16)

private def forgetSlice531x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12],.low,.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.low,.cycle [0,3,4,6,14,7,13,9],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice531x0 : Span (ForgetGoal 531) 0 16 :=
  checked (ok:=forgetOK 531) (start:=0) forgetSound forgetSlice531x0Data (by decide +kernel)

private def forgetSlice531x16Data : List ForgetWitness := [.low,.cycle [0,3,5,8,9,13,10,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,7,13,9,8,5,3,12],.cycle [0,3,4,6,14,7,13,9],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice531x16 : Span (ForgetGoal 531) 16 32 :=
  checked (ok:=forgetOK 531) (start:=16) forgetSound forgetSlice531x16Data (by decide +kernel)

private theorem forgetRow531 : ForgetRow 531 :=
  (splice 16 forgetSlice531x0 forgetSlice531x16)

private def forgetSlice532x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7,14,6,8,9],.low,.cycle [0,4,2,10,13,7,14,11],.cycle [1,4,2,12],.cycle [1,4,2,12],.low,.cycle [0,4,3,12,1,7,13,9],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice532x0 : Span (ForgetGoal 532) 0 16 :=
  checked (ok:=forgetOK 532) (start:=0) forgetSound forgetSlice532x0Data (by decide +kernel)

private def forgetSlice532x16Data : List ForgetWitness := [.low,.cycle [4,5,8,6],.cycle [4,5,8,6],.cycle [4,5,8,6],.cycle [4,5,8,6],.cycle [4,5,8,6],.cycle [1,4,2,12],.cycle [1,4,2,12],.cycle [4,5,8,6],.cycle [4,5,8,6],.cycle [1,4,3,12],.cycle [1,4,3,12],.cycle [2,4,3,12],.cycle [2,4,3,12],.cycle [1,4,2,12],.cycle [1,4,2,12]]
private theorem forgetSlice532x16 : Span (ForgetGoal 532) 16 32 :=
  checked (ok:=forgetOK 532) (start:=16) forgetSound forgetSlice532x16Data (by decide +kernel)

private theorem forgetRow532 : ForgetRow 532 :=
  (splice 16 forgetSlice532x0 forgetSlice532x16)

private def forgetSlice533x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,8,9],.low,.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9],.low,.cycle [0,5,8,9],.cycle [1,5,3,12],.cycle [0,5,8,9],.cycle [2,5,3,12],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9]]
private theorem forgetSlice533x0 : Span (ForgetGoal 533) 0 16 :=
  checked (ok:=forgetOK 533) (start:=0) forgetSound forgetSlice533x0Data (by decide +kernel)

private def forgetSlice533x16Data : List ForgetWitness := [.low,.cycle [0,5,8,9],.cycle [4,5,8,6],.cycle [0,5,8,9],.cycle [4,5,8,6],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9],.cycle [4,5,8,6],.cycle [0,5,8,9],.cycle [1,5,3,12],.cycle [0,5,8,9],.cycle [2,5,3,12],.cycle [0,5,8,9],.cycle [1,5,2,12],.cycle [0,5,8,9]]
private theorem forgetSlice533x16 : Span (ForgetGoal 533) 16 32 :=
  checked (ok:=forgetOK 533) (start:=16) forgetSound forgetSlice533x16Data (by decide +kernel)

private theorem forgetRow533 : ForgetRow 533 :=
  (splice 16 forgetSlice533x0 forgetSlice533x16)

private def forgetSlice534x0Data : List ForgetWitness := [.low,.cycle [0,1,9,13,10,7,14,11],.cycle [0,2,8,14,11,6,13,10],.cycle [0,1,12,2],.cycle [0,3,12,1,9,8,14,11],.cycle [0,1,12,3],.cycle [0,2,12,3],.cycle [0,1,12,2],.cycle [0,4,6,11],.cycle [0,4,6,11],.cycle [0,4,6,11],.cycle [0,1,12,2],.cycle [0,4,6,11],.cycle [0,1,12,3],.cycle [0,2,12,3],.cycle [0,1,12,2]]
private theorem forgetSlice534x0 : Span (ForgetGoal 534) 0 16 :=
  checked (ok:=forgetOK 534) (start:=0) forgetSound forgetSlice534x0Data (by decide +kernel)

private def forgetSlice534x16Data : List ForgetWitness := [.cycle [0,5,7,10],.cycle [0,5,7,10],.cycle [0,5,7,10],.cycle [0,1,12,2],.cycle [0,5,7,10],.cycle [0,1,12,3],.cycle [0,2,12,3],.cycle [0,1,12,2],.cycle [0,4,6,11],.cycle [0,4,6,11],.cycle [0,4,6,11],.cycle [0,1,12,2],.cycle [0,4,6,11],.cycle [0,1,12,3],.cycle [0,2,12,3],.cycle [0,1,12,2]]
private theorem forgetSlice534x16 : Span (ForgetGoal 534) 16 32 :=
  checked (ok:=forgetOK 534) (start:=16) forgetSound forgetSlice534x16Data (by decide +kernel)

private theorem forgetRow534 : ForgetRow 534 :=
  (splice 16 forgetSlice534x0 forgetSlice534x16)

private def forgetSlice535x0Data : List ForgetWitness := [.low,.cycle [0,1,9,13,10,7,14,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,13,9,1,4,6,11],.cycle [0,1,4,6,11,14,7,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice535x0 : Span (ForgetGoal 535) 0 16 :=
  checked (ok:=forgetOK 535) (start:=0) forgetSound forgetSlice535x0Data (by decide +kernel)

private def forgetSlice535x16Data : List ForgetWitness := [.cycle [1,5,7,14,11,6,13,9],.cycle [0,1,5,7,10,13,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,7,5,1,4,6,11],.cycle [0,1,4,6,11,14,7,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice535x16 : Span (ForgetGoal 535) 16 32 :=
  checked (ok:=forgetOK 535) (start:=16) forgetSound forgetSlice535x16Data (by decide +kernel)

private theorem forgetRow535 : ForgetRow 535 :=
  (splice 16 forgetSlice535x0 forgetSlice535x16)

private def forgetSlice536x0Data : List ForgetWitness := [.low,.cycle [0,2,8,14,11,6,13,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,4,6,13,10,7,14,8],.cycle [0,2,4,6,11,14,7,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice536x0 : Span (ForgetGoal 536) 0 16 :=
  checked (ok:=forgetOK 536) (start:=0) forgetSound forgetSlice536x0Data (by decide +kernel)

private def forgetSlice536x16Data : List ForgetWitness := [.cycle [0,10,7,5,2,8,14,11],.cycle [0,2,5,7,10,13,6,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12],.cycle [0,10,7,5,2,4,6,11],.cycle [0,2,4,6,11,14,7,10],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice536x16 : Span (ForgetGoal 536) 16 32 :=
  checked (ok:=forgetOK 536) (start:=16) forgetSound forgetSlice536x16Data (by decide +kernel)

private theorem forgetRow536 : ForgetRow 536 :=
  (splice 16 forgetSlice536x0 forgetSlice536x16)

private def forgetSlice537x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,12],.low,.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.low,.cycle [0,3,4,6,11,14,7,10],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice537x0 : Span (ForgetGoal 537) 0 16 :=
  checked (ok:=forgetOK 537) (start:=0) forgetSound forgetSlice537x0Data (by decide +kernel)

private def forgetSlice537x16Data : List ForgetWitness := [.low,.cycle [0,3,5,7,10,13,6,11],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12],.cycle [0,10,7,5,3,4,6,11],.cycle [0,3,4,6,11,14,7,10],.cycle [1,3,12],.cycle [1,3,12],.cycle [2,3,12],.cycle [2,3,12],.cycle [1,3,12],.cycle [1,3,12]]
private theorem forgetSlice537x16 : Span (ForgetGoal 537) 16 32 :=
  checked (ok:=forgetOK 537) (start:=16) forgetSound forgetSlice537x16Data (by decide +kernel)

private theorem forgetRow537 : ForgetRow 537 :=
  (splice 16 forgetSlice537x0 forgetSlice537x16)

private def forgetSlice538x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,6,11],.low,.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11],.low,.cycle [0,4,6,11],.cycle [1,4,3,12],.cycle [0,4,6,11],.cycle [2,4,3,12],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11]]
private theorem forgetSlice538x0 : Span (ForgetGoal 538) 0 16 :=
  checked (ok:=forgetOK 538) (start:=0) forgetSound forgetSlice538x0Data (by decide +kernel)

private def forgetSlice538x16Data : List ForgetWitness := [.low,.cycle [0,4,6,11],.cycle [0,10,13,9,1,4,6,11],.cycle [0,4,6,11],.cycle [2,4,5,7,10,13,9,8],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11],.cycle [2,8,9,13,6,4,3,12],.cycle [0,4,6,11],.cycle [1,4,3,12],.cycle [0,4,6,11],.cycle [2,4,3,12],.cycle [0,4,6,11],.cycle [1,4,2,12],.cycle [0,4,6,11]]
private theorem forgetSlice538x16 : Span (ForgetGoal 538) 16 32 :=
  checked (ok:=forgetOK 538) (start:=16) forgetSound forgetSlice538x16Data (by decide +kernel)

private theorem forgetRow538 : ForgetRow 538 :=
  (splice 16 forgetSlice538x0 forgetSlice538x16)

private def forgetSlice539x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [1,5,3,12],.cycle [0,5,7,10],.cycle [2,5,3,12],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10]]
private theorem forgetSlice539x0 : Span (ForgetGoal 539) 0 16 :=
  checked (ok:=forgetOK 539) (start:=0) forgetSound forgetSlice539x0Data (by decide +kernel)

private def forgetSlice539x16Data : List ForgetWitness := [.low,.cycle [0,5,7,10],.cycle [1,5,4,6,11,14,8,9],.cycle [0,5,7,10],.cycle [0,10,7,5,2,8,14,11],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10],.cycle [1,9,8,14,7,5,3,12],.cycle [0,5,7,10],.cycle [1,5,3,12],.cycle [0,5,7,10],.cycle [2,5,3,12],.cycle [0,5,7,10],.cycle [1,5,2,12],.cycle [0,5,7,10]]
private theorem forgetSlice539x16 : Span (ForgetGoal 539) 16 32 :=
  checked (ok:=forgetOK 539) (start:=16) forgetSound forgetSlice539x16Data (by decide +kernel)

private theorem forgetRow539 : ForgetRow 539 :=
  (splice 16 forgetSlice539x0 forgetSlice539x16)

private def forgetSlice540x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,3,10,7,6,8,1,11],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,4,9,14,11,1,8,6],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,3,10,7,6,8,1,11],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11]]
private theorem forgetSlice540x0 : Span (ForgetGoal 540) 0 16 :=
  checked (ok:=forgetOK 540) (start:=0) forgetSound forgetSlice540x0Data (by decide +kernel)

private def forgetSlice540x16Data : List ForgetWitness := [.cycle [0,5,12,13,4,9,8,6],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,3,12,5],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,4,9,14,10,3,12,5],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11],.cycle [0,3,12,5],.cycle [0,1,11],.cycle [0,2,7,6],.cycle [0,1,11]]
private theorem forgetSlice540x16 : Span (ForgetGoal 540) 16 32 :=
  checked (ok:=forgetOK 540) (start:=16) forgetSound forgetSlice540x16Data (by decide +kernel)

private theorem forgetRow540 : ForgetRow 540 :=
  (splice 16 forgetSlice540x0 forgetSlice540x16)

private def forgetSlice541x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,7,6,8,9,14,11],.cycle [0,1,11],.cycle [0,6,8,1,3,10,14,11],.cycle [0,1,11],.cycle [0,6,8,1,3,10,14,11],.cycle [0,1,11],.cycle [1,4,9,8],.cycle [0,1,11],.cycle [1,2,13,4],.cycle [0,1,11],.cycle [1,4,9,8],.cycle [0,1,11],.cycle [1,2,13,4],.cycle [0,1,11]]
private theorem forgetSlice541x0 : Span (ForgetGoal 541) 0 16 :=
  checked (ok:=forgetOK 541) (start:=0) forgetSound forgetSlice541x0Data (by decide +kernel)

private def forgetSlice541x16Data : List ForgetWitness := [.cycle [1,5,12,3,10,7,6,8],.cycle [0,1,11],.cycle [1,2,7,6,8,9,14,11],.cycle [0,1,11],.cycle [1,3,12,5],.cycle [0,1,11],.cycle [1,3,12,5],.cycle [0,1,11],.cycle [1,4,9,8],.cycle [0,1,11],.cycle [1,2,13,4],.cycle [0,1,11],.cycle [1,3,12,5],.cycle [0,1,11],.cycle [1,2,13,4],.cycle [0,1,11]]
private theorem forgetSlice541x16 : Span (ForgetGoal 541) 16 32 :=
  checked (ok:=forgetOK 541) (start:=16) forgetSound forgetSlice541x16Data (by decide +kernel)

private theorem forgetRow541 : ForgetRow 541 :=
  (splice 16 forgetSlice541x0 forgetSlice541x16)

private def forgetSlice542x0Data : List ForgetWitness := [.low,.cycle [0,2,7,6],.cycle [1,2,7,6,8,9,14,11],.cycle [0,2,1,11],.cycle [2,3,10,7],.cycle [0,2,7,6],.cycle [2,3,10,7],.cycle [0,2,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice542x0 : Span (ForgetGoal 542) 0 16 :=
  checked (ok:=forgetOK 542) (start:=0) forgetSound forgetSlice542x0Data (by decide +kernel)

private def forgetSlice542x16Data : List ForgetWitness := [.cycle [2,5,12,13],.cycle [0,2,7,6],.cycle [2,5,12,13],.cycle [0,2,1,11],.cycle [2,3,10,7],.cycle [0,2,7,6],.cycle [2,3,10,7],.cycle [0,2,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice542x16 : Span (ForgetGoal 542) 16 32 :=
  checked (ok:=forgetOK 542) (start:=16) forgetSound forgetSlice542x16Data (by decide +kernel)

private theorem forgetRow542 : ForgetRow 542 :=
  (splice 16 forgetSlice542x0 forgetSlice542x16)

private def forgetSlice543x0Data : List ForgetWitness := [.low,.cycle [0,3,10,7,6,8,1,11],.cycle [0,6,8,1,3,10,14,11],.cycle [0,3,1,11],.cycle [2,3,10,7],.cycle [2,3,10,7],.cycle [2,3,10,7],.cycle [0,3,1,11],.cycle [3,4,13,12],.cycle [3,4,13,12],.cycle [3,4,13,12],.cycle [0,3,1,11],.cycle [2,3,4,13],.cycle [2,3,4,13],.cycle [2,3,4,13],.cycle [0,3,1,11]]
private theorem forgetSlice543x0 : Span (ForgetGoal 543) 0 16 :=
  checked (ok:=forgetOK 543) (start:=0) forgetSound forgetSlice543x0Data (by decide +kernel)

private def forgetSlice543x16Data : List ForgetWitness := [.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12]]
private theorem forgetSlice543x16 : Span (ForgetGoal 543) 16 32 :=
  checked (ok:=forgetOK 543) (start:=16) forgetSound forgetSlice543x16Data (by decide +kernel)

private theorem forgetRow543 : ForgetRow 543 :=
  (splice 16 forgetSlice543x0 forgetSlice543x16)

private def forgetSlice544x0Data : List ForgetWitness := [.low,.cycle [0,4,9,14,11,1,8,6],.cycle [1,4,9,8],.cycle [0,4,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [3,4,13,12],.cycle [3,4,13,12],.cycle [1,4,9,8],.cycle [0,4,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice544x0 : Span (ForgetGoal 544) 0 16 :=
  checked (ok:=forgetOK 544) (start:=0) forgetSound forgetSlice544x0Data (by decide +kernel)

private def forgetSlice544x16Data : List ForgetWitness := [.cycle [4,5,12,13],.cycle [4,5,12,13],.cycle [1,4,9,8],.cycle [0,4,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [3,4,5,12],.cycle [3,4,5,12],.cycle [1,4,9,8],.cycle [0,4,1,11],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice544x16 : Span (ForgetGoal 544) 16 32 :=
  checked (ok:=forgetOK 544) (start:=16) forgetSound forgetSlice544x16Data (by decide +kernel)

private theorem forgetRow544 : ForgetRow 544 :=
  (splice 16 forgetSlice544x0 forgetSlice544x16)

private def forgetSlice545x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [2,5,12,13],.cycle [2,5,12,13],.cycle [0,5,1,11],.low,.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12]]
private theorem forgetSlice545x0 : Span (ForgetGoal 545) 0 16 :=
  checked (ok:=forgetOK 545) (start:=0) forgetSound forgetSlice545x0Data (by decide +kernel)

private def forgetSlice545x16Data : List ForgetWitness := [.low,.cycle [4,5,12,13],.cycle [4,5,12,13],.cycle [0,5,1,11],.cycle [2,5,4,13],.cycle [2,5,4,13],.cycle [2,5,4,13],.cycle [0,5,1,11],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12],.cycle [3,5,12]]
private theorem forgetSlice545x16 : Span (ForgetGoal 545) 16 32 :=
  checked (ok:=forgetOK 545) (start:=16) forgetSound forgetSlice545x16Data (by decide +kernel)

private theorem forgetRow545 : ForgetRow 545 :=
  (splice 16 forgetSlice545x0 forgetSlice545x16)

private def forgetSlice546x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,14,8,13,10,2],.low,.low,.low,.cycle [0,1,9,14,8,13,10,2],.low,.cycle [0,3,8,13,10,11,6,4],.cycle [0,2,10,13,12,7,6,4],.cycle [0,1,9,14,8,13,10,2]]
private theorem forgetSlice546x0 : Span (ForgetGoal 546) 0 16 :=
  checked (ok:=forgetOK 546) (start:=0) forgetSound forgetSlice546x0Data (by decide +kernel)

private def forgetSlice546x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,14,8,13,10,2],.low,.cycle [0,1,9,14,11,6,7,5],.cycle [0,3,8,14,9,12,7,5],.cycle [0,1,9,14,8,13,10,2],.low,.cycle [0,1,9,14,11,6,7,5],.cycle [0,2,10,13,12,7,6,4],.cycle [0,1,9,14,8,13,10,2],.cycle [0,3,8,13,10,11,6,4],.cycle [0,1,9,14,11,6,7,5],.cycle [0,2,10,13,12,7,6,4],.cycle [0,1,9,14,8,13,10,2]]
private theorem forgetSlice546x16 : Span (ForgetGoal 546) 16 32 :=
  checked (ok:=forgetOK 546) (start:=16) forgetSound forgetSlice546x16Data (by decide +kernel)

private theorem forgetRow546 : ForgetRow 546 :=
  (splice 16 forgetSlice546x0 forgetSlice546x16)

private def forgetSlice547x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,10,11,6,7,12,9],.low,.cycle [1,3,8,13,10,11,14,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.low,.cycle [1,4,6,11,10,13,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,3,8,13,10,11,6,4],.cycle [1,3,8,13,10,11,6,4],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9]]
private theorem forgetSlice547x0 : Span (ForgetGoal 547) 0 16 :=
  checked (ok:=forgetOK 547) (start:=0) forgetSound forgetSlice547x0Data (by decide +kernel)

private def forgetSlice547x16Data : List ForgetWitness := [.low,.cycle [1,5,7,12,13,8,14,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,3,8,13,10,11,14,9],.cycle [1,3,8,13,10,11,14,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,4,6,11,10,13,12,9],.cycle [1,4,6,11,10,13,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [1,3,8,13,10,11,6,4],.cycle [1,3,8,13,10,11,6,4],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9]]
private theorem forgetSlice547x16 : Span (ForgetGoal 547) 16 32 :=
  checked (ok:=forgetOK 547) (start:=16) forgetSound forgetSlice547x16Data (by decide +kernel)

private theorem forgetRow547 : ForgetRow 547 :=
  (splice 16 forgetSlice547x0 forgetSlice547x16)

private def forgetSlice548x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,10,11,6,7,12,9],.low,.cycle [2,3,8,14,9,12,13,10],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.low,.cycle [2,4,6,11,14,8,13,10],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9],.cycle [2,3,8,13,10,11,6,4],.cycle [2,3,8,13,10,11,6,4],.cycle [1,2,10,11,6,7,12,9],.cycle [1,2,10,11,6,7,12,9]]
private theorem forgetSlice548x0 : Span (ForgetGoal 548) 0 16 :=
  checked (ok:=forgetOK 548) (start:=0) forgetSound forgetSlice548x0Data (by decide +kernel)

private def forgetSlice548x16Data : List ForgetWitness := [.low,.cycle [2,5,7,12,9,14,11,10],.cycle [1,2,5,7,6,11,14,9],.cycle [1,2,5,7,6,11,14,9],.cycle [2,3,8,14,9,12,7,5],.cycle [2,3,8,14,9,12,7,5],.cycle [1,2,5,7,6,11,14,9],.cycle [1,2,5,7,6,11,14,9],.cycle [2,4,6,11,14,8,13,10],.cycle [2,4,6,11,14,8,13,10],.cycle [1,2,5,7,6,11,14,9],.cycle [1,2,5,7,6,11,14,9],.cycle [2,3,8,13,10,11,6,4],.cycle [2,3,8,13,10,11,6,4],.cycle [1,2,5,7,6,11,14,9],.cycle [1,2,5,7,6,11,14,9]]
private theorem forgetSlice548x16 : Span (ForgetGoal 548) 16 32 :=
  checked (ok:=forgetOK 548) (start:=16) forgetSound forgetSlice548x16Data (by decide +kernel)

private theorem forgetRow548 : ForgetRow 548 :=
  (splice 16 forgetSlice548x0 forgetSlice548x16)

private def forgetSlice549x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,13,10,11,14,9],.low,.cycle [2,3,8,14,9,12,13,10],.cycle [1,3,2,10,13,8,14,9],.cycle [1,3,2,10,13,8,14,9],.low,.cycle [3,4,6,7,12,9,14,8],.cycle [1,3,8,13,10,11,14,9],.cycle [1,3,8,13,10,11,14,9],.cycle [2,3,4,6,7,12,13,10],.cycle [2,3,4,6,7,12,13,10],.cycle [1,3,2,10,13,8,14,9],.cycle [1,3,2,10,13,8,14,9]]
private theorem forgetSlice549x0 : Span (ForgetGoal 549) 0 16 :=
  checked (ok:=forgetOK 549) (start:=0) forgetSound forgetSlice549x0Data (by decide +kernel)

private def forgetSlice549x16Data : List ForgetWitness := [.low,.cycle [3,5,7,6,11,10,13,8],.cycle [1,3,5,7,6,11,14,9],.cycle [1,3,5,7,6,11,14,9],.cycle [2,3,8,14,9,12,13,10],.cycle [2,3,8,14,9,12,13,10],.cycle [1,3,2,10,13,8,14,9],.cycle [1,3,2,10,13,8,14,9],.cycle [3,4,6,7,12,9,14,8],.cycle [3,4,6,7,12,9,14,8],.cycle [1,3,5,7,6,11,14,9],.cycle [1,3,5,7,6,11,14,9],.cycle [2,3,4,6,7,12,13,10],.cycle [2,3,4,6,7,12,13,10],.cycle [1,3,2,10,13,8,14,9],.cycle [1,3,2,10,13,8,14,9]]
private theorem forgetSlice549x16 : Span (ForgetGoal 549) 16 32 :=
  checked (ok:=forgetOK 549) (start:=16) forgetSound forgetSlice549x16Data (by decide +kernel)

private theorem forgetRow549 : ForgetRow 549 :=
  (splice 16 forgetSlice549x0 forgetSlice549x16)

private def forgetSlice550x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,6,11,10,13,12,9],.low,.cycle [2,4,6,11,14,8,13,10],.cycle [1,4,2,10,13,8,14,9],.cycle [1,4,2,10,13,8,14,9],.low,.cycle [3,4,6,7,12,9,14,8],.cycle [1,4,6,11,10,13,12,9],.cycle [1,4,6,11,10,13,12,9],.cycle [2,4,6,11,14,8,13,10],.cycle [2,4,6,11,14,8,13,10],.cycle [1,4,2,10,13,8,14,9],.cycle [1,4,2,10,13,8,14,9]]
private theorem forgetSlice550x0 : Span (ForgetGoal 550) 0 16 :=
  checked (ok:=forgetOK 550) (start:=0) forgetSound forgetSlice550x0Data (by decide +kernel)

private def forgetSlice550x16Data : List ForgetWitness := [.low,.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6]]
private theorem forgetSlice550x16 : Span (ForgetGoal 550) 16 32 :=
  checked (ok:=forgetOK 550) (start:=16) forgetSound forgetSlice550x16Data (by decide +kernel)

private theorem forgetRow550 : ForgetRow 550 :=
  (splice 16 forgetSlice550x0 forgetSlice550x16)

private def forgetSlice551x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7,12,13,8,14,9],.low,.cycle [2,5,7,12,9,14,11,10],.cycle [1,5,2,10,13,8,14,9],.cycle [1,5,2,10,13,8,14,9],.low,.cycle [3,5,7,6,11,10,13,8],.cycle [1,5,7,12,13,8,14,9],.cycle [1,5,7,12,13,8,14,9],.cycle [2,5,7,12,9,14,11,10],.cycle [2,5,7,12,9,14,11,10],.cycle [1,5,2,10,13,8,14,9],.cycle [1,5,2,10,13,8,14,9]]
private theorem forgetSlice551x0 : Span (ForgetGoal 551) 0 16 :=
  checked (ok:=forgetOK 551) (start:=0) forgetSound forgetSlice551x0Data (by decide +kernel)

private def forgetSlice551x16Data : List ForgetWitness := [.low,.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6]]
private theorem forgetSlice551x16 : Span (ForgetGoal 551) 16 32 :=
  checked (ok:=forgetOK 551) (start:=16) forgetSound forgetSlice551x16Data (by decide +kernel)

private theorem forgetRow551 : ForgetRow 551 :=
  (splice 16 forgetSlice551x0 forgetSlice551x16)

private def forgetSlice552x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,8,13,10,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice552x0 : Span (ForgetGoal 552) 0 16 :=
  checked (ok:=forgetOK 552) (start:=0) forgetSound forgetSlice552x0Data (by decide +kernel)

private def forgetSlice552x16Data : List ForgetWitness := [.cycle [0,5,7,12,14,8,13,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,8,13,10,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice552x16 : Span (ForgetGoal 552) 16 32 :=
  checked (ok:=forgetOK 552) (start:=16) forgetSound forgetSlice552x16Data (by decide +kernel)

private theorem forgetRow552 : ForgetRow 552 :=
  (splice 16 forgetSlice552x0 forgetSlice552x16)

private def forgetSlice553x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,13,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,4,8,13,15,7,12,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,13,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice553x0 : Span (ForgetGoal 553) 0 16 :=
  checked (ok:=forgetOK 553) (start:=0) forgetSound forgetSlice553x0Data (by decide +kernel)

private def forgetSlice553x16Data : List ForgetWitness := [.cycle [0,10,9,12,7,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,9,12,7,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,9,12,7,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,9,12,7,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice553x16 : Span (ForgetGoal 553) 16 32 :=
  checked (ok:=forgetOK 553) (start:=16) forgetSound forgetSlice553x16Data (by decide +kernel)

private theorem forgetRow553 : ForgetRow 553 :=
  (splice 16 forgetSlice553x0 forgetSlice553x16)

private def forgetSlice554x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,13,15,6,3,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice554x0 : Span (ForgetGoal 554) 0 16 :=
  checked (ok:=forgetOK 554) (start:=0) forgetSound forgetSlice554x0Data (by decide +kernel)

private def forgetSlice554x16Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice554x16 : Span (ForgetGoal 554) 16 32 :=
  checked (ok:=forgetOK 554) (start:=16) forgetSound forgetSlice554x16Data (by decide +kernel)

private theorem forgetRow554 : ForgetRow 554 :=
  (splice 16 forgetSlice554x0 forgetSlice554x16)

private def forgetSlice555x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.low,.cycle [0,3,4,8,14,12,9,10],.cycle [0,10,13,8,4,3,1,11],.cycle [0,3,1,11],.cycle [0,10,13,8,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice555x0 : Span (ForgetGoal 555) 0 16 :=
  checked (ok:=forgetOK 555) (start:=0) forgetSound forgetSlice555x0Data (by decide +kernel)

private def forgetSlice555x16Data : List ForgetWitness := [.low,.cycle [0,3,5,7,12,9,1,11],.cycle [0,10,13,15,6,3,1,11],.cycle [0,3,1,11],.cycle [0,10,13,15,6,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.cycle [3,4,8,14,6,15,7,5],.cycle [0,3,4,8,14,12,9,10],.cycle [0,10,13,8,4,3,1,11],.cycle [0,3,1,11],.cycle [0,10,13,8,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice555x16 : Span (ForgetGoal 555) 16 32 :=
  checked (ok:=forgetOK 555) (start:=16) forgetSound forgetSlice555x16Data (by decide +kernel)

private theorem forgetRow555 : ForgetRow 555 :=
  (splice 16 forgetSlice555x0 forgetSlice555x16)

private def forgetSlice556x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.low,.cycle [0,4,3,6,14,8,13,10],.cycle [1,4,3,6,15,7,12,9],.cycle [0,4,1,11],.cycle [1,9,10,13,8,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice556x0 : Span (ForgetGoal 556) 0 16 :=
  checked (ok:=forgetOK 556) (start:=0) forgetSound forgetSlice556x0Data (by decide +kernel)

private def forgetSlice556x16Data : List ForgetWitness := [.low,.cycle [0,4,5,7,12,9,1,11],.cycle [1,4,5,7,15,13,10,9],.cycle [0,4,1,11],.cycle [1,9,10,13,8,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.cycle [3,4,8,14,12,7,15,6],.cycle [0,4,3,6,14,8,13,10],.cycle [1,4,3,6,15,7,12,9],.cycle [0,4,1,11],.cycle [1,9,10,13,8,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice556x16 : Span (ForgetGoal 556) 16 32 :=
  checked (ok:=forgetOK 556) (start:=16) forgetSound forgetSlice556x16Data (by decide +kernel)

private theorem forgetRow556 : ForgetRow 556 :=
  (splice 16 forgetSlice556x0 forgetSlice556x16)

private def forgetSlice557x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.low,.cycle [0,5,3,6,14,8,13,10],.cycle [0,10,9,12,7,5,1,11],.cycle [0,5,1,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice557x0 : Span (ForgetGoal 557) 0 16 :=
  checked (ok:=forgetOK 557) (start:=0) forgetSound forgetSlice557x0Data (by decide +kernel)

private def forgetSlice557x16Data : List ForgetWitness := [.low,.cycle [0,5,4,8,14,12,9,10],.cycle [0,10,9,12,7,5,1,11],.cycle [0,5,1,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.cycle [3,5,7,15,13,8,14,6],.cycle [0,5,3,6,14,8,13,10],.cycle [0,10,9,12,7,5,1,11],.cycle [0,5,1,11],.cycle [0,10,9,12,7,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice557x16 : Span (ForgetGoal 557) 16 32 :=
  checked (ok:=forgetOK 557) (start:=16) forgetSound forgetSlice557x16Data (by decide +kernel)

private theorem forgetRow557 : ForgetRow 557 :=
  (splice 16 forgetSlice557x0 forgetSlice557x16)

private def forgetSlice558x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,7,12,9,13,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice558x0 : Span (ForgetGoal 558) 0 16 :=
  checked (ok:=forgetOK 558) (start:=0) forgetSound forgetSlice558x0Data (by decide +kernel)

private def forgetSlice558x16Data : List ForgetWitness := [.cycle [0,5,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,5,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,5,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,5,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice558x16 : Span (ForgetGoal 558) 16 32 :=
  checked (ok:=forgetOK 558) (start:=16) forgetSound forgetSlice558x16Data (by decide +kernel)

private theorem forgetRow558 : ForgetRow 558 :=
  (splice 16 forgetSlice558x0 forgetSlice558x16)

private def forgetSlice559x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,6,14,10,8,13,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,14,12,7,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,14,12,7,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice559x0 : Span (ForgetGoal 559) 0 16 :=
  checked (ok:=forgetOK 559) (start:=0) forgetSound forgetSlice559x0Data (by decide +kernel)

private def forgetSlice559x16Data : List ForgetWitness := [.cycle [1,5,8,13,15,7,12,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,6,14,10,8,13,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,14,12,7,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,14,12,7,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice559x16 : Span (ForgetGoal 559) 16 32 :=
  checked (ok:=forgetOK 559) (start:=16) forgetSound forgetSlice559x16Data (by decide +kernel)

private theorem forgetRow559 : ForgetRow 559 :=
  (splice 16 forgetSlice559x0 forgetSlice559x16)

private def forgetSlice560x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,14,12,7,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice560x0 : Span (ForgetGoal 560) 0 16 :=
  checked (ok:=forgetOK 560) (start:=0) forgetSound forgetSlice560x0Data (by decide +kernel)

private def forgetSlice560x16Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [1,9,12,14,6,3,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,14,12,7,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,14,12,7,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice560x16 : Span (ForgetGoal 560) 16 32 :=
  checked (ok:=forgetOK 560) (start:=16) forgetSound forgetSlice560x16Data (by decide +kernel)

private theorem forgetRow560 : ForgetRow 560 :=
  (splice 16 forgetSlice560x0 forgetSlice560x16)

private def forgetSlice561x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.low,.cycle [0,3,4,7,12,9,1,11],.cycle [1,3,6,14,10,8,13,9],.cycle [0,3,1,11],.cycle [1,9,12,7,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice561x0 : Span (ForgetGoal 561) 0 16 :=
  checked (ok:=forgetOK 561) (start:=0) forgetSound forgetSlice561x0Data (by decide +kernel)

private def forgetSlice561x16Data : List ForgetWitness := [.low,.cycle [0,3,5,8,13,9,1,11],.cycle [1,3,5,8,10,14,12,9],.cycle [0,3,1,11],.cycle [1,9,12,14,6,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.cycle [3,4,7,12,9,13,8,5],.cycle [0,3,4,7,12,9,1,11],.cycle [1,3,5,8,10,14,12,9],.cycle [0,3,1,11],.cycle [1,9,12,7,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice561x16 : Span (ForgetGoal 561) 16 32 :=
  checked (ok:=forgetOK 561) (start:=16) forgetSound forgetSlice561x16Data (by decide +kernel)

private theorem forgetRow561 : ForgetRow 561 :=
  (splice 16 forgetSlice561x0 forgetSlice561x16)

private def forgetSlice562x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.low,.cycle [0,4,3,6,15,13,8,10],.cycle [0,10,14,6,3,4,1,11],.cycle [0,4,1,11],.cycle [0,10,14,6,3,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice562x0 : Span (ForgetGoal 562) 0 16 :=
  checked (ok:=forgetOK 562) (start:=0) forgetSound forgetSlice562x0Data (by decide +kernel)

private def forgetSlice562x16Data : List ForgetWitness := [.low,.cycle [0,4,5,8,13,9,1,11],.cycle [0,10,14,12,7,4,1,11],.cycle [0,4,1,11],.cycle [0,10,14,12,7,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.cycle [3,4,7,12,9,13,15,6],.cycle [0,4,3,6,15,13,8,10],.cycle [0,10,14,6,3,4,1,11],.cycle [0,4,1,11],.cycle [0,10,14,6,3,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice562x16 : Span (ForgetGoal 562) 16 32 :=
  checked (ok:=forgetOK 562) (start:=16) forgetSound forgetSlice562x16Data (by decide +kernel)

private theorem forgetRow562 : ForgetRow 562 :=
  (splice 16 forgetSlice562x0 forgetSlice562x16)

private def forgetSlice563x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.low,.cycle [0,5,8,10],.cycle [0,10,14,6,3,5,1,11],.cycle [0,5,1,11],.cycle [0,10,14,6,3,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice563x0 : Span (ForgetGoal 563) 0 16 :=
  checked (ok:=forgetOK 563) (start:=0) forgetSound forgetSlice563x0Data (by decide +kernel)

private def forgetSlice563x16Data : List ForgetWitness := [.low,.cycle [0,5,8,10],.cycle [1,5,8,13,15,7,12,9],.cycle [0,5,1,11],.cycle [1,9,12,7,4,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.cycle [3,5,8,13,9,12,14,6],.cycle [0,5,8,10],.cycle [0,10,14,6,3,5,1,11],.cycle [0,5,1,11],.cycle [0,10,14,6,3,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice563x16 : Span (ForgetGoal 563) 16 32 :=
  checked (ok:=forgetOK 563) (start:=16) forgetSound forgetSlice563x16Data (by decide +kernel)

private theorem forgetRow563 : ForgetRow 563 :=
  (splice 16 forgetSlice563x0 forgetSlice563x16)

private def forgetSlice564x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,15,8,7,13,9],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,7,13,14,10,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,15,8,7,13,9],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice564x0 : Span (ForgetGoal 564) 0 16 :=
  checked (ok:=forgetOK 564) (start:=0) forgetSound forgetSlice564x0Data (by decide +kernel)

private def forgetSlice564x16Data : List ForgetWitness := [.cycle [0,5,8,15,6,14,13,9],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,13,7,8,5],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,7,13,14,10,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,6,14,13,7,8,5],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice564x16 : Span (ForgetGoal 564) 16 32 :=
  checked (ok:=forgetOK 564) (start:=16) forgetSound forgetSlice564x16Data (by decide +kernel)

private theorem forgetRow564 : ForgetRow 564 :=
  (splice 16 forgetSlice564x0 forgetSlice564x16)

private def forgetSlice565x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,9,12,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,4,7,8,15,6,14,10],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,9,12,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice565x0 : Span (ForgetGoal 565) 0 16 :=
  checked (ok:=forgetOK 565) (start:=0) forgetSound forgetSlice565x0Data (by decide +kernel)

private def forgetSlice565x16Data : List ForgetWitness := [.cycle [0,9,12,15,8,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,9,12,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,9,12,15,8,5,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,9,12,15,6,3,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice565x16 : Span (ForgetGoal 565) 16 32 :=
  checked (ok:=forgetOK 565) (start:=16) forgetSound forgetSlice565x16Data (by decide +kernel)

private theorem forgetRow565 : ForgetRow 565 :=
  (splice 16 forgetSlice565x0 forgetSlice565x16)

private def forgetSlice566x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice566x0 : Span (ForgetGoal 566) 0 16 :=
  checked (ok:=forgetOK 566) (start:=0) forgetSound forgetSlice566x0Data (by decide +kernel)

private def forgetSlice566x16Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,9,12,15,8,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice566x16 : Span (ForgetGoal 566) 16 32 :=
  checked (ok:=forgetOK 566) (start:=16) forgetSound forgetSlice566x16Data (by decide +kernel)

private theorem forgetRow566 : ForgetRow 566 :=
  (splice 16 forgetSlice566x0 forgetSlice566x16)

private def forgetSlice567x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.low,.cycle [0,3,4,7,8,15,12,9],.cycle [0,9,12,15,6,3,1,11],.cycle [0,3,1,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice567x0 : Span (ForgetGoal 567) 0 16 :=
  checked (ok:=forgetOK 567) (start:=0) forgetSound forgetSlice567x0Data (by decide +kernel)

private def forgetSlice567x16Data : List ForgetWitness := [.low,.cycle [0,3,6,15,8,7,13,9],.cycle [0,9,12,15,6,3,1,11],.cycle [0,3,1,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.cycle [3,4,7,13,9,12,15,6],.cycle [0,3,4,7,8,15,12,9],.cycle [0,9,12,15,6,3,1,11],.cycle [0,3,1,11],.cycle [0,9,12,15,6,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice567x16 : Span (ForgetGoal 567) 16 32 :=
  checked (ok:=forgetOK 567) (start:=16) forgetSound forgetSlice567x16Data (by decide +kernel)

private theorem forgetRow567 : ForgetRow 567 :=
  (splice 16 forgetSlice567x0 forgetSlice567x16)

private def forgetSlice568x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.low,.cycle [0,4,3,6,14,10,1,11],.cycle [1,4,7,8,15,6,14,10],.cycle [0,4,1,11],.cycle [1,10,14,6,3,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice568x0 : Span (ForgetGoal 568) 0 16 :=
  checked (ok:=forgetOK 568) (start:=0) forgetSound forgetSlice568x0Data (by decide +kernel)

private def forgetSlice568x16Data : List ForgetWitness := [.low,.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [0,4,1,11],.cycle [4,5,8,7],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [0,4,1,11],.cycle [4,5,8,7],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice568x16 : Span (ForgetGoal 568) 16 32 :=
  checked (ok:=forgetOK 568) (start:=16) forgetSound forgetSlice568x16Data (by decide +kernel)

private theorem forgetRow568 : ForgetRow 568 :=
  (splice 16 forgetSlice568x0 forgetSlice568x16)

private def forgetSlice569x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.low,.cycle [0,5,3,6,14,10,1,11],.cycle [0,9,12,15,8,5,1,11],.cycle [0,5,1,11],.cycle [0,9,12,15,8,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice569x0 : Span (ForgetGoal 569) 0 16 :=
  checked (ok:=forgetOK 569) (start:=0) forgetSound forgetSlice569x0Data (by decide +kernel)

private def forgetSlice569x16Data : List ForgetWitness := [.low,.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [0,5,1,11],.cycle [4,5,8,7],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [4,5,8,7],.cycle [0,5,1,11],.cycle [4,5,8,7],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice569x16 : Span (ForgetGoal 569) 16 32 :=
  checked (ok:=forgetOK 569) (start:=16) forgetSound forgetSlice569x16Data (by decide +kernel)

private theorem forgetRow569 : ForgetRow 569 :=
  (splice 16 forgetSlice569x0 forgetSlice569x16)

private def forgetSlice570x0Data : List ForgetWitness := [.low,.cycle [0,1,8,14,11,6,15,10],.cycle [0,2,9,15,10,7,14,11],.cycle [0,1,8,14,7,3,13,2],.cycle [0,3,7,10],.cycle [0,3,7,10],.cycle [0,2,13,3],.cycle [0,2,13,3],.cycle [0,4,12,1,8,9,15,10],.cycle [0,1,12,4],.cycle [0,2,9,15,10,7,14,11],.cycle [0,1,12,4],.cycle [0,3,7,10],.cycle [0,1,12,4],.cycle [0,2,13,3],.cycle [0,1,12,4]]
private theorem forgetSlice570x0 : Span (ForgetGoal 570) 0 16 :=
  checked (ok:=forgetOK 570) (start:=0) forgetSound forgetSlice570x0Data (by decide +kernel)

private def forgetSlice570x16Data : List ForgetWitness := [.cycle [0,5,6,11],.cycle [0,5,6,11],.cycle [0,5,6,11],.cycle [0,5,6,11],.cycle [0,3,7,10],.cycle [0,3,7,10],.cycle [0,2,13,3],.cycle [0,2,13,3],.cycle [0,5,6,11],.cycle [0,1,12,4],.cycle [0,5,6,11],.cycle [0,1,12,4],.cycle [0,3,7,10],.cycle [0,1,12,4],.cycle [0,2,13,3],.cycle [0,1,12,4]]
private theorem forgetSlice570x16 : Span (ForgetGoal 570) 16 32 :=
  checked (ok:=forgetOK 570) (start:=16) forgetSound forgetSlice570x16Data (by decide +kernel)

private theorem forgetRow570 : ForgetRow 570 :=
  (splice 16 forgetSlice570x0 forgetSlice570x16)

private def forgetSlice571x0Data : List ForgetWitness := [.low,.cycle [0,1,8,14,11,6,15,10],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice571x0 : Span (ForgetGoal 571) 0 16 :=
  checked (ok:=forgetOK 571) (start:=0) forgetSound forgetSlice571x0Data (by decide +kernel)

private def forgetSlice571x16Data : List ForgetWitness := [.cycle [1,5,6,15,9,2,13,12],.cycle [0,1,5,6,11,14,7,10],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice571x16 : Span (ForgetGoal 571) 16 32 :=
  checked (ok:=forgetOK 571) (start:=16) forgetSound forgetSlice571x16Data (by decide +kernel)

private theorem forgetRow571 : ForgetRow 571 :=
  (splice 16 forgetSlice571x0 forgetSlice571x16)

private def forgetSlice572x0Data : List ForgetWitness := [.low,.cycle [0,2,9,15,10,7,14,11],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,12,13],.cycle [2,4,12,13],.cycle [1,2,4,12],.cycle [1,2,4,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice572x0 : Span (ForgetGoal 572) 0 16 :=
  checked (ok:=forgetOK 572) (start:=0) forgetSound forgetSlice572x0Data (by decide +kernel)

private def forgetSlice572x16Data : List ForgetWitness := [.cycle [0,10,15,9,2,5,6,11],.cycle [0,2,5,6,11,14,7,10],.cycle [1,2,9,8],.cycle [1,2,9,8],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,12,13],.cycle [2,4,12,13],.cycle [1,2,4,12],.cycle [1,2,4,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice572x16 : Span (ForgetGoal 572) 16 32 :=
  checked (ok:=forgetOK 572) (start:=16) forgetSound forgetSlice572x16Data (by decide +kernel)

private theorem forgetRow572 : ForgetRow 572 :=
  (splice 16 forgetSlice572x0 forgetSlice572x16)

private def forgetSlice573x0Data : List ForgetWitness := [.low,.cycle [0,3,7,10],.cycle [1,3,13,12],.cycle [0,3,7,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,12,13],.cycle [0,3,7,10],.cycle [1,3,4,12],.cycle [0,3,7,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice573x0 : Span (ForgetGoal 573) 0 16 :=
  checked (ok:=forgetOK 573) (start:=0) forgetSound forgetSlice573x0Data (by decide +kernel)

private def forgetSlice573x16Data : List ForgetWitness := [.cycle [3,5,6,15,9,8,14,7],.cycle [0,3,7,10],.cycle [1,3,13,12],.cycle [0,3,7,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,12,13],.cycle [0,3,7,10],.cycle [1,3,4,12],.cycle [0,3,7,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice573x16 : Span (ForgetGoal 573) 16 32 :=
  checked (ok:=forgetOK 573) (start:=16) forgetSound forgetSlice573x16Data (by decide +kernel)

private theorem forgetRow573 : ForgetRow 573 :=
  (splice 16 forgetSlice573x0 forgetSlice573x16)

private def forgetSlice574x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,12],.low,.cycle [2,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.low,.cycle [3,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,3,13],.cycle [2,4,3,13],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice574x0 : Span (ForgetGoal 574) 0 16 :=
  checked (ok:=forgetOK 574) (start:=0) forgetSound forgetSlice574x0Data (by decide +kernel)

private def forgetSlice574x16Data : List ForgetWitness := [.low,.cycle [0,4,5,6,11,14,7,10],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,12,13],.cycle [2,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [3,4,12,13],.cycle [3,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,3,13],.cycle [2,4,3,13],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice574x16 : Span (ForgetGoal 574) 16 32 :=
  checked (ok:=forgetOK 574) (start:=16) forgetSound forgetSlice574x16Data (by decide +kernel)

private theorem forgetRow574 : ForgetRow 574 :=
  (splice 16 forgetSlice574x0 forgetSlice574x16)

private def forgetSlice575x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,6,11],.low,.cycle [0,5,6,11],.cycle [0,10,15,9,2,5,6,11],.cycle [0,5,6,11],.low,.cycle [0,5,6,11],.cycle [1,5,3,7,10,15,9,8],.cycle [0,5,6,11],.cycle [2,5,3,13],.cycle [0,5,6,11],.cycle [2,5,3,13],.cycle [0,5,6,11]]
private theorem forgetSlice575x0 : Span (ForgetGoal 575) 0 16 :=
  checked (ok:=forgetOK 575) (start:=0) forgetSound forgetSlice575x0Data (by decide +kernel)

private def forgetSlice575x16Data : List ForgetWitness := [.low,.cycle [0,5,6,11],.cycle [1,5,4,12],.cycle [0,5,6,11],.cycle [0,10,15,9,2,5,6,11],.cycle [0,5,6,11],.cycle [1,5,4,12],.cycle [0,5,6,11],.cycle [1,8,9,15,6,5,4,12],.cycle [0,5,6,11],.cycle [1,5,4,12],.cycle [0,5,6,11],.cycle [2,5,3,13],.cycle [0,5,6,11],.cycle [1,5,4,12],.cycle [0,5,6,11]]
private theorem forgetSlice575x16 : Span (ForgetGoal 575) 16 32 :=
  checked (ok:=forgetOK 575) (start:=16) forgetSound forgetSlice575x16Data (by decide +kernel)

private theorem forgetRow575 : ForgetRow 575 :=
  (splice 16 forgetSlice575x0 forgetSlice575x16)

theorem forgetGroup528 : Span ForgetRow 528 576 :=
  (splice 552 (splice 540 (splice 534 (splice 531 (splice 529 (rowUnit 528 forgetRow528) (splice 530 (rowUnit 529 forgetRow529) (rowUnit 530 forgetRow530))) (splice 532 (rowUnit 531 forgetRow531) (splice 533 (rowUnit 532 forgetRow532) (rowUnit 533 forgetRow533)))) (splice 537 (splice 535 (rowUnit 534 forgetRow534) (splice 536 (rowUnit 535 forgetRow535) (rowUnit 536 forgetRow536))) (splice 538 (rowUnit 537 forgetRow537) (splice 539 (rowUnit 538 forgetRow538) (rowUnit 539 forgetRow539))))) (splice 546 (splice 543 (splice 541 (rowUnit 540 forgetRow540) (splice 542 (rowUnit 541 forgetRow541) (rowUnit 542 forgetRow542))) (splice 544 (rowUnit 543 forgetRow543) (splice 545 (rowUnit 544 forgetRow544) (rowUnit 545 forgetRow545)))) (splice 549 (splice 547 (rowUnit 546 forgetRow546) (splice 548 (rowUnit 547 forgetRow547) (rowUnit 548 forgetRow548))) (splice 550 (rowUnit 549 forgetRow549) (splice 551 (rowUnit 550 forgetRow550) (rowUnit 551 forgetRow551)))))) (splice 564 (splice 558 (splice 555 (splice 553 (rowUnit 552 forgetRow552) (splice 554 (rowUnit 553 forgetRow553) (rowUnit 554 forgetRow554))) (splice 556 (rowUnit 555 forgetRow555) (splice 557 (rowUnit 556 forgetRow556) (rowUnit 557 forgetRow557)))) (splice 561 (splice 559 (rowUnit 558 forgetRow558) (splice 560 (rowUnit 559 forgetRow559) (rowUnit 560 forgetRow560))) (splice 562 (rowUnit 561 forgetRow561) (splice 563 (rowUnit 562 forgetRow562) (rowUnit 563 forgetRow563))))) (splice 570 (splice 567 (splice 565 (rowUnit 564 forgetRow564) (splice 566 (rowUnit 565 forgetRow565) (rowUnit 566 forgetRow566))) (splice 568 (rowUnit 567 forgetRow567) (splice 569 (rowUnit 568 forgetRow568) (rowUnit 569 forgetRow569)))) (splice 573 (splice 571 (rowUnit 570 forgetRow570) (splice 572 (rowUnit 571 forgetRow571) (rowUnit 572 forgetRow572))) (splice 574 (rowUnit 573 forgetRow573) (splice 575 (rowUnit 574 forgetRow574) (rowUnit 575 forgetRow575)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
