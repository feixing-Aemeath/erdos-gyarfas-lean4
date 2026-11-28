import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice576x0Data : List ForgetWitness := [.low,.cycle [0,1,9,6,11,14,7,10],.cycle [0,2,6,11],.cycle [0,2,6,11],.cycle [0,3,8,15,10,7,14,11],.cycle [0,1,9,6,11,14,7,10],.cycle [0,2,6,11],.cycle [0,2,6,11],.cycle [0,4,12,13,3,8,14,11],.cycle [0,1,12,4],.cycle [0,2,6,11],.cycle [0,1,12,4],.cycle [0,3,8,15,9,1,12,4],.cycle [0,1,12,4],.cycle [0,2,6,11],.cycle [0,1,12,4]]
private theorem forgetSlice576x0 : Span (ForgetGoal 576) 0 16 :=
  checked (ok:=forgetOK 576) (start:=0) forgetSound forgetSlice576x0Data (by decide +kernel)

private def forgetSlice576x16Data : List ForgetWitness := [.cycle [0,5,7,10],.cycle [0,5,7,10],.cycle [0,2,6,11],.cycle [0,2,6,11],.cycle [0,5,7,10],.cycle [0,5,7,10],.cycle [0,2,6,11],.cycle [0,2,6,11],.cycle [0,5,7,10],.cycle [0,1,12,4],.cycle [0,2,6,11],.cycle [0,1,12,4],.cycle [0,5,7,10],.cycle [0,1,12,4],.cycle [0,2,6,11],.cycle [0,1,12,4]]
private theorem forgetSlice576x16 : Span (ForgetGoal 576) 16 32 :=
  checked (ok:=forgetOK 576) (start:=16) forgetSound forgetSlice576x16Data (by decide +kernel)

private theorem forgetRow576 : ForgetRow 576 :=
  (splice 16 forgetSlice576x0 forgetSlice576x16)

private def forgetSlice577x0Data : List ForgetWitness := [.low,.cycle [0,1,9,6,11,14,7,10],.cycle [1,2,6,9],.cycle [1,2,6,9],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [1,2,6,9],.cycle [1,2,6,9],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice577x0 : Span (ForgetGoal 577) 0 16 :=
  checked (ok:=forgetOK 577) (start:=0) forgetSound forgetSlice577x0Data (by decide +kernel)

private def forgetSlice577x16Data : List ForgetWitness := [.cycle [0,10,7,5,1,9,6,11],.cycle [0,1,5,7,14,8,15,10],.cycle [1,2,6,9],.cycle [1,2,6,9],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [1,2,6,9],.cycle [1,2,6,9],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice577x16 : Span (ForgetGoal 577) 16 32 :=
  checked (ok:=forgetOK 577) (start:=16) forgetSound forgetSlice577x16Data (by decide +kernel)

private theorem forgetRow577 : ForgetRow 577 :=
  (splice 16 forgetSlice577x0 forgetSlice577x16)

private def forgetSlice578x0Data : List ForgetWitness := [.low,.cycle [0,2,6,11],.cycle [1,2,6,9],.cycle [0,2,6,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,12,13],.cycle [0,2,6,11],.cycle [1,2,4,12],.cycle [0,2,6,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice578x0 : Span (ForgetGoal 578) 0 16 :=
  checked (ok:=forgetOK 578) (start:=0) forgetSound forgetSlice578x0Data (by decide +kernel)

private def forgetSlice578x16Data : List ForgetWitness := [.cycle [2,5,7,10,15,8,3,13],.cycle [0,2,6,11],.cycle [1,2,6,9],.cycle [0,2,6,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,12,13],.cycle [0,2,6,11],.cycle [1,2,4,12],.cycle [0,2,6,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice578x16 : Span (ForgetGoal 578) 16 32 :=
  checked (ok:=forgetOK 578) (start:=16) forgetSound forgetSlice578x16Data (by decide +kernel)

private theorem forgetRow578 : ForgetRow 578 :=
  (splice 16 forgetSlice578x0 forgetSlice578x16)

private def forgetSlice579x0Data : List ForgetWitness := [.low,.cycle [0,3,8,15,10,7,14,11],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,12,13],.cycle [3,4,12,13],.cycle [1,3,4,12],.cycle [1,3,4,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice579x0 : Span (ForgetGoal 579) 0 16 :=
  checked (ok:=forgetOK 579) (start:=0) forgetSound forgetSlice579x0Data (by decide +kernel)

private def forgetSlice579x16Data : List ForgetWitness := [.cycle [0,10,7,5,3,8,14,11],.cycle [0,3,5,7,14,8,15,10],.cycle [1,3,13,12],.cycle [1,3,13,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,12,13],.cycle [3,4,12,13],.cycle [1,3,4,12],.cycle [1,3,4,12],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice579x16 : Span (ForgetGoal 579) 16 32 :=
  checked (ok:=forgetOK 579) (start:=16) forgetSound forgetSlice579x16Data (by decide +kernel)

private theorem forgetRow579 : ForgetRow 579 :=
  (splice 16 forgetSlice579x0 forgetSlice579x16)

private def forgetSlice580x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,12],.low,.cycle [2,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.low,.cycle [3,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,3,13],.cycle [2,4,3,13],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice580x0 : Span (ForgetGoal 580) 0 16 :=
  checked (ok:=forgetOK 580) (start:=0) forgetSound forgetSlice580x0Data (by decide +kernel)

private def forgetSlice580x16Data : List ForgetWitness := [.low,.cycle [0,4,5,7,14,8,15,10],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,12,13],.cycle [2,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [3,4,12,13],.cycle [3,4,12,13],.cycle [1,4,12],.cycle [1,4,12],.cycle [2,4,3,13],.cycle [2,4,3,13],.cycle [1,4,12],.cycle [1,4,12]]
private theorem forgetSlice580x16 : Span (ForgetGoal 580) 16 32 :=
  checked (ok:=forgetOK 580) (start:=16) forgetSound forgetSlice580x16Data (by decide +kernel)

private theorem forgetRow580 : ForgetRow 580 :=
  (splice 16 forgetSlice580x0 forgetSlice580x16)

private def forgetSlice581x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [0,10,7,5,1,9,6,11],.cycle [0,5,7,10],.low,.cycle [0,5,7,10],.cycle [0,10,7,5,1,9,6,11],.cycle [0,5,7,10],.cycle [2,5,3,13],.cycle [0,5,7,10],.cycle [2,5,3,13],.cycle [0,5,7,10]]
private theorem forgetSlice581x0 : Span (ForgetGoal 581) 0 16 :=
  checked (ok:=forgetOK 581) (start:=0) forgetSound forgetSlice581x0Data (by decide +kernel)

private def forgetSlice581x16Data : List ForgetWitness := [.low,.cycle [0,5,7,10],.cycle [1,5,4,12],.cycle [0,5,7,10],.cycle [1,9,15,10,7,5,4,12],.cycle [0,5,7,10],.cycle [1,5,4,12],.cycle [0,5,7,10],.cycle [0,10,7,5,3,8,14,11],.cycle [0,5,7,10],.cycle [1,5,4,12],.cycle [0,5,7,10],.cycle [2,5,3,13],.cycle [0,5,7,10],.cycle [1,5,4,12],.cycle [0,5,7,10]]
private theorem forgetSlice581x16 : Span (ForgetGoal 581) 16 32 :=
  checked (ok:=forgetOK 581) (start:=16) forgetSound forgetSlice581x16Data (by decide +kernel)

private theorem forgetRow581 : ForgetRow 581 :=
  (splice 16 forgetSlice581x0 forgetSlice581x16)

private def forgetSlice582x0Data : List ForgetWitness := [.low,.cycle [0,1,10,9],.cycle [0,2,12,11],.cycle [0,1,10,9],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,6,13,10,1,12,11],.cycle [0,1,10,9],.cycle [0,2,12,11],.cycle [0,1,10,9],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice582x0 : Span (ForgetGoal 582) 0 16 :=
  checked (ok:=forgetOK 582) (start:=0) forgetSound forgetSlice582x0Data (by decide +kernel)

private def forgetSlice582x16Data : List ForgetWitness := [.cycle [0,5,7,14,8,2,12,11],.cycle [0,1,10,9],.cycle [0,2,12,11],.cycle [0,1,10,9],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,6,13,10,1,12,11],.cycle [0,1,10,9],.cycle [0,2,12,11],.cycle [0,1,10,9],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice582x16 : Span (ForgetGoal 582) 16 32 :=
  checked (ok:=forgetOK 582) (start:=16) forgetSound forgetSlice582x16Data (by decide +kernel)

private theorem forgetRow582 : ForgetRow 582 :=
  (splice 16 forgetSlice582x0 forgetSlice582x16)

private def forgetSlice583x0Data : List ForgetWitness := [.low,.cycle [0,1,10,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,6,13,14,8,2,12],.cycle [0,1,10,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice583x0 : Span (ForgetGoal 583) 0 16 :=
  checked (ok:=forgetOK 583) (start:=0) forgetSound forgetSlice583x0Data (by decide +kernel)

private def forgetSlice583x16Data : List ForgetWitness := [.cycle [1,5,7,14,8,15,9,10],.cycle [0,1,10,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,4,6,13,14,8,2,12],.cycle [0,1,10,9],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,3,11,12],.cycle [0,1,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice583x16 : Span (ForgetGoal 583) 16 32 :=
  checked (ok:=forgetOK 583) (start:=16) forgetSound forgetSlice583x16Data (by decide +kernel)

private theorem forgetRow583 : ForgetRow 583 :=
  (splice 16 forgetSlice583x0 forgetSlice583x16)

private def forgetSlice584x0Data : List ForgetWitness := [.low,.cycle [0,2,12,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,4,6,13,10,9,15,8],.cycle [0,2,12,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice584x0 : Span (ForgetGoal 584) 0 16 :=
  checked (ok:=forgetOK 584) (start:=0) forgetSound forgetSlice584x0Data (by decide +kernel)

private def forgetSlice584x16Data : List ForgetWitness := [.cycle [1,10,13,14,7,5,2,12],.cycle [0,2,12,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [1,10,13,14,7,5,2,12],.cycle [0,2,12,11],.cycle [1,2,12],.cycle [1,2,12],.cycle [2,3,11,12],.cycle [0,2,3,11],.cycle [1,2,12],.cycle [1,2,12]]
private theorem forgetSlice584x16 : Span (ForgetGoal 584) 16 32 :=
  checked (ok:=forgetOK 584) (start:=16) forgetSound forgetSlice584x16Data (by decide +kernel)

private theorem forgetRow584 : ForgetRow 584 :=
  (splice 16 forgetSlice584x0 forgetSlice584x16)

private def forgetSlice585x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11]]
private theorem forgetSlice585x0 : Span (ForgetGoal 585) 0 16 :=
  checked (ok:=forgetOK 585) (start:=0) forgetSound forgetSlice585x0Data (by decide +kernel)

private def forgetSlice585x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11],.cycle [0,9,10,13,6,4,3,11],.cycle [0,3,11],.cycle [1,3,11,12],.cycle [0,3,11],.cycle [2,3,11,12],.cycle [0,3,11],.cycle [1,3,2,12],.cycle [0,3,11]]
private theorem forgetSlice585x16 : Span (ForgetGoal 585) 16 32 :=
  checked (ok:=forgetOK 585) (start:=16) forgetSound forgetSlice585x16Data (by decide +kernel)

private theorem forgetRow585 : ForgetRow 585 :=
  (splice 16 forgetSlice585x0 forgetSlice585x16)

private def forgetSlice586x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,12,2,8,15,9],.low,.cycle [0,4,2,8,14,13,10,9],.cycle [1,4,2,12],.cycle [1,4,2,12],.low,.cycle [0,4,3,11],.cycle [0,9,10,13,6,4,3,11],.cycle [0,4,3,11],.cycle [0,9,10,13,6,4,3,11],.cycle [0,4,3,11],.cycle [1,4,2,12],.cycle [0,4,3,11]]
private theorem forgetSlice586x0 : Span (ForgetGoal 586) 0 16 :=
  checked (ok:=forgetOK 586) (start:=0) forgetSound forgetSlice586x0Data (by decide +kernel)

private def forgetSlice586x16Data : List ForgetWitness := [.low,.cycle [0,4,5,7,14,8,15,9],.cycle [1,4,5,7,14,8,2,12],.cycle [0,4,1,12,2,8,15,9],.cycle [2,4,6,13,10,9,15,8],.cycle [0,4,2,8,14,13,10,9],.cycle [1,4,2,12],.cycle [1,4,2,12],.cycle [0,9,10,13,6,4,3,11],.cycle [0,4,3,11],.cycle [0,9,10,13,6,4,3,11],.cycle [0,4,3,11],.cycle [0,9,10,13,6,4,3,11],.cycle [0,4,3,11],.cycle [1,4,2,12],.cycle [0,4,3,11]]
private theorem forgetSlice586x16 : Span (ForgetGoal 586) 16 32 :=
  checked (ok:=forgetOK 586) (start:=16) forgetSound forgetSlice586x16Data (by decide +kernel)

private theorem forgetRow586 : ForgetRow 586 :=
  (splice 16 forgetSlice586x0 forgetSlice586x16)

private def forgetSlice587x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,12,2,8,15,9],.low,.cycle [0,5,2,8,14,13,10,9],.cycle [1,5,2,12],.cycle [1,5,2,12],.low,.cycle [0,5,3,11],.cycle [0,9,15,16,7,5,3,11],.cycle [0,5,3,11],.cycle [0,9,15,8,2,5,3,11],.cycle [0,5,3,11],.cycle [1,5,2,12],.cycle [0,5,3,11]]
private theorem forgetSlice587x0 : Span (ForgetGoal 587) 0 16 :=
  checked (ok:=forgetOK 587) (start:=0) forgetSound forgetSlice587x0Data (by decide +kernel)

private def forgetSlice587x16Data : List ForgetWitness := [.low,.cycle [0,5,7,14,8,2,12,11],.cycle [1,5,4,6,16,15,9,10],.cycle [0,5,1,12,2,8,15,9],.cycle [1,10,13,6,4,5,2,12],.cycle [0,5,2,8,14,13,10,9],.cycle [1,5,2,12],.cycle [1,5,2,12],.cycle [0,9,15,16,7,5,3,11],.cycle [0,5,3,11],.cycle [0,9,15,16,7,5,3,11],.cycle [0,5,3,11],.cycle [0,9,15,8,2,5,3,11],.cycle [0,5,3,11],.cycle [1,5,2,12],.cycle [0,5,3,11]]
private theorem forgetSlice587x16 : Span (ForgetGoal 587) 16 32 :=
  checked (ok:=forgetOK 587) (start:=16) forgetSound forgetSlice587x16Data (by decide +kernel)

private theorem forgetRow587 : ForgetRow 587 :=
  (splice 16 forgetSlice587x0 forgetSlice587x16)

theorem forgetGroup576 : Span ForgetRow 576 588 :=
  (splice 582 (splice 579 (splice 577 (rowUnit 576 forgetRow576) (splice 578 (rowUnit 577 forgetRow577) (rowUnit 578 forgetRow578))) (splice 580 (rowUnit 579 forgetRow579) (splice 581 (rowUnit 580 forgetRow580) (rowUnit 581 forgetRow581)))) (splice 585 (splice 583 (rowUnit 582 forgetRow582) (splice 584 (rowUnit 583 forgetRow583) (rowUnit 584 forgetRow584))) (splice 586 (rowUnit 585 forgetRow585) (splice 587 (rowUnit 586 forgetRow586) (rowUnit 587 forgetRow587)))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
