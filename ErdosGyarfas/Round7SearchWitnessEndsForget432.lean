import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice432x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,9,3,7,8,1,11],.cycle [0,1,11],.cycle [0,3,9,12,8,7,13,6],.cycle [0,1,11],.cycle [0,2,9,3],.cycle [0,1,11],.cycle [0,4,10,13,7,8,1,11],.cycle [0,1,11],.cycle [0,2,10,4],.cycle [0,1,11],.cycle [0,3,9,12,6,13,10,4],.cycle [0,1,11],.cycle [0,2,9,3],.cycle [0,1,11]]
private theorem forgetSlice432x0 : Span (ForgetGoal 432) 0 16 :=
  checked (ok:=forgetOK 432) (start:=0) forgetSound forgetSlice432x0Data (by decide +kernel)

private def forgetSlice432x16Data : List ForgetWitness := [.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11]]
private theorem forgetSlice432x16 : Span (ForgetGoal 432) 16 32 :=
  checked (ok:=forgetOK 432) (start:=16) forgetSound forgetSlice432x16Data (by decide +kernel)

private theorem forgetRow432 : ForgetRow 432 :=
  (splice 16 forgetSlice432x0 forgetSlice432x16)

private def forgetSlice433x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,9,12,6,13,7,8],.cycle [0,1,11],.cycle [1,3,7,8],.cycle [0,1,11],.cycle [1,2,9,3],.cycle [0,1,11],.cycle [1,4,10,2,9,3,7,8],.cycle [0,1,11],.cycle [1,2,10,4],.cycle [0,1,11],.cycle [1,3,7,8],.cycle [0,1,11],.cycle [1,2,9,3],.cycle [0,1,11]]
private theorem forgetSlice433x0 : Span (ForgetGoal 433) 0 16 :=
  checked (ok:=forgetOK 433) (start:=0) forgetSound forgetSlice433x0Data (by decide +kernel)

private def forgetSlice433x16Data : List ForgetWitness := [.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11]]
private theorem forgetSlice433x16 : Span (ForgetGoal 433) 16 32 :=
  checked (ok:=forgetOK 433) (start:=16) forgetSound forgetSlice433x16Data (by decide +kernel)

private theorem forgetRow433 : ForgetRow 433 :=
  (splice 16 forgetSlice433x0 forgetSlice433x16)

private def forgetSlice434x0Data : List ForgetWitness := [.low,.cycle [0,2,9,3,7,8,1,11],.cycle [1,2,9,12,6,13,7,8],.cycle [0,2,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice434x0 : Span (ForgetGoal 434) 0 16 :=
  checked (ok:=forgetOK 434) (start:=0) forgetSound forgetSlice434x0Data (by decide +kernel)

private def forgetSlice434x16Data : List ForgetWitness := [.cycle [1,8,7,3,9,2,5,11],.cycle [0,2,5,11],.cycle [1,2,5,11],.cycle [0,2,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice434x16 : Span (ForgetGoal 434) 16 32 :=
  checked (ok:=forgetOK 434) (start:=16) forgetSound forgetSlice434x16Data (by decide +kernel)

private theorem forgetRow434 : ForgetRow 434 :=
  (splice 16 forgetSlice434x0 forgetSlice434x16)

private def forgetSlice435x0Data : List ForgetWitness := [.low,.cycle [0,3,9,12,8,7,13,6],.cycle [1,3,7,8],.cycle [0,3,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,9,12,8,7,3,4,10],.cycle [0,3,4,10,2,9,12,6],.cycle [1,3,7,8],.cycle [0,3,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice435x0 : Span (ForgetGoal 435) 0 16 :=
  checked (ok:=forgetOK 435) (start:=0) forgetSound forgetSlice435x0Data (by decide +kernel)

private def forgetSlice435x16Data : List ForgetWitness := [.cycle [0,6,12,8,7,3,5,11],.cycle [0,3,5,11],.cycle [1,3,5,11],.cycle [0,3,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [0,6,12,8,7,3,5,11],.cycle [0,3,5,11],.cycle [1,3,5,11],.cycle [0,3,1,11],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice435x16 : Span (ForgetGoal 435) 16 32 :=
  checked (ok:=forgetOK 435) (start:=16) forgetSound forgetSlice435x16Data (by decide +kernel)

private theorem forgetRow435 : ForgetRow 435 :=
  (splice 16 forgetSlice435x0 forgetSlice435x16)

private def forgetSlice436x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.low,.cycle [0,4,3,9,2,10,13,6],.cycle [0,6,12,9,3,4,1,11],.cycle [0,4,1,11],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice436x0 : Span (ForgetGoal 436) 0 16 :=
  checked (ok:=forgetOK 436) (start:=0) forgetSound forgetSlice436x0Data (by decide +kernel)

private def forgetSlice436x16Data : List ForgetWitness := [.low,.cycle [0,4,5,11],.cycle [1,4,5,11],.cycle [0,4,1,11],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [0,6,12,9,3,4,5,11],.cycle [0,4,5,11],.cycle [1,4,5,11],.cycle [0,4,1,11],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice436x16 : Span (ForgetGoal 436) 16 32 :=
  checked (ok:=forgetOK 436) (start:=16) forgetSound forgetSlice436x16Data (by decide +kernel)

private theorem forgetRow436 : ForgetRow 436 :=
  (splice 16 forgetSlice436x0 forgetSlice436x16)

private def forgetSlice437x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,11],.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [2,5,3,9],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11]]
private theorem forgetSlice437x0 : Span (ForgetGoal 437) 0 16 :=
  checked (ok:=forgetOK 437) (start:=0) forgetSound forgetSlice437x0Data (by decide +kernel)

private def forgetSlice437x16Data : List ForgetWitness := [.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [2,5,4,10],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [0,6,12,8,7,3,5,11],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [2,5,3,9],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11]]
private theorem forgetSlice437x16 : Span (ForgetGoal 437) 16 32 :=
  checked (ok:=forgetOK 437) (start:=16) forgetSound forgetSlice437x16Data (by decide +kernel)

private theorem forgetRow437 : ForgetRow 437 :=
  (splice 16 forgetSlice437x0 forgetSlice437x16)

private def forgetSlice438x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,3,7,6],.cycle [0,1,10,6],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12]]
private theorem forgetSlice438x0 : Span (ForgetGoal 438) 0 16 :=
  checked (ok:=forgetOK 438) (start:=0) forgetSound forgetSlice438x0Data (by decide +kernel)

private def forgetSlice438x16Data : List ForgetWitness := [.cycle [0,5,9,13,11,3,7,6],.cycle [0,1,10,6],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,3,7,6],.cycle [0,1,10,6],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12]]
private theorem forgetSlice438x16 : Span (ForgetGoal 438) 16 32 :=
  checked (ok:=forgetOK 438) (start:=16) forgetSound forgetSlice438x16Data (by decide +kernel)

private theorem forgetRow438 : ForgetRow 438 :=
  (splice 16 forgetSlice438x0 forgetSlice438x16)

private def forgetSlice439x0Data : List ForgetWitness := [.low,.cycle [0,1,10,6],.cycle [1,2,11,13,10,6,7,8],.cycle [0,1,2,12],.cycle [1,3,7,8],.cycle [0,1,10,6],.cycle [1,2,11,3],.cycle [0,1,2,12],.cycle [1,4,12,2,11,3,7,8],.cycle [0,1,4,12],.cycle [1,2,12,4],.cycle [0,1,2,12],.cycle [1,3,7,8],.cycle [0,1,4,12],.cycle [1,2,11,3],.cycle [0,1,2,12]]
private theorem forgetSlice439x0 : Span (ForgetGoal 439) 0 16 :=
  checked (ok:=forgetOK 439) (start:=0) forgetSound forgetSlice439x0Data (by decide +kernel)

private def forgetSlice439x16Data : List ForgetWitness := [.cycle [1,5,9,8],.cycle [0,1,10,6],.cycle [1,5,9,8],.cycle [0,1,2,12],.cycle [1,3,7,8],.cycle [0,1,10,6],.cycle [1,2,11,3],.cycle [0,1,2,12],.cycle [1,5,9,8],.cycle [0,1,4,12],.cycle [1,2,12,4],.cycle [0,1,2,12],.cycle [1,3,7,8],.cycle [0,1,4,12],.cycle [1,2,11,3],.cycle [0,1,2,12]]
private theorem forgetSlice439x16 : Span (ForgetGoal 439) 16 32 :=
  checked (ok:=forgetOK 439) (start:=16) forgetSound forgetSlice439x16Data (by decide +kernel)

private theorem forgetRow439 : ForgetRow 439 :=
  (splice 16 forgetSlice439x0 forgetSlice439x16)

private def forgetSlice440x0Data : List ForgetWitness := [.low,.cycle [0,2,12],.cycle [1,2,11,13,10,6,7,8],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12]]
private theorem forgetSlice440x0 : Span (ForgetGoal 440) 0 16 :=
  checked (ok:=forgetOK 440) (start:=0) forgetSound forgetSlice440x0Data (by decide +kernel)

private def forgetSlice440x16Data : List ForgetWitness := [.cycle [0,6,7,8,9,5,2,12],.cycle [0,2,12],.cycle [0,6,7,8,9,5,2,12],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12]]
private theorem forgetSlice440x16 : Span (ForgetGoal 440) 16 32 :=
  checked (ok:=forgetOK 440) (start:=16) forgetSound forgetSlice440x16Data (by decide +kernel)

private theorem forgetRow440 : ForgetRow 440 :=
  (splice 16 forgetSlice440x0 forgetSlice440x16)

private def forgetSlice441x0Data : List ForgetWitness := [.low,.cycle [0,3,7,6],.cycle [1,3,7,8],.cycle [0,3,7,6],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,6,10,13,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,7,8],.cycle [0,3,4,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice441x0 : Span (ForgetGoal 441) 0 16 :=
  checked (ok:=forgetOK 441) (start:=0) forgetSound forgetSlice441x0Data (by decide +kernel)

private def forgetSlice441x16Data : List ForgetWitness := [.cycle [1,8,7,3,5,9,13,10],.cycle [0,3,7,6],.cycle [1,3,7,8],.cycle [0,3,7,6],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,6,10,13,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,7,8],.cycle [0,3,4,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice441x16 : Span (ForgetGoal 441) 16 32 :=
  checked (ok:=forgetOK 441) (start:=16) forgetSound forgetSlice441x16Data (by decide +kernel)

private theorem forgetRow441 : ForgetRow 441 :=
  (splice 16 forgetSlice441x0 forgetSlice441x16)

private def forgetSlice442x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [0,6,10,13,11,3,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12]]
private theorem forgetSlice442x0 : Span (ForgetGoal 442) 0 16 :=
  checked (ok:=forgetOK 442) (start:=0) forgetSound forgetSlice442x0Data (by decide +kernel)

private def forgetSlice442x16Data : List ForgetWitness := [.low,.cycle [0,4,12],.cycle [0,6,7,8,9,5,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [0,6,7,8,9,5,4,12],.cycle [0,4,12],.cycle [0,6,7,8,9,5,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12]]
private theorem forgetSlice442x16 : Span (ForgetGoal 442) 16 32 :=
  checked (ok:=forgetOK 442) (start:=16) forgetSound forgetSlice442x16Data (by decide +kernel)

private theorem forgetRow442 : ForgetRow 442 :=
  (splice 16 forgetSlice442x0 forgetSlice442x16)

private def forgetSlice443x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,8],.low,.cycle [0,5,2,12],.cycle [1,5,9,8],.cycle [0,5,2,12],.low,.cycle [0,5,3,7,8,1,10,6],.cycle [1,5,9,8],.cycle [1,5,9,8],.cycle [2,5,3,11],.cycle [0,5,2,12],.cycle [1,5,9,8],.cycle [0,5,2,12]]
private theorem forgetSlice443x0 : Span (ForgetGoal 443) 0 16 :=
  checked (ok:=forgetOK 443) (start:=0) forgetSound forgetSlice443x0Data (by decide +kernel)

private def forgetSlice443x16Data : List ForgetWitness := [.low,.cycle [0,5,4,12],.cycle [1,5,9,8],.cycle [0,5,4,12],.cycle [2,5,4,12],.cycle [0,5,2,12],.cycle [1,5,9,8],.cycle [0,5,2,12],.cycle [0,6,7,8,9,5,4,12],.cycle [0,5,4,12],.cycle [1,5,9,8],.cycle [0,5,4,12],.cycle [2,5,3,11],.cycle [0,5,2,12],.cycle [1,5,9,8],.cycle [0,5,2,12]]
private theorem forgetSlice443x16 : Span (ForgetGoal 443) 16 32 :=
  checked (ok:=forgetOK 443) (start:=16) forgetSound forgetSlice443x16Data (by decide +kernel)

private theorem forgetRow443 : ForgetRow 443 :=
  (splice 16 forgetSlice443x0 forgetSlice443x16)

private def forgetSlice444x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,2,6,7],.cycle [0,1,12],.cycle [0,3,11,13,10,8,6,7],.cycle [0,1,12],.cycle [0,2,6,7],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12]]
private theorem forgetSlice444x0 : Span (ForgetGoal 444) 0 16 :=
  checked (ok:=forgetOK 444) (start:=0) forgetSound forgetSlice444x0Data (by decide +kernel)

private def forgetSlice444x16Data : List ForgetWitness := [.cycle [0,5,9,7],.cycle [0,1,12],.cycle [0,2,6,7],.cycle [0,1,12],.cycle [0,5,9,7],.cycle [0,1,12],.cycle [0,2,6,7],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12]]
private theorem forgetSlice444x16 : Span (ForgetGoal 444) 16 32 :=
  checked (ok:=forgetOK 444) (start:=16) forgetSound forgetSlice444x16Data (by decide +kernel)

private theorem forgetRow444 : ForgetRow 444 :=
  (splice 16 forgetSlice444x0 forgetSlice444x16)

private def forgetSlice445x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,7,9,13,11,2,1,12],.cycle [0,1,12],.cycle [1,3,8,10],.cycle [0,1,12],.cycle [1,2,11,3],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12]]
private theorem forgetSlice445x0 : Span (ForgetGoal 445) 0 16 :=
  checked (ok:=forgetOK 445) (start:=0) forgetSound forgetSlice445x0Data (by decide +kernel)

private def forgetSlice445x16Data : List ForgetWitness := [.cycle [1,5,9,13,11,3,8,10],.cycle [0,1,12],.cycle [0,7,9,13,11,2,1,12],.cycle [0,1,12],.cycle [1,3,8,10],.cycle [0,1,12],.cycle [1,2,11,3],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12]]
private theorem forgetSlice445x16 : Span (ForgetGoal 445) 16 32 :=
  checked (ok:=forgetOK 445) (start:=16) forgetSound forgetSlice445x16Data (by decide +kernel)

private theorem forgetRow445 : ForgetRow 445 :=
  (splice 16 forgetSlice445x0 forgetSlice445x16)

private def forgetSlice446x0Data : List ForgetWitness := [.low,.cycle [0,2,6,7],.cycle [0,7,9,13,11,2,1,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,7,9,13,11,2,4,12],.cycle [0,2,4,12],.cycle [1,2,4,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice446x0 : Span (ForgetGoal 446) 0 16 :=
  checked (ok:=forgetOK 446) (start:=0) forgetSound forgetSlice446x0Data (by decide +kernel)

private def forgetSlice446x16Data : List ForgetWitness := [.cycle [2,5,9,7,6,8,3,11],.cycle [0,2,6,7],.cycle [0,7,9,13,11,2,1,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,7,9,13,11,2,4,12],.cycle [0,2,4,12],.cycle [1,2,4,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice446x16 : Span (ForgetGoal 446) 16 32 :=
  checked (ok:=forgetOK 446) (start:=16) forgetSound forgetSlice446x16Data (by decide +kernel)

private theorem forgetRow446 : ForgetRow 446 :=
  (splice 16 forgetSlice446x0 forgetSlice446x16)

private def forgetSlice447x0Data : List ForgetWitness := [.low,.cycle [0,3,11,13,10,8,6,7],.cycle [1,3,8,10],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,7,6,2,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,4,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice447x0 : Span (ForgetGoal 447) 0 16 :=
  checked (ok:=forgetOK 447) (start:=0) forgetSound forgetSlice447x0Data (by decide +kernel)

private def forgetSlice447x16Data : List ForgetWitness := [.cycle [2,6,8,3,5,9,13,11],.cycle [0,3,5,9,13,10,1,12],.cycle [1,3,8,10],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,7,6,2,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,4,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice447x16 : Span (ForgetGoal 447) 16 32 :=
  checked (ok:=forgetOK 447) (start:=16) forgetSound forgetSlice447x16Data (by decide +kernel)

private theorem forgetRow447 : ForgetRow 447 :=
  (splice 16 forgetSlice447x0 forgetSlice447x16)

private def forgetSlice448x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [2,4,3,11],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12]]
private theorem forgetSlice448x0 : Span (ForgetGoal 448) 0 16 :=
  checked (ok:=forgetOK 448) (start:=0) forgetSound forgetSlice448x0Data (by decide +kernel)

private def forgetSlice448x16Data : List ForgetWitness := [.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [0,7,9,13,11,2,4,12],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [0,7,6,2,11,3,4,12],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [2,4,3,11],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12]]
private theorem forgetSlice448x16 : Span (ForgetGoal 448) 16 32 :=
  checked (ok:=forgetOK 448) (start:=16) forgetSound forgetSlice448x16Data (by decide +kernel)

private theorem forgetRow448 : ForgetRow 448 :=
  (splice 16 forgetSlice448x0 forgetSlice448x16)

private def forgetSlice449x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,12],.low,.cycle [0,5,9,7],.cycle [1,5,2,6,7,9,13,10],.cycle [0,5,1,12],.low,.cycle [0,5,9,7],.cycle [0,7,6,8,3,5,1,12],.cycle [0,5,1,12],.cycle [2,5,3,11],.cycle [0,5,9,7],.cycle [2,5,3,11],.cycle [0,5,1,12]]
private theorem forgetSlice449x0 : Span (ForgetGoal 449) 0 16 :=
  checked (ok:=forgetOK 449) (start:=0) forgetSound forgetSlice449x0Data (by decide +kernel)

private def forgetSlice449x16Data : List ForgetWitness := [.low,.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [1,10,8,6,2,5,4,12],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [0,7,6,8,3,5,4,12],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [2,5,3,11],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12]]
private theorem forgetSlice449x16 : Span (ForgetGoal 449) 16 32 :=
  checked (ok:=forgetOK 449) (start:=16) forgetSound forgetSlice449x16Data (by decide +kernel)

private theorem forgetRow449 : ForgetRow 449 :=
  (splice 16 forgetSlice449x0 forgetSlice449x16)

private def forgetSlice450x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6,3,11,2,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,3,6,10],.cycle [0,3,6,10],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12]]
private theorem forgetSlice450x0 : Span (ForgetGoal 450) 0 16 :=
  checked (ok:=forgetOK 450) (start:=0) forgetSound forgetSlice450x0Data (by decide +kernel)

private def forgetSlice450x16Data : List ForgetWitness := [.cycle [0,5,9,7,1,8,13,10],.cycle [0,1,7,6,3,11,2,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,3,6,10],.cycle [0,3,6,10],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12],.cycle [0,4,12],.cycle [0,4,12],.cycle [0,2,12],.cycle [0,2,12]]
private theorem forgetSlice450x16 : Span (ForgetGoal 450) 16 32 :=
  checked (ok:=forgetOK 450) (start:=16) forgetSound forgetSlice450x16Data (by decide +kernel)

private theorem forgetRow450 : ForgetRow 450 :=
  (splice 16 forgetSlice450x0 forgetSlice450x16)

private def forgetSlice451x0Data : List ForgetWitness := [.low,.cycle [0,1,7,6,3,11,2,12],.cycle [1,2,11,8],.cycle [0,1,2,12],.cycle [1,3,6,7],.cycle [1,3,6,7],.cycle [1,2,11,3],.cycle [0,1,2,12],.cycle [0,10,13,9,7,1,4,12],.cycle [0,1,4,12],.cycle [1,2,11,8],.cycle [0,1,2,12],.cycle [1,3,6,7],.cycle [0,1,4,12],.cycle [1,2,11,3],.cycle [0,1,2,12]]
private theorem forgetSlice451x0 : Span (ForgetGoal 451) 0 16 :=
  checked (ok:=forgetOK 451) (start:=0) forgetSound forgetSlice451x0Data (by decide +kernel)

private def forgetSlice451x16Data : List ForgetWitness := [.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,2,11,8],.cycle [0,1,2,12],.cycle [1,3,6,7],.cycle [1,3,6,7],.cycle [1,2,11,3],.cycle [0,1,2,12],.cycle [1,5,9,7],.cycle [0,1,4,12],.cycle [1,2,11,8],.cycle [0,1,2,12],.cycle [1,3,6,7],.cycle [0,1,4,12],.cycle [1,2,11,3],.cycle [0,1,2,12]]
private theorem forgetSlice451x16 : Span (ForgetGoal 451) 16 32 :=
  checked (ok:=forgetOK 451) (start:=16) forgetSound forgetSlice451x16Data (by decide +kernel)

private theorem forgetRow451 : ForgetRow 451 :=
  (splice 16 forgetSlice451x0 forgetSlice451x16)

private def forgetSlice452x0Data : List ForgetWitness := [.low,.cycle [0,2,12],.cycle [1,2,11,8],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12]]
private theorem forgetSlice452x0 : Span (ForgetGoal 452) 0 16 :=
  checked (ok:=forgetOK 452) (start:=0) forgetSound forgetSlice452x0Data (by decide +kernel)

private def forgetSlice452x16Data : List ForgetWitness := [.cycle [0,10,6,7,9,5,2,12],.cycle [0,2,12],.cycle [1,2,11,8],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,4,12],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12],.cycle [2,3,11],.cycle [0,2,12]]
private theorem forgetSlice452x16 : Span (ForgetGoal 452) 16 32 :=
  checked (ok:=forgetOK 452) (start:=16) forgetSound forgetSlice452x16Data (by decide +kernel)

private theorem forgetRow452 : ForgetRow 452 :=
  (splice 16 forgetSlice452x0 forgetSlice452x16)

private def forgetSlice453x0Data : List ForgetWitness := [.low,.cycle [0,3,6,10],.cycle [1,3,6,7],.cycle [0,3,6,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,10,13,8,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,6,7],.cycle [0,3,4,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice453x0 : Span (ForgetGoal 453) 0 16 :=
  checked (ok:=forgetOK 453) (start:=0) forgetSound forgetSlice453x0Data (by decide +kernel)

private def forgetSlice453x16Data : List ForgetWitness := [.cycle [1,7,6,3,5,9,13,8],.cycle [0,3,6,10],.cycle [1,3,6,7],.cycle [0,3,6,10],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,10,13,8,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,6,7],.cycle [0,3,4,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice453x16 : Span (ForgetGoal 453) 16 32 :=
  checked (ok:=forgetOK 453) (start:=16) forgetSound forgetSlice453x16Data (by decide +kernel)

private theorem forgetRow453 : ForgetRow 453 :=
  (splice 16 forgetSlice453x0 forgetSlice453x16)

private def forgetSlice454x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [0,10,13,8,11,3,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12]]
private theorem forgetSlice454x0 : Span (ForgetGoal 454) 0 16 :=
  checked (ok:=forgetOK 454) (start:=0) forgetSound forgetSlice454x0Data (by decide +kernel)

private def forgetSlice454x16Data : List ForgetWitness := [.low,.cycle [0,4,12],.cycle [0,10,6,7,9,5,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [0,10,6,7,9,5,4,12],.cycle [0,4,12],.cycle [0,10,6,7,9,5,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12],.cycle [2,4,12],.cycle [0,4,12]]
private theorem forgetSlice454x16 : Span (ForgetGoal 454) 16 32 :=
  checked (ok:=forgetOK 454) (start:=16) forgetSound forgetSlice454x16Data (by decide +kernel)

private theorem forgetRow454 : ForgetRow 454 :=
  (splice 16 forgetSlice454x0 forgetSlice454x16)

private def forgetSlice455x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,7],.low,.cycle [0,5,2,12],.cycle [1,5,9,7],.cycle [0,5,2,12],.low,.cycle [0,5,3,6,7,9,13,10],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [2,5,3,11],.cycle [0,5,2,12],.cycle [1,5,9,7],.cycle [0,5,2,12]]
private theorem forgetSlice455x0 : Span (ForgetGoal 455) 0 16 :=
  checked (ok:=forgetOK 455) (start:=0) forgetSound forgetSlice455x0Data (by decide +kernel)

private def forgetSlice455x16Data : List ForgetWitness := [.low,.cycle [0,5,4,12],.cycle [1,5,9,7],.cycle [0,5,4,12],.cycle [2,5,4,12],.cycle [0,5,2,12],.cycle [1,5,9,7],.cycle [0,5,2,12],.cycle [0,10,6,7,9,5,4,12],.cycle [0,5,4,12],.cycle [1,5,9,7],.cycle [0,5,4,12],.cycle [2,5,3,11],.cycle [0,5,2,12],.cycle [1,5,9,7],.cycle [0,5,2,12]]
private theorem forgetSlice455x16 : Span (ForgetGoal 455) 16 32 :=
  checked (ok:=forgetOK 455) (start:=16) forgetSound forgetSlice455x16Data (by decide +kernel)

private theorem forgetRow455 : ForgetRow 455 :=
  (splice 16 forgetSlice455x0 forgetSlice455x16)

private def forgetSlice456x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,2,8,6],.cycle [0,1,12],.cycle [0,3,7,8,6,10,1,12],.cycle [0,1,12],.cycle [0,2,8,6],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12]]
private theorem forgetSlice456x0 : Span (ForgetGoal 456) 0 16 :=
  checked (ok:=forgetOK 456) (start:=0) forgetSound forgetSlice456x0Data (by decide +kernel)

private def forgetSlice456x16Data : List ForgetWitness := [.cycle [0,5,9,13,11,2,8,6],.cycle [0,1,12],.cycle [0,2,8,6],.cycle [0,1,12],.cycle [0,3,7,8,6,10,1,12],.cycle [0,1,12],.cycle [0,2,8,6],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12],.cycle [0,4,12],.cycle [0,1,12]]
private theorem forgetSlice456x16 : Span (ForgetGoal 456) 16 32 :=
  checked (ok:=forgetOK 456) (start:=16) forgetSound forgetSlice456x16Data (by decide +kernel)

private theorem forgetRow456 : ForgetRow 456 :=
  (splice 16 forgetSlice456x0 forgetSlice456x16)

private def forgetSlice457x0Data : List ForgetWitness := [.low,.cycle [0,1,12],.cycle [0,6,10,13,11,2,1,12],.cycle [0,1,12],.cycle [0,6,8,2,11,3,1,12],.cycle [0,1,12],.cycle [1,2,11,3],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12]]
private theorem forgetSlice457x0 : Span (ForgetGoal 457) 0 16 :=
  checked (ok:=forgetOK 457) (start:=0) forgetSound forgetSlice457x0Data (by decide +kernel)

private def forgetSlice457x16Data : List ForgetWitness := [.cycle [0,6,8,7,9,5,1,12],.cycle [0,1,12],.cycle [0,6,8,7,9,5,1,12],.cycle [0,1,12],.cycle [0,6,8,2,11,3,1,12],.cycle [0,1,12],.cycle [1,2,11,3],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12],.cycle [1,4,12],.cycle [0,1,12]]
private theorem forgetSlice457x16 : Span (ForgetGoal 457) 16 32 :=
  checked (ok:=forgetOK 457) (start:=16) forgetSound forgetSlice457x16Data (by decide +kernel)

private theorem forgetRow457 : ForgetRow 457 :=
  (splice 16 forgetSlice457x0 forgetSlice457x16)

private def forgetSlice458x0Data : List ForgetWitness := [.low,.cycle [0,2,8,6],.cycle [0,6,10,13,11,2,1,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,6,10,13,11,2,4,12],.cycle [0,2,4,12],.cycle [1,2,4,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice458x0 : Span (ForgetGoal 458) 0 16 :=
  checked (ok:=forgetOK 458) (start:=0) forgetSound forgetSlice458x0Data (by decide +kernel)

private def forgetSlice458x16Data : List ForgetWitness := [.cycle [2,5,9,13,11,3,7,8],.cycle [0,2,8,6],.cycle [0,6,10,13,11,2,1,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,6,10,13,11,2,4,12],.cycle [0,2,4,12],.cycle [1,2,4,12],.cycle [0,2,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice458x16 : Span (ForgetGoal 458) 16 32 :=
  checked (ok:=forgetOK 458) (start:=16) forgetSound forgetSlice458x16Data (by decide +kernel)

private theorem forgetRow458 : ForgetRow 458 :=
  (splice 16 forgetSlice458x0 forgetSlice458x16)

private def forgetSlice459x0Data : List ForgetWitness := [.low,.cycle [0,3,7,8,6,10,1,12],.cycle [0,6,8,2,11,3,1,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [0,6,8,2,11,3,4,12],.cycle [0,3,4,12],.cycle [1,3,4,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice459x0 : Span (ForgetGoal 459) 0 16 :=
  checked (ok:=forgetOK 459) (start:=0) forgetSound forgetSlice459x0Data (by decide +kernel)

private def forgetSlice459x16Data : List ForgetWitness := [.cycle [3,5,9,7],.cycle [3,5,9,7],.cycle [3,5,9,7],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [3,5,9,7],.cycle [0,3,4,12],.cycle [1,3,4,12],.cycle [0,3,1,12],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11],.cycle [2,3,11]]
private theorem forgetSlice459x16 : Span (ForgetGoal 459) 16 32 :=
  checked (ok:=forgetOK 459) (start:=16) forgetSound forgetSlice459x16Data (by decide +kernel)

private theorem forgetRow459 : ForgetRow 459 :=
  (splice 16 forgetSlice459x0 forgetSlice459x16)

private def forgetSlice460x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [2,4,3,11],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12]]
private theorem forgetSlice460x0 : Span (ForgetGoal 460) 0 16 :=
  checked (ok:=forgetOK 460) (start:=0) forgetSound forgetSlice460x0Data (by decide +kernel)

private def forgetSlice460x16Data : List ForgetWitness := [.low,.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [0,6,8,7,9,5,4,12],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [0,6,8,2,11,3,4,12],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12],.cycle [2,4,3,11],.cycle [0,4,12],.cycle [1,4,12],.cycle [0,4,12]]
private theorem forgetSlice460x16 : Span (ForgetGoal 460) 16 32 :=
  checked (ok:=forgetOK 460) (start:=16) forgetSound forgetSlice460x16Data (by decide +kernel)

private theorem forgetRow460 : ForgetRow 460 :=
  (splice 16 forgetSlice460x0 forgetSlice460x16)

private def forgetSlice461x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,12],.low,.cycle [0,5,2,8,6,10,1,12],.cycle [0,6,8,7,9,5,1,12],.cycle [0,5,1,12],.low,.cycle [3,5,9,7],.cycle [3,5,9,7],.cycle [0,5,1,12],.cycle [2,5,3,11],.cycle [2,5,3,11],.cycle [2,5,3,11],.cycle [0,5,1,12]]
private theorem forgetSlice461x0 : Span (ForgetGoal 461) 0 16 :=
  checked (ok:=forgetOK 461) (start:=0) forgetSound forgetSlice461x0Data (by decide +kernel)

private def forgetSlice461x16Data : List ForgetWitness := [.low,.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [0,6,8,7,9,5,4,12],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [3,5,9,7],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12],.cycle [2,5,3,11],.cycle [0,5,4,12],.cycle [1,5,4,12],.cycle [0,5,1,12]]
private theorem forgetSlice461x16 : Span (ForgetGoal 461) 16 32 :=
  checked (ok:=forgetOK 461) (start:=16) forgetSound forgetSlice461x16Data (by decide +kernel)

private theorem forgetRow461 : ForgetRow 461 :=
  (splice 16 forgetSlice461x0 forgetSlice461x16)

private def forgetSlice462x0Data : List ForgetWitness := [.low,.cycle [0,1,8,10],.cycle [0,2,7,6,10,8,12,9],.cycle [0,1,8,10],.cycle [0,3,6,10],.cycle [0,1,8,10],.cycle [0,2,13,3],.cycle [0,1,8,10],.cycle [0,4,13,3,6,7,11,9],.cycle [0,1,8,10],.cycle [0,2,13,4],.cycle [0,1,8,10],.cycle [0,3,6,10],.cycle [0,1,8,10],.cycle [0,2,13,3],.cycle [0,1,8,10]]
private theorem forgetSlice462x0 : Span (ForgetGoal 462) 0 16 :=
  checked (ok:=forgetOK 462) (start:=0) forgetSound forgetSlice462x0Data (by decide +kernel)

private def forgetSlice462x16Data : List ForgetWitness := [.cycle [0,5,12,9],.cycle [0,1,8,10],.cycle [0,5,12,9],.cycle [0,1,8,10],.cycle [0,3,6,10],.cycle [0,1,8,10],.cycle [0,2,13,3],.cycle [0,1,8,10],.cycle [0,5,12,9],.cycle [0,1,8,10],.cycle [0,2,13,4],.cycle [0,1,8,10],.cycle [0,3,6,10],.cycle [0,1,8,10],.cycle [0,2,13,3],.cycle [0,1,8,10]]
private theorem forgetSlice462x16 : Span (ForgetGoal 462) 16 32 :=
  checked (ok:=forgetOK 462) (start:=16) forgetSound forgetSlice462x16Data (by decide +kernel)

private theorem forgetRow462 : ForgetRow 462 :=
  (splice 16 forgetSlice462x0 forgetSlice462x16)

private def forgetSlice463x0Data : List ForgetWitness := [.low,.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [0,9,12,8,1,3,6,10],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [1,4,13,2,7,6,10,8],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [1,3,13,4],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10]]
private theorem forgetSlice463x0 : Span (ForgetGoal 463) 0 16 :=
  checked (ok:=forgetOK 463) (start:=0) forgetSound forgetSlice463x0Data (by decide +kernel)

private def forgetSlice463x16Data : List ForgetWitness := [.cycle [1,5,12,8],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [1,5,12,8],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [1,5,12,8],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10],.cycle [1,3,13,4],.cycle [0,1,8,10],.cycle [1,2,7,11],.cycle [0,1,8,10]]
private theorem forgetSlice463x16 : Span (ForgetGoal 463) 16 32 :=
  checked (ok:=forgetOK 463) (start:=16) forgetSound forgetSlice463x16Data (by decide +kernel)

private theorem forgetRow463 : ForgetRow 463 :=
  (splice 16 forgetSlice463x0 forgetSlice463x16)

private def forgetSlice464x0Data : List ForgetWitness := [.low,.cycle [0,2,7,6,10,8,12,9],.cycle [1,2,7,11],.cycle [1,2,7,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice464x0 : Span (ForgetGoal 464) 0 16 :=
  checked (ok:=forgetOK 464) (start:=0) forgetSound forgetSlice464x0Data (by decide +kernel)

private def forgetSlice464x16Data : List ForgetWitness := [.cycle [0,9,12,5,2,7,6,10],.cycle [0,2,5,12,8,1,11,9],.cycle [1,2,7,11],.cycle [1,2,7,11],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice464x16 : Span (ForgetGoal 464) 16 32 :=
  checked (ok:=forgetOK 464) (start:=16) forgetSound forgetSlice464x16Data (by decide +kernel)

private theorem forgetRow464 : ForgetRow 464 :=
  (splice 16 forgetSlice464x0 forgetSlice464x16)

private def forgetSlice465x0Data : List ForgetWitness := [.low,.cycle [0,3,6,10],.cycle [0,9,12,8,1,3,6,10],.cycle [0,3,6,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice465x0 : Span (ForgetGoal 465) 0 16 :=
  checked (ok:=forgetOK 465) (start:=0) forgetSound forgetSlice465x0Data (by decide +kernel)

private def forgetSlice465x16Data : List ForgetWitness := [.cycle [1,8,12,5,3,6,7,11],.cycle [0,3,6,10],.cycle [0,9,12,5,3,1,8,10],.cycle [0,3,6,10],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13],.cycle [2,3,13]]
private theorem forgetSlice465x16 : Span (ForgetGoal 465) 16 32 :=
  checked (ok:=forgetOK 465) (start:=16) forgetSound forgetSlice465x16Data (by decide +kernel)

private theorem forgetRow465 : ForgetRow 465 :=
  (splice 16 forgetSlice465x0 forgetSlice465x16)

private def forgetSlice466x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11,9,12,8,10],.low,.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.low,.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice466x0 : Span (ForgetGoal 466) 0 16 :=
  checked (ok:=forgetOK 466) (start:=0) forgetSound forgetSlice466x0Data (by decide +kernel)

private def forgetSlice466x16Data : List ForgetWitness := [.low,.cycle [0,4,5,12,8,1,11,9],.cycle [0,9,12,5,4,1,8,10],.cycle [0,4,1,11,9,12,8,10],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [3,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13],.cycle [2,4,13]]
private theorem forgetSlice466x16 : Span (ForgetGoal 466) 16 32 :=
  checked (ok:=forgetOK 466) (start:=16) forgetSound forgetSlice466x16Data (by decide +kernel)

private theorem forgetRow466 : ForgetRow 466 :=
  (splice 16 forgetSlice466x0 forgetSlice466x16)

private def forgetSlice467x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,12,9],.low,.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9],.low,.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9],.cycle [2,5,3,13],.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9]]
private theorem forgetSlice467x0 : Span (ForgetGoal 467) 0 16 :=
  checked (ok:=forgetOK 467) (start:=0) forgetSound forgetSlice467x0Data (by decide +kernel)

private def forgetSlice467x16Data : List ForgetWitness := [.low,.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9],.cycle [2,5,4,13],.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9],.cycle [3,5,4,13],.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9],.cycle [2,5,3,13],.cycle [0,5,12,9],.cycle [1,5,12,8],.cycle [0,5,12,9]]
private theorem forgetSlice467x16 : Span (ForgetGoal 467) 16 32 :=
  checked (ok:=forgetOK 467) (start:=16) forgetSound forgetSlice467x16Data (by decide +kernel)

private theorem forgetRow467 : ForgetRow 467 :=
  (splice 16 forgetSlice467x0 forgetSlice467x16)

private def forgetSlice468x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,6,7,13,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice468x0 : Span (ForgetGoal 468) 0 16 :=
  checked (ok:=forgetOK 468) (start:=0) forgetSound forgetSlice468x0Data (by decide +kernel)

private def forgetSlice468x16Data : List ForgetWitness := [.cycle [0,5,7,6,12,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,6,7,13,9,1,11],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,8,10],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice468x16 : Span (ForgetGoal 468) 16 32 :=
  checked (ok:=forgetOK 468) (start:=16) forgetSound forgetSlice468x16Data (by decide +kernel)

private theorem forgetRow468 : ForgetRow 468 :=
  (splice 16 forgetSlice468x0 forgetSlice468x16)

private def forgetSlice469x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,8,12,6,7,13,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,8,12,6,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,8,12,6,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice469x0 : Span (ForgetGoal 469) 0 16 :=
  checked (ok:=forgetOK 469) (start:=0) forgetSound forgetSlice469x0Data (by decide +kernel)

private def forgetSlice469x16Data : List ForgetWitness := [.cycle [1,5,7,13,10,8,12,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,8,12,6,7,13,9],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,8,12,6,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [0,10,8,12,6,4,1,11],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice469x16 : Span (ForgetGoal 469) 16 32 :=
  checked (ok:=forgetOK 469) (start:=16) forgetSound forgetSlice469x16Data (by decide +kernel)

private theorem forgetRow469 : ForgetRow 469 :=
  (splice 16 forgetSlice469x0 forgetSlice469x16)

private def forgetSlice470x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,8,12,6,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice470x0 : Span (ForgetGoal 470) 0 16 :=
  checked (ok:=forgetOK 470) (start:=0) forgetSound forgetSlice470x0Data (by decide +kernel)

private def forgetSlice470x16Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [1,9,12,6,7,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,8,12,6,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,10,8,12,6,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice470x16 : Span (ForgetGoal 470) 16 32 :=
  checked (ok:=forgetOK 470) (start:=16) forgetSound forgetSlice470x16Data (by decide +kernel)

private theorem forgetRow470 : ForgetRow 470 :=
  (splice 16 forgetSlice470x0 forgetSlice470x16)

private def forgetSlice471x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.low,.cycle [0,3,8,10],.cycle [1,3,8,12,6,7,13,9],.cycle [0,3,1,11],.cycle [1,9,12,6,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice471x0 : Span (ForgetGoal 471) 0 16 :=
  checked (ok:=forgetOK 471) (start:=0) forgetSound forgetSlice471x0Data (by decide +kernel)

private def forgetSlice471x16Data : List ForgetWitness := [.low,.cycle [0,3,8,10],.cycle [0,10,13,7,5,3,1,11],.cycle [0,3,1,11],.cycle [0,10,13,7,5,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.cycle [3,4,6,7,13,9,12,8],.cycle [0,3,8,10],.cycle [0,10,13,7,5,3,1,11],.cycle [0,3,1,11],.cycle [0,10,13,7,5,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice471x16 : Span (ForgetGoal 471) 16 32 :=
  checked (ok:=forgetOK 471) (start:=16) forgetSound forgetSlice471x16Data (by decide +kernel)

private theorem forgetRow471 : ForgetRow 471 :=
  (splice 16 forgetSlice471x0 forgetSlice471x16)

private def forgetSlice472x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.low,.cycle [0,4,3,8,12,9,1,11],.cycle [0,10,8,12,6,4,1,11],.cycle [0,4,1,11],.cycle [0,10,8,12,6,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice472x0 : Span (ForgetGoal 472) 0 16 :=
  checked (ok:=forgetOK 472) (start:=0) forgetSound forgetSlice472x0Data (by decide +kernel)

private def forgetSlice472x16Data : List ForgetWitness := [.low,.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [0,4,1,11],.cycle [4,5,7,6],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [0,4,1,11],.cycle [4,5,7,6],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice472x16 : Span (ForgetGoal 472) 16 32 :=
  checked (ok:=forgetOK 472) (start:=16) forgetSound forgetSlice472x16Data (by decide +kernel)

private theorem forgetRow472 : ForgetRow 472 :=
  (splice 16 forgetSlice472x0 forgetSlice472x16)

private def forgetSlice473x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.low,.cycle [0,5,3,8,12,9,1,11],.cycle [1,5,7,13,10,8,12,9],.cycle [0,5,1,11],.cycle [1,9,12,6,7,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice473x0 : Span (ForgetGoal 473) 0 16 :=
  checked (ok:=forgetOK 473) (start:=0) forgetSound forgetSlice473x0Data (by decide +kernel)

private def forgetSlice473x16Data : List ForgetWitness := [.low,.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [0,5,1,11],.cycle [4,5,7,6],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [4,5,7,6],.cycle [0,5,1,11],.cycle [4,5,7,6],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice473x16 : Span (ForgetGoal 473) 16 32 :=
  checked (ok:=forgetOK 473) (start:=16) forgetSound forgetSlice473x16Data (by decide +kernel)

private theorem forgetRow473 : ForgetRow 473 :=
  (splice 16 forgetSlice473x0 forgetSlice473x16)

private def forgetSlice474x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,7,12,13,8,3],.low,.low,.low,.cycle [0,1,6,11,9,12,7,2],.low,.cycle [0,1,6,7,12,13,8,3],.cycle [0,2,7,12,9,11,8,3],.cycle [0,1,6,7,12,13,8,3]]
private theorem forgetSlice474x0 : Span (ForgetGoal 474) 0 16 :=
  checked (ok:=forgetOK 474) (start:=0) forgetSound forgetSlice474x0Data (by decide +kernel)

private def forgetSlice474x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,10,5],.low,.cycle [0,1,10,5],.cycle [0,2,7,12,9,11,8,3],.cycle [0,1,10,5],.low,.cycle [0,1,10,5],.cycle [0,4,9,11,6,1,10,5],.cycle [0,1,10,5],.cycle [0,3,8,11,6,1,10,5],.cycle [0,1,10,5],.cycle [0,2,7,12,9,11,8,3],.cycle [0,1,10,5]]
private theorem forgetSlice474x16 : Span (ForgetGoal 474) 16 32 :=
  checked (ok:=forgetOK 474) (start:=16) forgetSound forgetSlice474x16Data (by decide +kernel)

private theorem forgetRow474 : ForgetRow 474 :=
  (splice 16 forgetSlice474x0 forgetSlice474x16)

private def forgetSlice475x0Data : List ForgetWitness := [.low,.iso 32 [0,5,4,2,3,10,1,9,7,8,6,13,11,12],.cycle [1,2,7,6],.cycle [1,2,7,6],.cycle [1,3,8,11,9,12,7,6],.cycle [1,3,8,11,9,12,7,6],.cycle [1,2,7,6],.cycle [1,2,7,6],.cycle [1,4,9,12,13,8,11,6],.cycle [1,4,9,12,13,8,11,6],.cycle [1,2,7,6],.cycle [1,2,7,6],.cycle [1,3,8,11,9,12,7,6],.cycle [1,3,8,11,9,12,7,6],.cycle [1,2,7,6],.cycle [1,2,7,6]]
private theorem forgetSlice475x0 : Span (ForgetGoal 475) 0 16 :=
  checked (ok:=forgetOK 475) (start:=0) forgetSound forgetSlice475x0Data (by decide +kernel)

private def forgetSlice475x16Data : List ForgetWitness := [.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice475x16 : Span (ForgetGoal 475) 16 32 :=
  checked (ok:=forgetOK 475) (start:=16) forgetSound forgetSlice475x16Data (by decide +kernel)

private theorem forgetRow475 : ForgetRow 475 :=
  (splice 16 forgetSlice475x0 forgetSlice475x16)

private def forgetSlice476x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7,6],.low,.cycle [1,6,7,2,3,8,13,10],.cycle [1,2,7,6],.cycle [1,2,7,6],.low,.cycle [2,4,9,11,8,13,12,7],.cycle [1,2,7,6],.cycle [1,2,7,6],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,2,7,6],.cycle [1,2,7,6]]
private theorem forgetSlice476x0 : Span (ForgetGoal 476) 0 16 :=
  checked (ok:=forgetOK 476) (start:=0) forgetSound forgetSlice476x0Data (by decide +kernel)

private def forgetSlice476x16Data : List ForgetWitness := [.low,.cycle [2,5,10,13,8,11,6,7],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,6,11,9,4,2,5,10],.cycle [1,6,11,9,4,2,5,10],.cycle [1,2,5,10],.cycle [1,2,5,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,2,5,10],.cycle [1,2,5,10]]
private theorem forgetSlice476x16 : Span (ForgetGoal 476) 16 32 :=
  checked (ok:=forgetOK 476) (start:=16) forgetSound forgetSlice476x16Data (by decide +kernel)

private theorem forgetRow476 : ForgetRow 476 :=
  (splice 16 forgetSlice476x0 forgetSlice476x16)

private def forgetSlice477x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,11,9,12,7,6],.low,.cycle [1,6,7,2,3,8,13,10],.cycle [1,3,2,7,12,9,11,6],.cycle [1,3,2,7,12,9,11,6],.low,.cycle [3,4,9,12,7,6,11,8],.cycle [1,3,4,9,11,8,13,10],.cycle [1,3,4,9,11,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,3,2,7,12,9,11,6],.cycle [1,3,2,7,12,9,11,6]]
private theorem forgetSlice477x0 : Span (ForgetGoal 477) 0 16 :=
  checked (ok:=forgetOK 477) (start:=0) forgetSound forgetSlice477x0Data (by decide +kernel)

private def forgetSlice477x16Data : List ForgetWitness := [.low,.cycle [3,5,10,13,12,9,11,8],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [1,6,11,9,4,3,5,10],.cycle [1,6,11,9,4,3,5,10],.cycle [1,3,5,10],.cycle [1,3,5,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,6,7,2,3,8,13,10],.cycle [1,3,5,10],.cycle [1,3,5,10]]
private theorem forgetSlice477x16 : Span (ForgetGoal 477) 16 32 :=
  checked (ok:=forgetOK 477) (start:=16) forgetSound forgetSlice477x16Data (by decide +kernel)

private theorem forgetRow477 : ForgetRow 477 :=
  (splice 16 forgetSlice477x0 forgetSlice477x16)

private def forgetSlice478x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,12,13,8,11,6],.low,.cycle [2,4,9,11,8,13,12,7],.cycle [1,4,2,7,12,9,11,6],.cycle [1,4,2,7,12,9,11,6],.low,.cycle [3,4,9,12,7,6,11,8],.cycle [1,4,3,8,13,12,7,6],.cycle [1,4,3,8,13,12,7,6],.cycle [2,4,3,8,11,9,12,7],.cycle [2,4,3,8,11,9,12,7],.cycle [1,4,2,7,12,9,11,6],.cycle [1,4,2,7,12,9,11,6]]
private theorem forgetSlice478x0 : Span (ForgetGoal 478) 0 16 :=
  checked (ok:=forgetOK 478) (start:=0) forgetSound forgetSlice478x0Data (by decide +kernel)

private def forgetSlice478x16Data : List ForgetWitness := [.low,.cycle [1,6,7,12,9,4,5,10],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,4,5,10],.cycle [1,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,4,5,10],.cycle [1,4,5,10]]
private theorem forgetSlice478x16 : Span (ForgetGoal 478) 16 32 :=
  checked (ok:=forgetOK 478) (start:=16) forgetSound forgetSlice478x16Data (by decide +kernel)

private theorem forgetRow478 : ForgetRow 478 :=
  (splice 16 forgetSlice478x0 forgetSlice478x16)

private def forgetSlice479x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10],.low,.cycle [2,5,10,13,8,11,6,7],.cycle [1,5,10],.cycle [1,5,10],.low,.cycle [3,5,10,13,12,9,11,8],.cycle [1,5,10],.cycle [1,5,10],.cycle [2,5,3,8,11,9,12,7],.cycle [2,5,3,8,11,9,12,7],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice479x0 : Span (ForgetGoal 479) 0 16 :=
  checked (ok:=forgetOK 479) (start:=0) forgetSound forgetSlice479x0Data (by decide +kernel)

private def forgetSlice479x16Data : List ForgetWitness := [.low,.cycle [1,6,7,12,9,4,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,6,7,12,9,4,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice479x16 : Span (ForgetGoal 479) 16 32 :=
  checked (ok:=forgetOK 479) (start:=16) forgetSound forgetSlice479x16Data (by decide +kernel)

private theorem forgetRow479 : ForgetRow 479 :=
  (splice 16 forgetSlice479x0 forgetSlice479x16)

theorem forgetGroup432 : Span ForgetRow 432 480 :=
  (splice 456 (splice 444 (splice 438 (splice 435 (splice 433 (rowUnit 432 forgetRow432) (splice 434 (rowUnit 433 forgetRow433) (rowUnit 434 forgetRow434))) (splice 436 (rowUnit 435 forgetRow435) (splice 437 (rowUnit 436 forgetRow436) (rowUnit 437 forgetRow437)))) (splice 441 (splice 439 (rowUnit 438 forgetRow438) (splice 440 (rowUnit 439 forgetRow439) (rowUnit 440 forgetRow440))) (splice 442 (rowUnit 441 forgetRow441) (splice 443 (rowUnit 442 forgetRow442) (rowUnit 443 forgetRow443))))) (splice 450 (splice 447 (splice 445 (rowUnit 444 forgetRow444) (splice 446 (rowUnit 445 forgetRow445) (rowUnit 446 forgetRow446))) (splice 448 (rowUnit 447 forgetRow447) (splice 449 (rowUnit 448 forgetRow448) (rowUnit 449 forgetRow449)))) (splice 453 (splice 451 (rowUnit 450 forgetRow450) (splice 452 (rowUnit 451 forgetRow451) (rowUnit 452 forgetRow452))) (splice 454 (rowUnit 453 forgetRow453) (splice 455 (rowUnit 454 forgetRow454) (rowUnit 455 forgetRow455)))))) (splice 468 (splice 462 (splice 459 (splice 457 (rowUnit 456 forgetRow456) (splice 458 (rowUnit 457 forgetRow457) (rowUnit 458 forgetRow458))) (splice 460 (rowUnit 459 forgetRow459) (splice 461 (rowUnit 460 forgetRow460) (rowUnit 461 forgetRow461)))) (splice 465 (splice 463 (rowUnit 462 forgetRow462) (splice 464 (rowUnit 463 forgetRow463) (rowUnit 464 forgetRow464))) (splice 466 (rowUnit 465 forgetRow465) (splice 467 (rowUnit 466 forgetRow466) (rowUnit 467 forgetRow467))))) (splice 474 (splice 471 (splice 469 (rowUnit 468 forgetRow468) (splice 470 (rowUnit 469 forgetRow469) (rowUnit 470 forgetRow470))) (splice 472 (rowUnit 471 forgetRow471) (splice 473 (rowUnit 472 forgetRow472) (rowUnit 473 forgetRow473)))) (splice 477 (splice 475 (rowUnit 474 forgetRow474) (splice 476 (rowUnit 475 forgetRow475) (rowUnit 476 forgetRow476))) (splice 478 (rowUnit 477 forgetRow477) (splice 479 (rowUnit 478 forgetRow478) (rowUnit 479 forgetRow479)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
