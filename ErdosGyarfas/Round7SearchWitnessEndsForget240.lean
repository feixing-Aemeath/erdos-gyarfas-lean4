import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice240x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,2],.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,6,10,2,9,7,4],.cycle [0,2,9,1,6,8,7,4],.cycle [0,1,9,2]]
private theorem forgetSlice240x0 : Span (ForgetGoal 240) 0 16 :=
  checked (ok:=forgetOK 240) (start:=0) forgetSound forgetSlice240x0Data (by decide +kernel)

private def forgetSlice240x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,9,2,10,6,8,3],.cycle [0,2,10,5],.cycle [0,1,9,2],.low,.cycle [0,1,6,10,2,9,7,4],.cycle [0,2,10,5],.cycle [0,1,9,2],.cycle [0,3,8,6,1,9,7,4],.cycle [0,1,6,10,2,9,7,4],.cycle [0,2,10,5],.cycle [0,1,9,2]]
private theorem forgetSlice240x16 : Span (ForgetGoal 240) 16 32 :=
  checked (ok:=forgetOK 240) (start:=16) forgetSound forgetSlice240x16Data (by decide +kernel)

private theorem forgetRow240 : ForgetRow 240 :=
  (splice 16 forgetSlice240x0 forgetSlice240x16)

private def forgetSlice241x0Data : List ForgetWitness := [.low,.iso 20 [2,5,4,0,3,9,1,8,7,10,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice241x0 : Span (ForgetGoal 241) 0 16 :=
  checked (ok:=forgetOK 241) (start:=0) forgetSound forgetSlice241x0Data (by decide +kernel)

private def forgetSlice241x16Data : List ForgetWitness := [.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice241x16 : Span (ForgetGoal 241) 16 32 :=
  checked (ok:=forgetOK 241) (start:=16) forgetSound forgetSlice241x16Data (by decide +kernel)

private theorem forgetRow241 : ForgetRow 241 :=
  (splice 16 forgetSlice241x0 forgetSlice241x16)

private def forgetSlice242x0Data : List ForgetWitness := [.low,.iso 22 [1,3,5,4,0,6,9,2,7,8,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,6,10,2,3,8,7,9],.cycle [1,6,10,2,3,8,7,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,7,9],.cycle [2,4,7,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,7,9],.cycle [2,4,7,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice242x0 : Span (ForgetGoal 242) 0 16 :=
  checked (ok:=forgetOK 242) (start:=0) forgetSound forgetSlice242x0Data (by decide +kernel)

private def forgetSlice242x16Data : List ForgetWitness := [.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice242x16 : Span (ForgetGoal 242) 16 32 :=
  checked (ok:=forgetOK 242) (start:=16) forgetSound forgetSlice242x16Data (by decide +kernel)

private theorem forgetRow242 : ForgetRow 242 :=
  (splice 16 forgetSlice242x0 forgetSlice242x16)

private def forgetSlice243x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,6],.low,.cycle [1,6,10,2,3,8,7,9],.cycle [1,3,2,9],.cycle [1,3,2,9],.low,.cycle [3,4,7,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [3,4,7,8],.cycle [3,4,7,8],.cycle [1,3,2,9],.cycle [1,3,2,9]]
private theorem forgetSlice243x0 : Span (ForgetGoal 243) 0 16 :=
  checked (ok:=forgetOK 243) (start:=0) forgetSound forgetSlice243x0Data (by decide +kernel)

private def forgetSlice243x16Data : List ForgetWitness := [.low,.cycle [1,6,8,3,5,10,2,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,2,9],.cycle [1,3,2,9],.cycle [3,4,7,8],.cycle [3,4,7,8],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,2,9],.cycle [1,3,2,9]]
private theorem forgetSlice243x16 : Span (ForgetGoal 243) 16 32 :=
  checked (ok:=forgetOK 243) (start:=16) forgetSound forgetSlice243x16Data (by decide +kernel)

private theorem forgetRow243 : ForgetRow 243 :=
  (splice 16 forgetSlice243x0 forgetSlice243x16)

private def forgetSlice244x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7,9],.low,.cycle [2,4,7,9],.cycle [1,4,2,9],.cycle [1,4,2,9],.low,.cycle [3,4,7,8],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [2,4,7,9],.cycle [2,4,7,9],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice244x0 : Span (ForgetGoal 244) 0 16 :=
  checked (ok:=forgetOK 244) (start:=0) forgetSound forgetSlice244x0Data (by decide +kernel)

private def forgetSlice244x16Data : List ForgetWitness := [.low,.iso 17 [5,2,1,0,3,6,8,9,10,4,7],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,2,9],.cycle [1,4,2,9],.cycle [3,4,7,8],.cycle [3,4,7,8],.cycle [1,4,7,9],.cycle [1,4,7,9],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,2,9],.cycle [1,4,2,9]]
private theorem forgetSlice244x16 : Span (ForgetGoal 244) 16 32 :=
  checked (ok:=forgetOK 244) (start:=16) forgetSound forgetSlice244x16Data (by decide +kernel)

private theorem forgetRow244 : ForgetRow 244 :=
  (splice 16 forgetSlice244x0 forgetSlice244x16)

private def forgetSlice245x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,6],.low,.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.low,.cycle [1,6,8,3,5,10,2,9],.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice245x0 : Span (ForgetGoal 245) 0 16 :=
  checked (ok:=forgetOK 245) (start:=0) forgetSound forgetSlice245x0Data (by decide +kernel)

private def forgetSlice245x16Data : List ForgetWitness := [.low,.iso 18 [4,1,2,0,3,6,7,10,8,5,9],.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,6,8,3,5,4,7,9],.cycle [1,6,8,3,5,4,7,9],.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice245x16 : Span (ForgetGoal 245) 16 32 :=
  checked (ok:=forgetOK 245) (start:=16) forgetSound forgetSlice245x16Data (by decide +kernel)

private theorem forgetRow245 : ForgetRow 245 :=
  (splice 16 forgetSlice245x0 forgetSlice245x16)

private def forgetSlice246x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,10,2,7,8,3],.low,.low,.low,.cycle [0,1,9,4],.low,.cycle [0,1,9,4],.cycle [0,2,7,8,6,1,9,4],.cycle [0,1,9,4]]
private theorem forgetSlice246x0 : Span (ForgetGoal 246) 0 16 :=
  checked (ok:=forgetOK 246) (start:=0) forgetSound forgetSlice246x0Data (by decide +kernel)

private def forgetSlice246x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,10,5],.low,.cycle [0,1,6,8,7,2,10,5],.cycle [0,2,10,5],.cycle [0,2,10,5],.low,.cycle [0,1,9,4],.cycle [0,2,10,5],.cycle [0,1,9,4],.cycle [0,4,9,7,8,6,10,5],.cycle [0,1,9,4],.cycle [0,2,10,5],.cycle [0,1,9,4]]
private theorem forgetSlice246x16 : Span (ForgetGoal 246) 16 32 :=
  checked (ok:=forgetOK 246) (start:=16) forgetSound forgetSlice246x16Data (by decide +kernel)

private theorem forgetRow246 : ForgetRow 246 :=
  (splice 16 forgetSlice246x0 forgetSlice246x16)

private def forgetSlice247x0Data : List ForgetWitness := [.low,.iso 20 [2,5,4,3,0,7,8,1,9,10,6],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice247x0 : Span (ForgetGoal 247) 0 16 :=
  checked (ok:=forgetOK 247) (start:=0) forgetSound forgetSlice247x0Data (by decide +kernel)

private def forgetSlice247x16Data : List ForgetWitness := [.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice247x16 : Span (ForgetGoal 247) 16 32 :=
  checked (ok:=forgetOK 247) (start:=16) forgetSound forgetSlice247x16Data (by decide +kernel)

private theorem forgetRow247 : ForgetRow 247 :=
  (splice 16 forgetSlice247x0 forgetSlice247x16)

private def forgetSlice248x0Data : List ForgetWitness := [.low,.iso 20 [1,4,5,3,0,6,8,2,10,9,7],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [2,3,8,7],.cycle [2,3,8,7],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [2,4,9,7],.cycle [2,4,9,7],.cycle [1,2,4,9],.cycle [1,2,4,9],.cycle [2,3,8,7],.cycle [2,3,8,7],.cycle [1,2,4,9],.cycle [1,2,4,9]]
private theorem forgetSlice248x0 : Span (ForgetGoal 248) 0 16 :=
  checked (ok:=forgetOK 248) (start:=0) forgetSound forgetSlice248x0Data (by decide +kernel)

private def forgetSlice248x16Data : List ForgetWitness := [.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice248x16 : Span (ForgetGoal 248) 16 32 :=
  checked (ok:=forgetOK 248) (start:=16) forgetSound forgetSlice248x16Data (by decide +kernel)

private theorem forgetRow248 : ForgetRow 248 :=
  (splice 16 forgetSlice248x0 forgetSlice248x16)

private def forgetSlice249x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8,6],.low,.cycle [2,3,8,7],.cycle [1,3,8,6],.cycle [1,3,8,6],.low,.cycle [2,7,9,4,3,8,6,10],.cycle [1,3,4,9],.cycle [1,3,4,9],.cycle [2,3,8,7],.cycle [2,3,8,7],.cycle [1,3,4,9],.cycle [1,3,4,9]]
private theorem forgetSlice249x0 : Span (ForgetGoal 249) 0 16 :=
  checked (ok:=forgetOK 249) (start:=0) forgetSound forgetSlice249x0Data (by decide +kernel)

private def forgetSlice249x16Data : List ForgetWitness := [.low,.cycle [1,6,10,5,3,8,7,9],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,8,6],.cycle [1,3,8,6],.cycle [1,6,10,5,3,8,7,9],.cycle [1,6,10,5,3,8,7,9],.cycle [1,3,4,9],.cycle [1,3,4,9],.cycle [2,3,5,10],.cycle [2,3,5,10],.cycle [1,3,4,9],.cycle [1,3,4,9]]
private theorem forgetSlice249x16 : Span (ForgetGoal 249) 16 32 :=
  checked (ok:=forgetOK 249) (start:=16) forgetSound forgetSlice249x16Data (by decide +kernel)

private theorem forgetRow249 : ForgetRow 249 :=
  (splice 16 forgetSlice249x0 forgetSlice249x16)

private def forgetSlice250x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9],.low,.cycle [2,4,9,7],.cycle [1,4,9],.cycle [1,4,9],.low,.cycle [2,7,9,4,3,8,6,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,4,9,7],.cycle [2,4,9,7],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice250x0 : Span (ForgetGoal 250) 0 16 :=
  checked (ok:=forgetOK 250) (start:=0) forgetSound forgetSlice250x0Data (by decide +kernel)

private def forgetSlice250x16Data : List ForgetWitness := [.low,.iso 19 [1,5,2,0,3,7,9,6,8,4,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,7,9,4,3,8,6,10],.cycle [2,7,9,4,3,8,6,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,4,5,10],.cycle [2,4,5,10],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice250x16 : Span (ForgetGoal 250) 16 32 :=
  checked (ok:=forgetOK 250) (start:=16) forgetSound forgetSlice250x16Data (by decide +kernel)

private theorem forgetRow250 : ForgetRow 250 :=
  (splice 16 forgetSlice250x0 forgetSlice250x16)

private def forgetSlice251x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,10,6],.low,.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.low,.cycle [1,6,10,5,3,8,7,9],.cycle [1,5,10,6],.cycle [1,5,10,6],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice251x0 : Span (ForgetGoal 251) 0 16 :=
  checked (ok:=forgetOK 251) (start:=0) forgetSound forgetSlice251x0Data (by decide +kernel)

private def forgetSlice251x16Data : List ForgetWitness := [.low,.iso 19 [2,4,1,0,3,6,10,7,8,5,9],.cycle [1,5,4,9],.cycle [1,5,4,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [1,6,10,5,3,8,7,9],.cycle [1,6,10,5,3,8,7,9],.cycle [1,5,4,9],.cycle [1,5,4,9],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10],.cycle [2,5,10]]
private theorem forgetSlice251x16 : Span (ForgetGoal 251) 16 32 :=
  checked (ok:=forgetOK 251) (start:=16) forgetSound forgetSlice251x16Data (by decide +kernel)

private theorem forgetRow251 : ForgetRow 251 :=
  (splice 16 forgetSlice251x0 forgetSlice251x16)

private def forgetSlice252x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,10,8,6,7,9,3],.low,.low,.low,.cycle [0,1,6,7,9,10,8,4],.low,.cycle [0,1,6,7,9,10,8,4],.cycle [0,2,10,8,6,7,9,3],.cycle [0,1,6,7,9,10,8,4]]
private theorem forgetSlice252x0 : Span (ForgetGoal 252) 0 16 :=
  checked (ok:=forgetOK 252) (start:=0) forgetSound forgetSlice252x0Data (by decide +kernel)

private def forgetSlice252x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,8,10,9,7,5],.low,.cycle [0,1,6,8,10,9,7,5],.cycle [0,2,10,8,6,7,9,3],.cycle [0,1,6,8,10,9,7,5],.low,.cycle [0,1,6,7,9,10,8,4],.cycle [0,2,10,9,7,6,8,4],.cycle [0,1,6,7,9,10,8,4],.cycle [0,3,9,10,8,6,7,5],.cycle [0,1,6,7,9,10,8,4],.cycle [0,2,10,8,6,7,9,3],.cycle [0,1,6,7,9,10,8,4]]
private theorem forgetSlice252x16 : Span (ForgetGoal 252) 16 32 :=
  checked (ok:=forgetOK 252) (start:=16) forgetSound forgetSlice252x16Data (by decide +kernel)

private theorem forgetRow252 : ForgetRow 252 :=
  (splice 16 forgetSlice252x0 forgetSlice252x16)

private def forgetSlice253x0Data : List ForgetWitness := [.low,.low,.low,.iso 20 [2,0,3,4,5,10,8,7,9,1,6],.low,.iso 20 [3,0,2,5,4,9,7,8,10,1,6],.cycle [1,2,10,8,6,7,9,3],.cycle [1,2,10,8,6,7,9,3],.low,.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice253x0 : Span (ForgetGoal 253) 0 16 :=
  checked (ok:=forgetOK 253) (start:=0) forgetSound forgetSlice253x0Data (by decide +kernel)

private def forgetSlice253x16Data : List ForgetWitness := [.low,.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice253x16 : Span (ForgetGoal 253) 16 32 :=
  checked (ok:=forgetOK 253) (start:=16) forgetSound forgetSlice253x16Data (by decide +kernel)

private theorem forgetRow253 : ForgetRow 253 :=
  (splice 16 forgetSlice253x0 forgetSlice253x16)

private def forgetSlice254x0Data : List ForgetWitness := [.low,.low,.low,.iso 20 [1,0,5,4,3,6,8,9,7,2,10],.low,.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.low,.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10]]
private theorem forgetSlice254x0 : Span (ForgetGoal 254) 0 16 :=
  checked (ok:=forgetOK 254) (start:=0) forgetSound forgetSlice254x0Data (by decide +kernel)

private def forgetSlice254x16Data : List ForgetWitness := [.low,.iso 20 [5,0,1,3,4,7,9,8,6,2,10],.cycle [1,2,5,7,9,10,8,6],.cycle [1,2,5,7,9,10,8,6],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10]]
private theorem forgetSlice254x16 : Span (ForgetGoal 254) 16 32 :=
  checked (ok:=forgetOK 254) (start:=16) forgetSound forgetSlice254x16Data (by decide +kernel)

private theorem forgetRow254 : ForgetRow 254 :=
  (splice 16 forgetSlice254x0 forgetSlice254x16)

private def forgetSlice255x0Data : List ForgetWitness := [.low,.low,.low,.iso 20 [1,0,4,5,2,6,7,10,8,3,9],.low,.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.low,.iso 20 [4,0,1,2,5,8,10,7,6,3,9],.cycle [1,3,4,8,10,9,7,6],.cycle [1,3,4,8,10,9,7,6],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10]]
private theorem forgetSlice255x0 : Span (ForgetGoal 255) 0 16 :=
  checked (ok:=forgetOK 255) (start:=0) forgetSound forgetSlice255x0Data (by decide +kernel)

private def forgetSlice255x16Data : List ForgetWitness := [.low,.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [2,3,9,10]]
private theorem forgetSlice255x16 : Span (ForgetGoal 255) 16 32 :=
  checked (ok:=forgetOK 255) (start:=16) forgetSound forgetSlice255x16Data (by decide +kernel)

private theorem forgetRow255 : ForgetRow 255 :=
  (splice 16 forgetSlice255x0 forgetSlice255x16)

private def forgetSlice256x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [2,4,8,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.low,.iso 20 [3,0,5,2,1,9,10,6,7,4,8],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice256x0 : Span (ForgetGoal 256) 0 16 :=
  checked (ok:=forgetOK 256) (start:=0) forgetSound forgetSlice256x0Data (by decide +kernel)

private def forgetSlice256x16Data : List ForgetWitness := [.low,.iso 20 [5,0,3,1,2,7,6,10,9,4,8],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [3,4,5,7,6,8,10,9],.cycle [3,4,5,7,6,8,10,9],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,8,10],.cycle [2,4,8,10],.cycle [1,4,8,6],.cycle [1,4,8,6]]
private theorem forgetSlice256x16 : Span (ForgetGoal 256) 16 32 :=
  checked (ok:=forgetOK 256) (start:=16) forgetSound forgetSlice256x16Data (by decide +kernel)

private theorem forgetRow256 : ForgetRow 256 :=
  (splice 16 forgetSlice256x0 forgetSlice256x16)

private def forgetSlice257x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7,6],.low,.iso 20 [2,0,4,3,1,10,9,6,8,5,7],.cycle [1,5,7,6],.cycle [1,5,7,6],.low,.cycle [3,5,7,9],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [1,5,7,6],.cycle [1,5,7,6]]
private theorem forgetSlice257x0 : Span (ForgetGoal 257) 0 16 :=
  checked (ok:=forgetOK 257) (start:=0) forgetSound forgetSlice257x0Data (by decide +kernel)

private def forgetSlice257x16Data : List ForgetWitness := [.low,.iso 20 [4,0,2,1,3,8,6,9,10,5,7],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [2,5,4,8,6,7,9,10],.cycle [2,5,4,8,6,7,9,10],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [3,5,7,9],.cycle [3,5,7,9],.cycle [1,5,7,6],.cycle [1,5,7,6]]
private theorem forgetSlice257x16 : Span (ForgetGoal 257) 16 32 :=
  checked (ok:=forgetOK 257) (start:=16) forgetSound forgetSlice257x16Data (by decide +kernel)

private theorem forgetRow257 : ForgetRow 257 :=
  (splice 16 forgetSlice257x0 forgetSlice257x16)

private def forgetSlice258x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [0,2,8,6],.cycle [0,1,8,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,4,9,11,7,2,8,6],.cycle [0,1,8,6],.cycle [0,2,8,6],.cycle [0,1,8,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10]]
private theorem forgetSlice258x0 : Span (ForgetGoal 258) 0 16 :=
  checked (ok:=forgetOK 258) (start:=0) forgetSound forgetSlice258x0Data (by decide +kernel)

private def forgetSlice258x16Data : List ForgetWitness := [.cycle [0,5,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10]]
private theorem forgetSlice258x16 : Span (ForgetGoal 258) 16 32 :=
  checked (ok:=forgetOK 258) (start:=16) forgetSound forgetSlice258x16Data (by decide +kernel)

private theorem forgetRow258 : ForgetRow 258 :=
  (splice 16 forgetSlice258x0 forgetSlice258x16)

private def forgetSlice259x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,7,2,8,6,11,9],.cycle [0,1,3,10],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice259x0 : Span (ForgetGoal 259) 0 16 :=
  checked (ok:=forgetOK 259) (start:=0) forgetSound forgetSlice259x0Data (by decide +kernel)

private def forgetSlice259x16Data : List ForgetWitness := [.cycle [1,5,10,3,7,11,6,8],.cycle [0,1,5,10],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,10,5],.cycle [0,1,3,10],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,4,9],.cycle [1,4,9],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice259x16 : Span (ForgetGoal 259) 16 32 :=
  checked (ok:=forgetOK 259) (start:=16) forgetSound forgetSlice259x16Data (by decide +kernel)

private theorem forgetRow259 : ForgetRow 259 :=
  (splice 16 forgetSlice259x0 forgetSlice259x16)

private def forgetSlice260x0Data : List ForgetWitness := [.low,.cycle [0,2,8,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,8,6,11,7,2,4,9],.cycle [0,2,8,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice260x0 : Span (ForgetGoal 260) 0 16 :=
  checked (ok:=forgetOK 260) (start:=0) forgetSound forgetSlice260x0Data (by decide +kernel)

private def forgetSlice260x16Data : List ForgetWitness := [.cycle [2,5,10,3,7,11,6,8],.cycle [0,2,5,10],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [0,6,11,9,4,2,5,10],.cycle [0,2,5,10],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice260x16 : Span (ForgetGoal 260) 16 32 :=
  checked (ok:=forgetOK 260) (start:=16) forgetSound forgetSlice260x16Data (by decide +kernel)

private theorem forgetRow260 : ForgetRow 260 :=
  (splice 16 forgetSlice260x0 forgetSlice260x16)

private def forgetSlice261x0Data : List ForgetWitness := [.low,.cycle [0,3,10],.cycle [1,3,7,2,8,6,11,9],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [0,6,8,1,9,4,3,10],.cycle [0,3,10],.cycle [1,3,4,9],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10]]
private theorem forgetSlice261x0 : Span (ForgetGoal 261) 0 16 :=
  checked (ok:=forgetOK 261) (start:=0) forgetSound forgetSlice261x0Data (by decide +kernel)

private def forgetSlice261x16Data : List ForgetWitness := [.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10],.cycle [2,3,7],.cycle [0,3,10]]
private theorem forgetSlice261x16 : Span (ForgetGoal 261) 16 32 :=
  checked (ok:=forgetOK 261) (start:=16) forgetSound forgetSlice261x16Data (by decide +kernel)

private theorem forgetRow261 : ForgetRow 261 :=
  (splice 16 forgetSlice261x0 forgetSlice261x16)

private def forgetSlice262x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9],.low,.cycle [0,4,2,8,1,9,11,6],.cycle [1,4,9],.cycle [1,4,9],.low,.cycle [0,4,3,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,4,3,7],.cycle [0,4,3,10],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice262x0 : Span (ForgetGoal 262) 0 16 :=
  checked (ok:=forgetOK 262) (start:=0) forgetSound forgetSlice262x0Data (by decide +kernel)

private def forgetSlice262x16Data : List ForgetWitness := [.low,.cycle [0,4,5,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [0,6,8,1,9,4,5,10],.cycle [0,4,5,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [3,4,5,10],.cycle [0,4,3,10],.cycle [1,4,9],.cycle [1,4,9],.cycle [2,4,3,7],.cycle [0,4,3,10],.cycle [1,4,9],.cycle [1,4,9]]
private theorem forgetSlice262x16 : Span (ForgetGoal 262) 16 32 :=
  checked (ok:=forgetOK 262) (start:=16) forgetSound forgetSlice262x16Data (by decide +kernel)

private theorem forgetRow262 : ForgetRow 262 :=
  (splice 16 forgetSlice262x0 forgetSlice262x16)

private def forgetSlice263x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,10],.low,.cycle [0,5,10],.cycle [1,5,2,8],.cycle [0,5,10],.low,.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10]]
private theorem forgetSlice263x0 : Span (ForgetGoal 263) 0 16 :=
  checked (ok:=forgetOK 263) (start:=0) forgetSound forgetSlice263x0Data (by decide +kernel)

private def forgetSlice263x16Data : List ForgetWitness := [.low,.cycle [0,5,10],.cycle [1,5,4,9],.cycle [0,5,10],.cycle [0,6,8,1,9,4,5,10],.cycle [0,5,10],.cycle [1,5,2,8],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10]]
private theorem forgetSlice263x16 : Span (ForgetGoal 263) 16 32 :=
  checked (ok:=forgetOK 263) (start:=16) forgetSound forgetSlice263x16Data (by decide +kernel)

private theorem forgetRow263 : ForgetRow 263 :=
  (splice 16 forgetSlice263x0 forgetSlice263x16)

private def forgetSlice264x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,8,6],.cycle [0,1,11],.cycle [0,3,7,6],.cycle [0,1,11],.cycle [0,2,8,6],.cycle [0,1,11],.cycle [0,4,9,2,8,10,1,11],.cycle [0,1,11],.cycle [0,2,8,6],.cycle [0,1,11],.cycle [0,3,7,6],.cycle [0,1,11],.cycle [0,2,8,6],.cycle [0,1,11]]
private theorem forgetSlice264x0 : Span (ForgetGoal 264) 0 16 :=
  checked (ok:=forgetOK 264) (start:=0) forgetSound forgetSlice264x0Data (by decide +kernel)

private def forgetSlice264x16Data : List ForgetWitness := [.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11],.cycle [0,5,11],.cycle [0,1,11]]
private theorem forgetSlice264x16 : Span (ForgetGoal 264) 16 32 :=
  checked (ok:=forgetOK 264) (start:=16) forgetSound forgetSlice264x16Data (by decide +kernel)

private theorem forgetRow264 : ForgetRow 264 :=
  (splice 16 forgetSlice264x0 forgetSlice264x16)

private def forgetSlice265x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,8,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [0,6,8,2,9,4,1,11],.cycle [0,1,11],.cycle [1,2,8,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11]]
private theorem forgetSlice265x0 : Span (ForgetGoal 265) 0 16 :=
  checked (ok:=forgetOK 265) (start:=0) forgetSound forgetSlice265x0Data (by decide +kernel)

private def forgetSlice265x16Data : List ForgetWitness := [.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,5,11],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11],.cycle [1,3,10],.cycle [0,1,11]]
private theorem forgetSlice265x16 : Span (ForgetGoal 265) 16 32 :=
  checked (ok:=forgetOK 265) (start:=16) forgetSound forgetSlice265x16Data (by decide +kernel)

private theorem forgetRow265 : ForgetRow 265 :=
  (splice 16 forgetSlice265x0 forgetSlice265x16)

private def forgetSlice266x0Data : List ForgetWitness := [.low,.cycle [0,2,8,6],.cycle [1,2,8,10],.cycle [0,2,1,11],.cycle [2,3,7,9],.cycle [0,2,8,6],.cycle [1,2,3,10],.cycle [0,2,1,11],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9]]
private theorem forgetSlice266x0 : Span (ForgetGoal 266) 0 16 :=
  checked (ok:=forgetOK 266) (start:=0) forgetSound forgetSlice266x0Data (by decide +kernel)

private def forgetSlice266x16Data : List ForgetWitness := [.cycle [1,10,3,7,9,2,5,11],.cycle [0,2,5,11],.cycle [1,2,5,11],.cycle [0,2,1,11],.cycle [2,3,7,9],.cycle [0,2,5,11],.cycle [1,2,3,10],.cycle [0,2,1,11],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9]]
private theorem forgetSlice266x16 : Span (ForgetGoal 266) 16 32 :=
  checked (ok:=forgetOK 266) (start:=16) forgetSound forgetSlice266x16Data (by decide +kernel)

private theorem forgetRow266 : ForgetRow 266 :=
  (splice 16 forgetSlice266x0 forgetSlice266x16)

private def forgetSlice267x0Data : List ForgetWitness := [.low,.cycle [0,3,7,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,7,9],.cycle [0,3,7,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,9,7],.cycle [0,3,7,6],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,4,9],.cycle [0,3,7,6],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice267x0 : Span (ForgetGoal 267) 0 16 :=
  checked (ok:=forgetOK 267) (start:=0) forgetSound forgetSlice267x0Data (by decide +kernel)

private def forgetSlice267x16Data : List ForgetWitness := [.cycle [1,10,8,6,7,3,5,11],.cycle [0,3,5,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,7,9],.cycle [0,3,5,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [3,4,9,7],.cycle [0,3,5,11],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,4,9],.cycle [0,3,5,11],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice267x16 : Span (ForgetGoal 267) 16 32 :=
  checked (ok:=forgetOK 267) (start:=16) forgetSound forgetSlice267x16Data (by decide +kernel)

private theorem forgetRow267 : ForgetRow 267 :=
  (splice 16 forgetSlice267x0 forgetSlice267x16)

private def forgetSlice268x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.low,.cycle [3,4,9,7],.cycle [1,4,3,10],.cycle [0,4,1,11],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9]]
private theorem forgetSlice268x0 : Span (ForgetGoal 268) 0 16 :=
  checked (ok:=forgetOK 268) (start:=0) forgetSound forgetSlice268x0Data (by decide +kernel)

private def forgetSlice268x16Data : List ForgetWitness := [.low,.cycle [0,4,5,11],.cycle [1,4,5,11],.cycle [0,4,1,11],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [3,4,9,7],.cycle [0,4,5,11],.cycle [1,4,3,10],.cycle [0,4,1,11],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9],.cycle [2,4,9]]
private theorem forgetSlice268x16 : Span (ForgetGoal 268) 16 32 :=
  checked (ok:=forgetOK 268) (start:=16) forgetSound forgetSlice268x16Data (by decide +kernel)

private theorem forgetRow268 : ForgetRow 268 :=
  (splice 16 forgetSlice268x0 forgetSlice268x16)

private def forgetSlice269x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,11],.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [1,10,3,7,9,2,5,11],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11]]
private theorem forgetSlice269x0 : Span (ForgetGoal 269) 0 16 :=
  checked (ok:=forgetOK 269) (start:=0) forgetSound forgetSlice269x0Data (by decide +kernel)

private def forgetSlice269x16Data : List ForgetWitness := [.low,.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [2,5,4,9],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [0,6,8,2,9,4,5,11],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11],.cycle [2,5,4,9],.cycle [0,5,11],.cycle [1,5,11],.cycle [0,5,11]]
private theorem forgetSlice269x16 : Span (ForgetGoal 269) 16 32 :=
  checked (ok:=forgetOK 269) (start:=16) forgetSound forgetSlice269x16Data (by decide +kernel)

private theorem forgetRow269 : ForgetRow 269 :=
  (splice 16 forgetSlice269x0 forgetSlice269x16)

private def forgetSlice270x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,10,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,8,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,10,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice270x0 : Span (ForgetGoal 270) 0 16 :=
  checked (ok:=forgetOK 270) (start:=0) forgetSound forgetSlice270x0Data (by decide +kernel)

private def forgetSlice270x16Data : List ForgetWitness := [.iso 23 [5,1,2,3,4,9,7,0,10,8,11,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,10,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,4,8,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11],.cycle [0,3,10,6],.cycle [0,1,11],.cycle [0,2,11],.cycle [0,1,11]]
private theorem forgetSlice270x16 : Span (ForgetGoal 270) 16 32 :=
  checked (ok:=forgetOK 270) (start:=16) forgetSound forgetSlice270x16Data (by decide +kernel)

private theorem forgetRow270 : ForgetRow 270 :=
  (splice 16 forgetSlice270x0 forgetSlice270x16)

private def forgetSlice271x0Data : List ForgetWitness := [.low,.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,10,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.iso 23 [4,0,2,3,5,8,6,1,10,9,11,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,10,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice271x0 : Span (ForgetGoal 271) 0 16 :=
  checked (ok:=forgetOK 271) (start:=0) forgetSound forgetSlice271x0Data (by decide +kernel)

private def forgetSlice271x16Data : List ForgetWitness := [.cycle [1,5,9,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,10,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,5,9,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11],.cycle [1,3,10,7],.cycle [0,1,11],.cycle [1,2,11],.cycle [0,1,11]]
private theorem forgetSlice271x16 : Span (ForgetGoal 271) 16 32 :=
  checked (ok:=forgetOK 271) (start:=16) forgetSound forgetSlice271x16Data (by decide +kernel)

private theorem forgetRow271 : ForgetRow 271 :=
  (splice 16 forgetSlice271x0 forgetSlice271x16)

private def forgetSlice272x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [1,7,10,6,8,4,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice272x0 : Span (ForgetGoal 272) 0 16 :=
  checked (ok:=forgetOK 272) (start:=0) forgetSound forgetSlice272x0Data (by decide +kernel)

private def forgetSlice272x16Data : List ForgetWitness := [.low,.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,6,10,7,9,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,6,10,7,9,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11],.cycle [0,6,10,7,9,5,2,11],.cycle [0,2,11],.cycle [1,2,11],.cycle [0,2,11]]
private theorem forgetSlice272x16 : Span (ForgetGoal 272) 16 32 :=
  checked (ok:=forgetOK 272) (start:=16) forgetSound forgetSlice272x16Data (by decide +kernel)

private theorem forgetRow272 : ForgetRow 272 :=
  (splice 16 forgetSlice272x0 forgetSlice272x16)

private def forgetSlice273x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,11],.low,.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.low,.cycle [0,3,10,6],.cycle [1,3,10,7],.cycle [0,3,1,11],.cycle [1,7,9,8,4,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice273x0 : Span (ForgetGoal 273) 0 16 :=
  checked (ok:=forgetOK 273) (start:=0) forgetSound forgetSlice273x0Data (by decide +kernel)

private def forgetSlice273x16Data : List ForgetWitness := [.low,.cycle [0,3,10,6],.cycle [1,3,10,7],.cycle [0,3,1,11],.cycle [0,6,8,9,5,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11],.cycle [3,4,8,6,10,7,9,5],.cycle [0,3,10,6],.cycle [1,3,10,7],.cycle [0,3,1,11],.cycle [0,6,8,9,5,3,2,11],.cycle [0,3,2,11],.cycle [1,3,2,11],.cycle [0,3,1,11]]
private theorem forgetSlice273x16 : Span (ForgetGoal 273) 16 32 :=
  checked (ok:=forgetOK 273) (start:=16) forgetSound forgetSlice273x16Data (by decide +kernel)

private theorem forgetRow273 : ForgetRow 273 :=
  (splice 16 forgetSlice273x0 forgetSlice273x16)

private def forgetSlice274x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,11],.low,.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.low,.cycle [0,4,8,6],.cycle [1,4,3,10,6,8,9,7],.cycle [0,4,1,11],.cycle [1,7,10,6,8,4,2,11],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice274x0 : Span (ForgetGoal 274) 0 16 :=
  checked (ok:=forgetOK 274) (start:=0) forgetSound forgetSlice274x0Data (by decide +kernel)

private def forgetSlice274x16Data : List ForgetWitness := [.low,.cycle [0,4,8,6],.cycle [4,5,9,8],.cycle [0,4,1,11],.cycle [4,5,9,8],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11],.cycle [4,5,9,8],.cycle [0,4,8,6],.cycle [4,5,9,8],.cycle [0,4,1,11],.cycle [4,5,9,8],.cycle [0,4,2,11],.cycle [1,4,2,11],.cycle [0,4,1,11]]
private theorem forgetSlice274x16 : Span (ForgetGoal 274) 16 32 :=
  checked (ok:=forgetOK 274) (start:=16) forgetSound forgetSlice274x16Data (by decide +kernel)

private theorem forgetRow274 : ForgetRow 274 :=
  (splice 16 forgetSlice274x0 forgetSlice274x16)

private def forgetSlice275x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,11],.low,.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.low,.cycle [0,5,3,10,7,9,8,6],.cycle [1,5,9,7],.cycle [0,5,1,11],.cycle [0,6,10,7,9,5,2,11],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice275x0 : Span (ForgetGoal 275) 0 16 :=
  checked (ok:=forgetOK 275) (start:=0) forgetSound forgetSlice275x0Data (by decide +kernel)

private def forgetSlice275x16Data : List ForgetWitness := [.low,.cycle [4,5,9,8],.cycle [1,5,9,7],.cycle [0,5,1,11],.cycle [4,5,9,8],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11],.cycle [4,5,9,8],.cycle [4,5,9,8],.cycle [1,5,9,7],.cycle [0,5,1,11],.cycle [4,5,9,8],.cycle [0,5,2,11],.cycle [1,5,2,11],.cycle [0,5,1,11]]
private theorem forgetSlice275x16 : Span (ForgetGoal 275) 16 32 :=
  checked (ok:=forgetOK 275) (start:=16) forgetSound forgetSlice275x16Data (by decide +kernel)

private theorem forgetRow275 : ForgetRow 275 :=
  (splice 16 forgetSlice275x0 forgetSlice275x16)

private def forgetSlice276x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,6,8,5,9,11,7],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,4,9,5,8,6,11,7],.cycle [0,1,7],.cycle [0,2,6,8,5,9,11,7],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7]]
private theorem forgetSlice276x0 : Span (ForgetGoal 276) 0 16 :=
  checked (ok:=forgetOK 276) (start:=0) forgetSound forgetSlice276x0Data (by decide +kernel)

private def forgetSlice276x16Data : List ForgetWitness := [.cycle [0,5,10],.cycle [0,1,7],.cycle [0,5,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,5,10],.cycle [0,1,7],.cycle [0,5,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7],.cycle [0,3,10],.cycle [0,1,7]]
private theorem forgetSlice276x16 : Span (ForgetGoal 276) 16 32 :=
  checked (ok:=forgetOK 276) (start:=16) forgetSound forgetSlice276x16Data (by decide +kernel)

private theorem forgetRow276 : ForgetRow 276 :=
  (splice 16 forgetSlice276x0 forgetSlice276x16)

private def forgetSlice277x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,6,8],.cycle [0,1,7],.cycle [0,7,11,6,8,1,3,10],.cycle [0,1,7],.cycle [1,2,6,8],.cycle [0,1,7],.cycle [1,4,9,5,8,6,11,7],.cycle [0,1,7],.cycle [1,2,6,8],.cycle [0,1,7],.cycle [0,7,11,6,8,1,3,10],.cycle [0,1,7],.cycle [1,2,6,8],.cycle [0,1,7]]
private theorem forgetSlice277x0 : Span (ForgetGoal 277) 0 16 :=
  checked (ok:=forgetOK 277) (start:=0) forgetSound forgetSlice277x0Data (by decide +kernel)

private def forgetSlice277x16Data : List ForgetWitness := [.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7]]
private theorem forgetSlice277x16 : Span (ForgetGoal 277) 16 32 :=
  checked (ok:=forgetOK 277) (start:=16) forgetSound forgetSlice277x16Data (by decide +kernel)

private theorem forgetRow277 : ForgetRow 277 :=
  (splice 16 forgetSlice277x0 forgetSlice277x16)

private def forgetSlice278x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,1,7],.low,.cycle [0,2,3,10],.cycle [1,2,6,8],.cycle [0,2,1,7],.low,.cycle [0,2,4,9,5,8,1,7],.cycle [1,2,6,8],.cycle [0,2,1,7],.cycle [0,7,1,8,6,2,3,10],.cycle [0,2,3,10],.cycle [1,2,6,8],.cycle [0,2,1,7]]
private theorem forgetSlice278x0 : Span (ForgetGoal 278) 0 16 :=
  checked (ok:=forgetOK 278) (start:=0) forgetSound forgetSlice278x0Data (by decide +kernel)

private def forgetSlice278x16Data : List ForgetWitness := [.low,.cycle [0,2,5,10],.cycle [1,2,5,8],.cycle [0,2,1,7],.cycle [2,3,10,5],.cycle [0,2,3,10],.cycle [1,2,5,8],.cycle [0,2,1,7],.cycle [2,4,9,5],.cycle [0,2,5,10],.cycle [1,2,5,8],.cycle [0,2,1,7],.cycle [2,3,10,5],.cycle [0,2,3,10],.cycle [1,2,5,8],.cycle [0,2,1,7]]
private theorem forgetSlice278x16 : Span (ForgetGoal 278) 16 32 :=
  checked (ok:=forgetOK 278) (start:=16) forgetSound forgetSlice278x16Data (by decide +kernel)

private theorem forgetRow278 : ForgetRow 278 :=
  (splice 16 forgetSlice278x0 forgetSlice278x16)

private def forgetSlice279x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,10],.low,.cycle [0,3,10],.cycle [0,7,1,8,6,2,3,10],.cycle [0,3,10],.low,.cycle [0,3,10],.cycle [0,7,1,3,4,9,5,10],.cycle [0,3,10],.cycle [0,7,1,8,6,2,3,10],.cycle [0,3,10],.cycle [0,7,1,3,4,9,5,10],.cycle [0,3,10]]
private theorem forgetSlice279x0 : Span (ForgetGoal 279) 0 16 :=
  checked (ok:=forgetOK 279) (start:=0) forgetSound forgetSlice279x0Data (by decide +kernel)

private def forgetSlice279x16Data : List ForgetWitness := [.low,.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10],.cycle [3,5,10],.cycle [0,3,10]]
private theorem forgetSlice279x16 : Span (ForgetGoal 279) 16 32 :=
  checked (ok:=forgetOK 279) (start:=16) forgetSound forgetSlice279x16Data (by decide +kernel)

private theorem forgetRow279 : ForgetRow 279 :=
  (splice 16 forgetSlice279x0 forgetSlice279x16)

private def forgetSlice280x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7],.low,.cycle [0,4,2,6,11,9,5,10],.cycle [1,4,2,6,11,9,5,8],.cycle [0,4,1,7],.low,.cycle [0,4,3,10],.cycle [1,4,3,10,5,9,11,7],.cycle [0,4,1,7],.cycle [0,7,11,6,2,4,3,10],.cycle [0,4,3,10],.cycle [0,7,11,6,2,4,3,10],.cycle [0,4,1,7]]
private theorem forgetSlice280x0 : Span (ForgetGoal 280) 0 16 :=
  checked (ok:=forgetOK 280) (start:=0) forgetSound forgetSlice280x0Data (by decide +kernel)

private def forgetSlice280x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice280x16 : Span (ForgetGoal 280) 16 32 :=
  checked (ok:=forgetOK 280) (start:=16) forgetSound forgetSlice280x16Data (by decide +kernel)

private theorem forgetRow280 : ForgetRow 280 :=
  (splice 16 forgetSlice280x0 forgetSlice280x16)

private def forgetSlice281x0Data : List ForgetWitness := [.iso 24 [0,1,3,2,4,9,6,8,7,10,11,5],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [2,5,8,6],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10]]
private theorem forgetSlice281x0 : Span (ForgetGoal 281) 0 16 :=
  checked (ok:=forgetOK 281) (start:=0) forgetSound forgetSlice281x0Data (by decide +kernel)

private def forgetSlice281x16Data : List ForgetWitness := [.cycle [4,5,9],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [4,5,9],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10],.cycle [3,5,10],.cycle [0,5,10],.cycle [1,5,8],.cycle [0,5,10]]
private theorem forgetSlice281x16 : Span (ForgetGoal 281) 16 32 :=
  checked (ok:=forgetOK 281) (start:=16) forgetSound forgetSlice281x16Data (by decide +kernel)

private theorem forgetRow281 : ForgetRow 281 :=
  (splice 16 forgetSlice281x0 forgetSlice281x16)

private def forgetSlice282x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [0,2,7,6],.cycle [0,1,8,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,4,9,5,10,1,8,6],.cycle [0,1,8,6],.cycle [0,2,7,6],.cycle [0,1,8,6],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice282x0 : Span (ForgetGoal 282) 0 16 :=
  checked (ok:=forgetOK 282) (start:=0) forgetSound forgetSlice282x0Data (by decide +kernel)

private def forgetSlice282x16Data : List ForgetWitness := [.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,5,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11],.cycle [0,3,11]]
private theorem forgetSlice282x16 : Span (ForgetGoal 282) 16 32 :=
  checked (ok:=forgetOK 282) (start:=16) forgetSound forgetSlice282x16Data (by decide +kernel)

private theorem forgetRow282 : ForgetRow 282 :=
  (splice 16 forgetSlice282x0 forgetSlice282x16)

private def forgetSlice283x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [1,2,7,10],.cycle [0,1,8,6],.cycle [1,3,11,5,10,7,6,8],.cycle [0,1,3,11],.cycle [1,2,7,10],.cycle [0,1,3,11],.cycle [1,4,9,8],.cycle [0,1,8,6],.cycle [1,2,7,10],.cycle [0,1,8,6],.cycle [1,4,9,8],.cycle [0,1,3,11],.cycle [1,2,7,10],.cycle [0,1,3,11]]
private theorem forgetSlice283x0 : Span (ForgetGoal 283) 0 16 :=
  checked (ok:=forgetOK 283) (start:=0) forgetSound forgetSlice283x0Data (by decide +kernel)

private def forgetSlice283x16Data : List ForgetWitness := [.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10],.cycle [1,5,10]]
private theorem forgetSlice283x16 : Span (ForgetGoal 283) 16 32 :=
  checked (ok:=forgetOK 283) (start:=16) forgetSound forgetSlice283x16Data (by decide +kernel)

private theorem forgetRow283 : ForgetRow 283 :=
  (splice 16 forgetSlice283x0 forgetSlice283x16)

private def forgetSlice284x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,7,6],.low,.cycle [0,2,3,11],.cycle [1,2,7,10],.cycle [0,2,3,11],.low,.cycle [0,2,7,6],.cycle [1,2,7,10],.cycle [0,2,7,6],.cycle [0,6,7,2,4,9,5,11],.cycle [0,2,3,11],.cycle [1,2,7,10],.cycle [0,2,3,11]]
private theorem forgetSlice284x0 : Span (ForgetGoal 284) 0 16 :=
  checked (ok:=forgetOK 284) (start:=0) forgetSound forgetSlice284x0Data (by decide +kernel)

private def forgetSlice284x16Data : List ForgetWitness := [.low,.cycle [0,2,5,11],.cycle [1,2,5,10],.cycle [0,2,5,11],.cycle [2,3,11,5],.cycle [0,2,3,11],.cycle [1,2,5,10],.cycle [0,2,3,11],.cycle [2,4,9,5],.cycle [0,2,5,11],.cycle [1,2,5,10],.cycle [0,2,5,11],.cycle [2,3,11,5],.cycle [0,2,3,11],.cycle [1,2,5,10],.cycle [0,2,3,11]]
private theorem forgetSlice284x16 : Span (ForgetGoal 284) 16 32 :=
  checked (ok:=forgetOK 284) (start:=16) forgetSound forgetSlice284x16Data (by decide +kernel)

private theorem forgetRow284 : ForgetRow 284 :=
  (splice 16 forgetSlice284x0 forgetSlice284x16)

private def forgetSlice285x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,2,7,10,5,9,8],.cycle [0,3,11],.low,.cycle [0,3,11],.cycle [1,3,4,9,8,6,7,10],.cycle [0,3,11],.cycle [1,8,9,4,3,2,7,10],.cycle [0,3,11],.cycle [1,3,2,7,10,5,9,8],.cycle [0,3,11]]
private theorem forgetSlice285x0 : Span (ForgetGoal 285) 0 16 :=
  checked (ok:=forgetOK 285) (start:=0) forgetSound forgetSlice285x0Data (by decide +kernel)

private def forgetSlice285x16Data : List ForgetWitness := [.low,.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11],.cycle [3,5,11],.cycle [0,3,11]]
private theorem forgetSlice285x16 : Span (ForgetGoal 285) 16 32 :=
  checked (ok:=forgetOK 285) (start:=16) forgetSound forgetSlice285x16Data (by decide +kernel)

private theorem forgetRow285 : ForgetRow 285 :=
  (splice 16 forgetSlice285x0 forgetSlice285x16)

private def forgetSlice286x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,8],.low,.cycle [0,4,2,7,10,1,8,6],.cycle [1,4,9,8],.cycle [1,4,9,8],.low,.cycle [0,4,3,11],.cycle [1,4,9,8],.cycle [0,4,3,11],.cycle [0,6,7,2,4,9,5,11],.cycle [0,4,3,11],.cycle [1,4,9,8],.cycle [0,4,3,11]]
private theorem forgetSlice286x0 : Span (ForgetGoal 286) 0 16 :=
  checked (ok:=forgetOK 286) (start:=0) forgetSound forgetSlice286x0Data (by decide +kernel)

private def forgetSlice286x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice286x16 : Span (ForgetGoal 286) 16 32 :=
  checked (ok:=forgetOK 286) (start:=16) forgetSound forgetSlice286x16Data (by decide +kernel)

private theorem forgetRow286 : ForgetRow 286 :=
  (splice 16 forgetSlice286x0 forgetSlice286x16)

private def forgetSlice287x0Data : List ForgetWitness := [.iso 25 [1,0,3,4,2,8,6,9,7,10,11,5],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [2,5,10,7],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11]]
private theorem forgetSlice287x0 : Span (ForgetGoal 287) 0 16 :=
  checked (ok:=forgetOK 287) (start:=0) forgetSound forgetSlice287x0Data (by decide +kernel)

private def forgetSlice287x16Data : List ForgetWitness := [.cycle [4,5,9],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [4,5,9],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11],.cycle [3,5,11],.cycle [0,5,11],.cycle [1,5,10],.cycle [0,5,11]]
private theorem forgetSlice287x16 : Span (ForgetGoal 287) 16 32 :=
  checked (ok:=forgetOK 287) (start:=16) forgetSound forgetSlice287x16Data (by decide +kernel)

private theorem forgetRow287 : ForgetRow 287 :=
  (splice 16 forgetSlice287x0 forgetSlice287x16)

theorem forgetGroup240 : Span ForgetRow 240 288 :=
  (splice 264 (splice 252 (splice 246 (splice 243 (splice 241 (rowUnit 240 forgetRow240) (splice 242 (rowUnit 241 forgetRow241) (rowUnit 242 forgetRow242))) (splice 244 (rowUnit 243 forgetRow243) (splice 245 (rowUnit 244 forgetRow244) (rowUnit 245 forgetRow245)))) (splice 249 (splice 247 (rowUnit 246 forgetRow246) (splice 248 (rowUnit 247 forgetRow247) (rowUnit 248 forgetRow248))) (splice 250 (rowUnit 249 forgetRow249) (splice 251 (rowUnit 250 forgetRow250) (rowUnit 251 forgetRow251))))) (splice 258 (splice 255 (splice 253 (rowUnit 252 forgetRow252) (splice 254 (rowUnit 253 forgetRow253) (rowUnit 254 forgetRow254))) (splice 256 (rowUnit 255 forgetRow255) (splice 257 (rowUnit 256 forgetRow256) (rowUnit 257 forgetRow257)))) (splice 261 (splice 259 (rowUnit 258 forgetRow258) (splice 260 (rowUnit 259 forgetRow259) (rowUnit 260 forgetRow260))) (splice 262 (rowUnit 261 forgetRow261) (splice 263 (rowUnit 262 forgetRow262) (rowUnit 263 forgetRow263)))))) (splice 276 (splice 270 (splice 267 (splice 265 (rowUnit 264 forgetRow264) (splice 266 (rowUnit 265 forgetRow265) (rowUnit 266 forgetRow266))) (splice 268 (rowUnit 267 forgetRow267) (splice 269 (rowUnit 268 forgetRow268) (rowUnit 269 forgetRow269)))) (splice 273 (splice 271 (rowUnit 270 forgetRow270) (splice 272 (rowUnit 271 forgetRow271) (rowUnit 272 forgetRow272))) (splice 274 (rowUnit 273 forgetRow273) (splice 275 (rowUnit 274 forgetRow274) (rowUnit 275 forgetRow275))))) (splice 282 (splice 279 (splice 277 (rowUnit 276 forgetRow276) (splice 278 (rowUnit 277 forgetRow277) (rowUnit 278 forgetRow278))) (splice 280 (rowUnit 279 forgetRow279) (splice 281 (rowUnit 280 forgetRow280) (rowUnit 281 forgetRow281)))) (splice 285 (splice 283 (rowUnit 282 forgetRow282) (splice 284 (rowUnit 283 forgetRow283) (rowUnit 284 forgetRow284))) (splice 286 (rowUnit 285 forgetRow285) (splice 287 (rowUnit 286 forgetRow286) (rowUnit 287 forgetRow287)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
