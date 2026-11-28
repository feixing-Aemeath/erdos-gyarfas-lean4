import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice48x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,7,2],.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,1,7,2]]
private theorem forgetSlice48x0 : Span (ForgetGoal 48) 0 16 :=
  checked (ok:=forgetOK 48) (start:=0) forgetSound forgetSlice48x0Data (by decide +kernel)

private def forgetSlice48x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,3,6,5],.cycle [0,3,6,5],.cycle [0,1,7,2],.low,.cycle [0,4,6,5],.cycle [0,4,6,5],.cycle [0,1,7,2],.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,1,7,2]]
private theorem forgetSlice48x16 : Span (ForgetGoal 48) 16 32 :=
  checked (ok:=forgetOK 48) (start:=16) forgetSound forgetSlice48x16Data (by decide +kernel)

private theorem forgetRow48 : ForgetRow 48 :=
  (splice 16 forgetSlice48x0 forgetSlice48x16)

private def forgetSlice49x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7],.low,.cycle [1,3,6,7],.cycle [1,2,7],.cycle [1,2,7],.low,.cycle [1,4,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice49x0 : Span (ForgetGoal 49) 0 16 :=
  checked (ok:=forgetOK 49) (start:=0) forgetSound forgetSlice49x0Data (by decide +kernel)

private def forgetSlice49x16Data : List ForgetWitness := [.low,.cycle [1,5,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6,5],.cycle [1,3,6,5],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,6,5],.cycle [1,4,6,5],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice49x16 : Span (ForgetGoal 49) 16 32 :=
  checked (ok:=forgetOK 49) (start:=16) forgetSound forgetSlice49x16Data (by decide +kernel)

private theorem forgetRow49 : ForgetRow 49 :=
  (splice 16 forgetSlice49x0 forgetSlice49x16)

private def forgetSlice50x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7],.low,.cycle [2,3,6,7],.cycle [1,2,7],.cycle [1,2,7],.low,.cycle [2,4,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,4],.cycle [2,3,6,4],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice50x0 : Span (ForgetGoal 50) 0 16 :=
  checked (ok:=forgetOK 50) (start:=0) forgetSound forgetSlice50x0Data (by decide +kernel)

private def forgetSlice50x16Data : List ForgetWitness := [.low,.cycle [2,5,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,5],.cycle [2,3,6,5],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,6,5],.cycle [2,4,6,5],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,4],.cycle [2,3,6,4],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice50x16 : Span (ForgetGoal 50) 16 32 :=
  checked (ok:=forgetOK 50) (start:=16) forgetSound forgetSlice50x16Data (by decide +kernel)

private theorem forgetRow50 : ForgetRow 50 :=
  (splice 16 forgetSlice50x0 forgetSlice50x16)

private def forgetSlice51x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6,7],.low,.cycle [2,3,6,7],.cycle [1,3,2,7],.cycle [1,3,2,7],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice51x0 : Span (ForgetGoal 51) 0 16 :=
  checked (ok:=forgetOK 51) (start:=0) forgetSound forgetSlice51x0Data (by decide +kernel)

private def forgetSlice51x16Data : List ForgetWitness := [.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice51x16 : Span (ForgetGoal 51) 16 32 :=
  checked (ok:=forgetOK 51) (start:=16) forgetSound forgetSlice51x16Data (by decide +kernel)

private theorem forgetRow51 : ForgetRow 51 :=
  (splice 16 forgetSlice51x0 forgetSlice51x16)

private def forgetSlice52x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,6,7],.low,.cycle [2,4,6,7],.cycle [1,4,2,7],.cycle [1,4,2,7],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice52x0 : Span (ForgetGoal 52) 0 16 :=
  checked (ok:=forgetOK 52) (start:=0) forgetSound forgetSlice52x0Data (by decide +kernel)

private def forgetSlice52x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice52x16 : Span (ForgetGoal 52) 16 32 :=
  checked (ok:=forgetOK 52) (start:=16) forgetSound forgetSlice52x16Data (by decide +kernel)

private theorem forgetRow52 : ForgetRow 52 :=
  (splice 16 forgetSlice52x0 forgetSlice52x16)

private def forgetSlice53x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6,7],.low,.cycle [2,5,6,7],.cycle [1,5,2,7],.cycle [1,5,2,7],.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice53x0 : Span (ForgetGoal 53) 0 16 :=
  checked (ok:=forgetOK 53) (start:=0) forgetSound forgetSlice53x0Data (by decide +kernel)

private def forgetSlice53x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice53x16 : Span (ForgetGoal 53) 16 32 :=
  checked (ok:=forgetOK 53) (start:=16) forgetSound forgetSlice53x16Data (by decide +kernel)

private theorem forgetRow53 : ForgetRow 53 :=
  (splice 16 forgetSlice53x0 forgetSlice53x16)

private def forgetSlice54x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,3],.low,.low,.low,.cycle [0,1,8,2],.low,.cycle [0,1,6,3],.cycle [0,2,7,4],.cycle [0,1,6,3]]
private theorem forgetSlice54x0 : Span (ForgetGoal 54) 0 16 :=
  checked (ok:=forgetOK 54) (start:=0) forgetSound forgetSlice54x0Data (by decide +kernel)

private def forgetSlice54x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,8,2],.low,.cycle [0,1,6,3],.cycle [0,2,8,5],.cycle [0,1,6,3],.low,.cycle [0,1,8,5],.cycle [0,2,7,4],.cycle [0,1,8,2],.cycle [0,3,6,1,8,2,7,4],.cycle [0,1,6,3],.cycle [0,2,7,4],.cycle [0,1,6,3]]
private theorem forgetSlice54x16 : Span (ForgetGoal 54) 16 32 :=
  checked (ok:=forgetOK 54) (start:=16) forgetSound forgetSlice54x16Data (by decide +kernel)

private theorem forgetRow54 : ForgetRow 54 :=
  (splice 16 forgetSlice54x0 forgetSlice54x16)

private def forgetSlice55x0Data : List ForgetWitness := [.low,.iso 9 [2,4,5,3,0,1,6,7,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice55x0 : Span (ForgetGoal 55) 0 16 :=
  checked (ok:=forgetOK 55) (start:=0) forgetSound forgetSlice55x0Data (by decide +kernel)

private def forgetSlice55x16Data : List ForgetWitness := [.cycle [1,5,8],.cycle [1,5,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,5,8],.cycle [1,5,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice55x16 : Span (ForgetGoal 55) 16 32 :=
  checked (ok:=forgetOK 55) (start:=16) forgetSound forgetSlice55x16Data (by decide +kernel)

private theorem forgetRow55 : ForgetRow 55 :=
  (splice 16 forgetSlice55x0 forgetSlice55x16)

private def forgetSlice56x0Data : List ForgetWitness := [.low,.iso 9 [1,3,5,4,0,2,7,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice56x0 : Span (ForgetGoal 56) 0 16 :=
  checked (ok:=forgetOK 56) (start:=0) forgetSound forgetSlice56x0Data (by decide +kernel)

private def forgetSlice56x16Data : List ForgetWitness := [.cycle [2,5,8],.cycle [2,5,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice56x16 : Span (ForgetGoal 56) 16 32 :=
  checked (ok:=forgetOK 56) (start:=16) forgetSound forgetSlice56x16Data (by decide +kernel)

private theorem forgetRow56 : ForgetRow 56 :=
  (splice 16 forgetSlice56x0 forgetSlice56x16)

private def forgetSlice57x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6],.low,.cycle [2,3,6,7],.cycle [1,3,6],.cycle [1,3,6],.low,.cycle [3,4,7,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,4,7],.cycle [2,3,4,7],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice57x0 : Span (ForgetGoal 57) 0 16 :=
  checked (ok:=forgetOK 57) (start:=0) forgetSound forgetSlice57x0Data (by decide +kernel)

private def forgetSlice57x16Data : List ForgetWitness := [.low,.iso 10 [1,2,5,4,0,6,7,3,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,5,8],.cycle [2,3,5,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,4,7],.cycle [2,3,4,7],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice57x16 : Span (ForgetGoal 57) 16 32 :=
  checked (ok:=forgetOK 57) (start:=16) forgetSound forgetSlice57x16Data (by decide +kernel)

private theorem forgetRow57 : ForgetRow 57 :=
  (splice 16 forgetSlice57x0 forgetSlice57x16)

private def forgetSlice58x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7,6],.low,.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7],.low,.cycle [3,4,7,6],.cycle [1,4,3,6],.cycle [1,4,3,6],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7]]
private theorem forgetSlice58x0 : Span (ForgetGoal 58) 0 16 :=
  checked (ok:=forgetOK 58) (start:=0) forgetSound forgetSlice58x0Data (by decide +kernel)

private def forgetSlice58x16Data : List ForgetWitness := [.low,.iso 10 [2,1,5,3,0,7,6,4,8],.cycle [1,4,5,8],.cycle [1,4,5,8],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [1,4,3,6],.cycle [1,4,3,6],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [2,4,7]]
private theorem forgetSlice58x16 : Span (ForgetGoal 58) 16 32 :=
  checked (ok:=forgetOK 58) (start:=16) forgetSound forgetSlice58x16Data (by decide +kernel)

private theorem forgetRow58 : ForgetRow 58 :=
  (splice 16 forgetSlice58x0 forgetSlice58x16)

private def forgetSlice59x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,8],.low,.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8],.low,.iso 11 [1,2,3,0,4,7,5,8,6],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice59x0 : Span (ForgetGoal 59) 0 16 :=
  checked (ok:=forgetOK 59) (start:=0) forgetSound forgetSlice59x0Data (by decide +kernel)

private def forgetSlice59x16Data : List ForgetWitness := [.low,.iso 11 [2,1,4,0,3,6,5,8,7],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8],.cycle [1,6,3,5,4,7,2,8],.cycle [1,6,3,5,4,7,2,8],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice59x16 : Span (ForgetGoal 59) 16 32 :=
  checked (ok:=forgetOK 59) (start:=16) forgetSound forgetSlice59x16Data (by decide +kernel)

private theorem forgetRow59 : ForgetRow 59 :=
  (splice 16 forgetSlice59x0 forgetSlice59x16)

private def forgetSlice60x0Data : List ForgetWitness := [.low,.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,3,6],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,4,7],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,3,6],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6]]
private theorem forgetSlice60x0 : Span (ForgetGoal 60) 0 16 :=
  checked (ok:=forgetOK 60) (start:=0) forgetSound forgetSlice60x0Data (by decide +kernel)

private def forgetSlice60x16Data : List ForgetWitness := [.iso 10 [5,1,2,3,4,0,6,7,8],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,3,6],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,4,7],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6],.cycle [0,3,6],.cycle [0,1,6],.cycle [0,2,7],.cycle [0,1,6]]
private theorem forgetSlice60x16 : Span (ForgetGoal 60) 16 32 :=
  checked (ok:=forgetOK 60) (start:=16) forgetSound forgetSlice60x16Data (by decide +kernel)

private theorem forgetRow60 : ForgetRow 60 :=
  (splice 16 forgetSlice60x0 forgetSlice60x16)

private def forgetSlice61x0Data : List ForgetWitness := [.low,.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.cycle [1,3,6],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.iso 10 [4,0,2,3,5,1,6,8,7],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.cycle [1,3,6],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6]]
private theorem forgetSlice61x0 : Span (ForgetGoal 61) 0 16 :=
  checked (ok:=forgetOK 61) (start:=0) forgetSound forgetSlice61x0Data (by decide +kernel)

private def forgetSlice61x16Data : List ForgetWitness := [.cycle [1,5,8],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.cycle [1,3,6],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.cycle [1,5,8],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6],.cycle [1,3,6],.cycle [0,1,6],.cycle [1,2,8],.cycle [0,1,6]]
private theorem forgetSlice61x16 : Span (ForgetGoal 61) 16 32 :=
  checked (ok:=forgetOK 61) (start:=16) forgetSound forgetSlice61x16Data (by decide +kernel)

private theorem forgetRow61 : ForgetRow 61 :=
  (splice 16 forgetSlice61x0 forgetSlice61x16)

private def forgetSlice62x0Data : List ForgetWitness := [.low,.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.iso 10 [3,0,1,4,5,2,7,8,6],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.cycle [2,4,7],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.cycle [2,4,7],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7]]
private theorem forgetSlice62x0 : Span (ForgetGoal 62) 0 16 :=
  checked (ok:=forgetOK 62) (start:=0) forgetSound forgetSlice62x0Data (by decide +kernel)

private def forgetSlice62x16Data : List ForgetWitness := [.cycle [2,5,8],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.cycle [2,5,8],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.cycle [2,4,7],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7],.cycle [2,4,7],.cycle [0,2,7],.cycle [1,2,8],.cycle [0,2,7]]
private theorem forgetSlice62x16 : Span (ForgetGoal 62) 16 32 :=
  checked (ok:=forgetOK 62) (start:=16) forgetSound forgetSlice62x16Data (by decide +kernel)

private theorem forgetRow62 : ForgetRow 62 :=
  (splice 16 forgetSlice62x0 forgetSlice62x16)

private def forgetSlice63x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6],.cycle [2,3,4,7],.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6]]
private theorem forgetSlice63x0 : Span (ForgetGoal 63) 0 16 :=
  checked (ok:=forgetOK 63) (start:=0) forgetSound forgetSlice63x0Data (by decide +kernel)

private def forgetSlice63x16Data : List ForgetWitness := [.low,.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6],.cycle [2,3,5,8],.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6],.cycle [0,6,1,8,5,3,4,7],.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6],.cycle [2,3,4,7],.cycle [0,3,6],.cycle [1,3,6],.cycle [0,3,6]]
private theorem forgetSlice63x16 : Span (ForgetGoal 63) 16 32 :=
  checked (ok:=forgetOK 63) (start:=16) forgetSound forgetSlice63x16Data (by decide +kernel)

private theorem forgetRow63 : ForgetRow 63 :=
  (splice 16 forgetSlice63x0 forgetSlice63x16)

private def forgetSlice64x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,3,6],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7]]
private theorem forgetSlice64x0 : Span (ForgetGoal 64) 0 16 :=
  checked (ok:=forgetOK 64) (start:=0) forgetSound forgetSlice64x0Data (by decide +kernel)

private def forgetSlice64x16Data : List ForgetWitness := [.low,.cycle [0,4,7],.cycle [1,4,5,8],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7],.cycle [0,6,3,4,5,8,2,7],.cycle [0,4,7],.cycle [1,4,3,6],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7],.cycle [2,4,7],.cycle [0,4,7]]
private theorem forgetSlice64x16 : Span (ForgetGoal 64) 16 32 :=
  checked (ok:=forgetOK 64) (start:=16) forgetSound forgetSlice64x16Data (by decide +kernel)

private theorem forgetRow64 : ForgetRow 64 :=
  (splice 16 forgetSlice64x0 forgetSlice64x16)

private def forgetSlice65x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,8],.low,.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8],.low,.cycle [0,5,3,6],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice65x0 : Span (ForgetGoal 65) 0 16 :=
  checked (ok:=forgetOK 65) (start:=0) forgetSound forgetSlice65x0Data (by decide +kernel)

private def forgetSlice65x16Data : List ForgetWitness := [.low,.cycle [0,5,4,7],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8],.cycle [1,6,3,5,4,7,2,8],.cycle [0,5,3,6],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice65x16 : Span (ForgetGoal 65) 16 32 :=
  checked (ok:=forgetOK 65) (start:=16) forgetSound forgetSlice65x16Data (by decide +kernel)

private theorem forgetRow65 : ForgetRow 65 :=
  (splice 16 forgetSlice65x0 forgetSlice65x16)

private def forgetSlice66x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,7,6],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,4,6],.cycle [0,1,8],.cycle [0,4,6],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8]]
private theorem forgetSlice66x0 : Span (ForgetGoal 66) 0 16 :=
  checked (ok:=forgetOK 66) (start:=0) forgetSound forgetSlice66x0Data (by decide +kernel)

private def forgetSlice66x16Data : List ForgetWitness := [.cycle [0,5,6],.cycle [0,1,8],.cycle [0,5,6],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,4,6],.cycle [0,1,8],.cycle [0,4,6],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8]]
private theorem forgetSlice66x16 : Span (ForgetGoal 66) 16 32 :=
  checked (ok:=forgetOK 66) (start:=16) forgetSound forgetSlice66x16Data (by decide +kernel)

private theorem forgetRow66 : ForgetRow 66 :=
  (splice 16 forgetSlice66x0 forgetSlice66x16)

private def forgetSlice67x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,6,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8]]
private theorem forgetSlice67x0 : Span (ForgetGoal 67) 0 16 :=
  checked (ok:=forgetOK 67) (start:=0) forgetSound forgetSlice67x0Data (by decide +kernel)

private def forgetSlice67x16Data : List ForgetWitness := [.cycle [1,5,6,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,6,5],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8]]
private theorem forgetSlice67x16 : Span (ForgetGoal 67) 16 32 :=
  checked (ok:=forgetOK 67) (start:=16) forgetSound forgetSlice67x16Data (by decide +kernel)

private theorem forgetRow67 : ForgetRow 67 :=
  (splice 16 forgetSlice67x0 forgetSlice67x16)

private def forgetSlice68x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7],.low,.cycle [0,2,3,8],.cycle [1,2,7],.cycle [1,2,7],.low,.cycle [0,2,4,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,6,7],.cycle [0,2,3,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice68x0 : Span (ForgetGoal 68) 0 16 :=
  checked (ok:=forgetOK 68) (start:=0) forgetSound forgetSlice68x0Data (by decide +kernel)

private def forgetSlice68x16Data : List ForgetWitness := [.low,.cycle [0,2,5,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,5,6,7],.cycle [0,2,3,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,6,5],.cycle [0,2,4,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,6,5],.cycle [0,2,3,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice68x16 : Span (ForgetGoal 68) 16 32 :=
  checked (ok:=forgetOK 68) (start:=16) forgetSound forgetSlice68x16Data (by decide +kernel)

private theorem forgetRow68 : ForgetRow 68 :=
  (splice 16 forgetSlice68x0 forgetSlice68x16)

private def forgetSlice69x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [0,6,4,3,2,7,1,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8]]
private theorem forgetSlice69x0 : Span (ForgetGoal 69) 0 16 :=
  checked (ok:=forgetOK 69) (start:=0) forgetSound forgetSlice69x0Data (by decide +kernel)

private def forgetSlice69x16Data : List ForgetWitness := [.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [0,6,5,3,2,7,1,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [3,4,6,5],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [3,4,6,5],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8]]
private theorem forgetSlice69x16 : Span (ForgetGoal 69) 16 32 :=
  checked (ok:=forgetOK 69) (start:=16) forgetSound forgetSlice69x16Data (by decide +kernel)

private theorem forgetRow69 : ForgetRow 69 :=
  (splice 16 forgetSlice69x0 forgetSlice69x16)

private def forgetSlice70x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,6],.low,.cycle [0,4,6],.cycle [1,4,2,7],.cycle [0,4,6],.low,.cycle [0,4,6],.cycle [1,4,3,8],.cycle [0,4,6],.cycle [2,4,6,7],.cycle [0,4,6],.cycle [1,4,2,7],.cycle [0,4,6]]
private theorem forgetSlice70x0 : Span (ForgetGoal 70) 0 16 :=
  checked (ok:=forgetOK 70) (start:=0) forgetSound forgetSlice70x0Data (by decide +kernel)

private def forgetSlice70x16Data : List ForgetWitness := [.low,.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6]]
private theorem forgetSlice70x16 : Span (ForgetGoal 70) 16 32 :=
  checked (ok:=forgetOK 70) (start:=16) forgetSound forgetSlice70x16Data (by decide +kernel)

private theorem forgetRow70 : ForgetRow 70 :=
  (splice 16 forgetSlice70x0 forgetSlice70x16)

private def forgetSlice71x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,6],.low,.cycle [0,5,6],.cycle [1,5,2,7],.cycle [0,5,6],.low,.cycle [0,5,6],.cycle [1,5,3,8],.cycle [0,5,6],.cycle [2,5,6,7],.cycle [0,5,6],.cycle [1,5,2,7],.cycle [0,5,6]]
private theorem forgetSlice71x0 : Span (ForgetGoal 71) 0 16 :=
  checked (ok:=forgetOK 71) (start:=0) forgetSound forgetSlice71x0Data (by decide +kernel)

private def forgetSlice71x16Data : List ForgetWitness := [.low,.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6]]
private theorem forgetSlice71x16 : Span (ForgetGoal 71) 16 32 :=
  checked (ok:=forgetOK 71) (start:=16) forgetSound forgetSlice71x16Data (by decide +kernel)

private theorem forgetRow71 : ForgetRow 71 :=
  (splice 16 forgetSlice71x0 forgetSlice71x16)

private def forgetSlice72x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,4,7,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8]]
private theorem forgetSlice72x0 : Span (ForgetGoal 72) 0 16 :=
  checked (ok:=forgetOK 72) (start:=0) forgetSound forgetSlice72x0Data (by decide +kernel)

private def forgetSlice72x16Data : List ForgetWitness := [.cycle [0,5,7,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,4,7,5],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,6],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8]]
private theorem forgetSlice72x16 : Span (ForgetGoal 72) 16 32 :=
  checked (ok:=forgetOK 72) (start:=16) forgetSound forgetSlice72x16Data (by decide +kernel)

private theorem forgetRow72 : ForgetRow 72 :=
  (splice 16 forgetSlice72x0 forgetSlice72x16)

private def forgetSlice73x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,8],.low,.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.low,.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.iso 11 [3,4,0,2,5,7,8,1,6],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8]]
private theorem forgetSlice73x0 : Span (ForgetGoal 73) 0 16 :=
  checked (ok:=forgetOK 73) (start:=0) forgetSound forgetSlice73x0Data (by decide +kernel)

private def forgetSlice73x16Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.iso 11 [3,5,0,2,4,7,8,1,6],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,4,7,5],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,4,7,5],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8]]
private theorem forgetSlice73x16 : Span (ForgetGoal 73) 16 32 :=
  checked (ok:=forgetOK 73) (start:=16) forgetSound forgetSlice73x16Data (by decide +kernel)

private theorem forgetRow73 : ForgetRow 73 :=
  (splice 16 forgetSlice73x0 forgetSlice73x16)

private def forgetSlice74x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.iso 11 [3,4,0,1,5,7,8,2,6],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8]]
private theorem forgetSlice74x0 : Span (ForgetGoal 74) 0 16 :=
  checked (ok:=forgetOK 74) (start:=0) forgetSound forgetSlice74x0Data (by decide +kernel)

private def forgetSlice74x16Data : List ForgetWitness := [.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.iso 11 [3,5,0,1,4,7,8,2,6],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [2,4,7,5],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [2,4,7,5],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8]]
private theorem forgetSlice74x16 : Span (ForgetGoal 74) 16 32 :=
  checked (ok:=forgetOK 74) (start:=16) forgetSound forgetSlice74x16Data (by decide +kernel)

private theorem forgetRow74 : ForgetRow 74 :=
  (splice 16 forgetSlice74x0 forgetSlice74x16)

private def forgetSlice75x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [1,3,2,8],.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [3,4,7,6],.cycle [0,3,6],.cycle [3,4,7,6],.cycle [0,3,6],.cycle [1,3,2,8],.cycle [0,3,6]]
private theorem forgetSlice75x0 : Span (ForgetGoal 75) 0 16 :=
  checked (ok:=forgetOK 75) (start:=0) forgetSound forgetSlice75x0Data (by decide +kernel)

private def forgetSlice75x16Data : List ForgetWitness := [.low,.cycle [0,3,6],.cycle [3,5,7,6],.cycle [0,3,6],.cycle [3,5,7,6],.cycle [0,3,6],.cycle [1,3,2,8],.cycle [0,3,6],.cycle [3,4,7,5],.cycle [0,3,6],.cycle [3,4,7,5],.cycle [0,3,6],.cycle [3,4,7,5],.cycle [0,3,6],.cycle [1,3,2,8],.cycle [0,3,6]]
private theorem forgetSlice75x16 : Span (ForgetGoal 75) 16 32 :=
  checked (ok:=forgetOK 75) (start:=16) forgetSound forgetSlice75x16Data (by decide +kernel)

private theorem forgetRow75 : ForgetRow 75 :=
  (splice 16 forgetSlice75x0 forgetSlice75x16)

private def forgetSlice76x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,8],.low,.cycle [0,4,2,8],.cycle [1,4,2,8],.cycle [0,4,1,8],.low,.cycle [0,4,3,6],.cycle [3,4,7,6],.cycle [0,4,1,8],.cycle [3,4,7,6],.cycle [0,4,2,8],.cycle [1,4,2,8],.cycle [0,4,1,8]]
private theorem forgetSlice76x0 : Span (ForgetGoal 76) 0 16 :=
  checked (ok:=forgetOK 76) (start:=0) forgetSound forgetSlice76x0Data (by decide +kernel)

private def forgetSlice76x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7]]
private theorem forgetSlice76x16 : Span (ForgetGoal 76) 16 32 :=
  checked (ok:=forgetOK 76) (start:=16) forgetSound forgetSlice76x16Data (by decide +kernel)

private theorem forgetRow76 : ForgetRow 76 :=
  (splice 16 forgetSlice76x0 forgetSlice76x16)

private def forgetSlice77x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,8],.low,.cycle [0,5,2,8],.cycle [1,5,2,8],.cycle [0,5,1,8],.low,.cycle [0,5,3,6],.cycle [3,5,7,6],.cycle [0,5,1,8],.cycle [3,5,7,6],.cycle [0,5,2,8],.cycle [1,5,2,8],.cycle [0,5,1,8]]
private theorem forgetSlice77x0 : Span (ForgetGoal 77) 0 16 :=
  checked (ok:=forgetOK 77) (start:=0) forgetSound forgetSlice77x0Data (by decide +kernel)

private def forgetSlice77x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7]]
private theorem forgetSlice77x16 : Span (ForgetGoal 77) 16 32 :=
  checked (ok:=forgetOK 77) (start:=16) forgetSound forgetSlice77x16Data (by decide +kernel)

private theorem forgetRow77 : ForgetRow 77 :=
  (splice 16 forgetSlice77x0 forgetSlice77x16)

private def forgetSlice78x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8]]
private theorem forgetSlice78x0 : Span (ForgetGoal 78) 0 16 :=
  checked (ok:=forgetOK 78) (start:=0) forgetSound forgetSlice78x0Data (by decide +kernel)

private def forgetSlice78x16Data : List ForgetWitness := [.cycle [0,5,6,7],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8],.cycle [0,3,8],.cycle [0,1,8],.cycle [0,2,8],.cycle [0,1,8]]
private theorem forgetSlice78x16 : Span (ForgetGoal 78) 16 32 :=
  checked (ok:=forgetOK 78) (start:=16) forgetSound forgetSlice78x16Data (by decide +kernel)

private theorem forgetRow78 : ForgetRow 78 :=
  (splice 16 forgetSlice78x0 forgetSlice78x16)

private def forgetSlice79x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,4,7,6],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8]]
private theorem forgetSlice79x0 : Span (ForgetGoal 79) 0 16 :=
  checked (ok:=forgetOK 79) (start:=0) forgetSound forgetSlice79x0Data (by decide +kernel)

private def forgetSlice79x16Data : List ForgetWitness := [.cycle [1,5,6],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8],.cycle [1,3,8],.cycle [0,1,8],.cycle [1,2,8],.cycle [0,1,8]]
private theorem forgetSlice79x16 : Span (ForgetGoal 79) 16 32 :=
  checked (ok:=forgetOK 79) (start:=16) forgetSound forgetSlice79x16Data (by decide +kernel)

private theorem forgetRow79 : ForgetRow 79 :=
  (splice 16 forgetSlice79x0 forgetSlice79x16)

private def forgetSlice80x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [2,3,8],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8]]
private theorem forgetSlice80x0 : Span (ForgetGoal 80) 0 16 :=
  checked (ok:=forgetOK 80) (start:=0) forgetSound forgetSlice80x0Data (by decide +kernel)

private def forgetSlice80x16Data : List ForgetWitness := [.low,.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [2,3,8],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [0,7,4,2,5,6,1,8],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8],.cycle [2,3,8],.cycle [0,2,8],.cycle [1,2,8],.cycle [0,2,8]]
private theorem forgetSlice80x16 : Span (ForgetGoal 80) 16 32 :=
  checked (ok:=forgetOK 80) (start:=16) forgetSound forgetSlice80x16Data (by decide +kernel)

private theorem forgetRow80 : ForgetRow 80 :=
  (splice 16 forgetSlice80x0 forgetSlice80x16)

private def forgetSlice81x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [2,3,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8]]
private theorem forgetSlice81x0 : Span (ForgetGoal 81) 0 16 :=
  checked (ok:=forgetOK 81) (start:=0) forgetSound forgetSlice81x0Data (by decide +kernel)

private def forgetSlice81x16Data : List ForgetWitness := [.low,.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [2,3,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [0,7,4,3,5,6,1,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8],.cycle [2,3,8],.cycle [0,3,8],.cycle [1,3,8],.cycle [0,3,8]]
private theorem forgetSlice81x16 : Span (ForgetGoal 81) 16 32 :=
  checked (ok:=forgetOK 81) (start:=16) forgetSound forgetSlice81x16Data (by decide +kernel)

private theorem forgetRow81 : ForgetRow 81 :=
  (splice 16 forgetSlice81x0 forgetSlice81x16)

private def forgetSlice82x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,2,8],.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,3,8],.cycle [0,4,7],.cycle [2,4,3,8],.cycle [0,4,7],.cycle [1,4,2,8],.cycle [0,4,7]]
private theorem forgetSlice82x0 : Span (ForgetGoal 82) 0 16 :=
  checked (ok:=forgetOK 82) (start:=0) forgetSound forgetSlice82x0Data (by decide +kernel)

private def forgetSlice82x16Data : List ForgetWitness := [.low,.cycle [0,4,7],.cycle [1,4,5,6],.cycle [0,4,7],.cycle [4,5,6,7],.cycle [0,4,7],.cycle [1,4,2,8],.cycle [0,4,7],.cycle [4,5,6,7],.cycle [0,4,7],.cycle [1,4,3,8],.cycle [0,4,7],.cycle [2,4,3,8],.cycle [0,4,7],.cycle [1,4,2,8],.cycle [0,4,7]]
private theorem forgetSlice82x16 : Span (ForgetGoal 82) 16 32 :=
  checked (ok:=forgetOK 82) (start:=16) forgetSound forgetSlice82x16Data (by decide +kernel)

private theorem forgetRow82 : ForgetRow 82 :=
  (splice 16 forgetSlice82x0 forgetSlice82x16)

private def forgetSlice83x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6],.low,.cycle [0,5,2,8],.cycle [1,5,6],.cycle [1,5,6],.low,.cycle [0,5,3,8],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,3,8],.cycle [0,5,2,8],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice83x0 : Span (ForgetGoal 83) 0 16 :=
  checked (ok:=forgetOK 83) (start:=0) forgetSound forgetSlice83x0Data (by decide +kernel)

private def forgetSlice83x16Data : List ForgetWitness := [.low,.cycle [0,5,4,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [4,5,6,7],.cycle [0,5,2,8],.cycle [1,5,6],.cycle [1,5,6],.cycle [4,5,6,7],.cycle [0,5,3,8],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,3,8],.cycle [0,5,2,8],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice83x16 : Span (ForgetGoal 83) 16 32 :=
  checked (ok:=forgetOK 83) (start:=16) forgetSound forgetSlice83x16Data (by decide +kernel)

private theorem forgetRow83 : ForgetRow 83 :=
  (splice 16 forgetSlice83x0 forgetSlice83x16)

private def forgetSlice84x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,8,2],.low,.low,.low,.cycle [0,1,8,2],.low,.cycle [0,3,7,4],.cycle [0,3,7,4],.cycle [0,1,8,2]]
private theorem forgetSlice84x0 : Span (ForgetGoal 84) 0 16 :=
  checked (ok:=forgetOK 84) (start:=0) forgetSound forgetSlice84x0Data (by decide +kernel)

private def forgetSlice84x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,8,2],.low,.iso 10 [5,1,3,2,4,6,8,7,0],.iso 10 [5,2,3,1,4,6,8,7,0],.cycle [0,1,8,2],.low,.iso 10 [5,1,4,2,3,6,8,7,0],.iso 10 [5,2,4,1,3,6,8,7,0],.cycle [0,1,8,2],.cycle [0,3,7,4],.cycle [0,3,7,4],.cycle [0,3,7,4],.cycle [0,1,8,2]]
private theorem forgetSlice84x16 : Span (ForgetGoal 84) 16 32 :=
  checked (ok:=forgetOK 84) (start:=16) forgetSound forgetSlice84x16Data (by decide +kernel)

private theorem forgetRow84 : ForgetRow 84 :=
  (splice 16 forgetSlice84x0 forgetSlice84x16)

private def forgetSlice85x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,8],.low,.iso 9 [3,0,4,2,5,6,8,1,7],.cycle [1,2,8],.cycle [1,2,8],.low,.iso 9 [4,0,3,2,5,6,8,1,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,7,4],.cycle [1,3,7,4],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice85x0 : Span (ForgetGoal 85) 0 16 :=
  checked (ok:=forgetOK 85) (start:=0) forgetSound forgetSlice85x0Data (by decide +kernel)

private def forgetSlice85x16Data : List ForgetWitness := [.low,.cycle [1,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,5,6,8],.cycle [1,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,5,6,8],.cycle [1,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,7,4],.cycle [1,3,7,4],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice85x16 : Span (ForgetGoal 85) 16 32 :=
  checked (ok:=forgetOK 85) (start:=16) forgetSound forgetSlice85x16Data (by decide +kernel)

private theorem forgetRow85 : ForgetRow 85 :=
  (splice 16 forgetSlice85x0 forgetSlice85x16)

private def forgetSlice86x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,8],.low,.iso 9 [3,0,4,1,5,6,8,2,7],.cycle [1,2,8],.cycle [1,2,8],.low,.iso 9 [4,0,3,1,5,6,8,2,7],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7,4],.cycle [2,3,7,4],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice86x0 : Span (ForgetGoal 86) 0 16 :=
  checked (ok:=forgetOK 86) (start:=0) forgetSound forgetSlice86x0Data (by decide +kernel)

private def forgetSlice86x16Data : List ForgetWitness := [.low,.cycle [2,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,5,6,8],.cycle [2,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,5,6,8],.cycle [2,5,6,8],.cycle [1,2,8],.cycle [1,2,8],.cycle [2,3,7,4],.cycle [2,3,7,4],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice86x16 : Span (ForgetGoal 86) 16 32 :=
  checked (ok:=forgetOK 86) (start:=16) forgetSound forgetSlice86x16Data (by decide +kernel)

private theorem forgetRow86 : ForgetRow 86 :=
  (splice 16 forgetSlice86x0 forgetSlice86x16)

private def forgetSlice87x0Data : List ForgetWitness := [.low,.low,.low,.iso 9 [1,0,2,4,5,6,7,3,8],.low,.iso 9 [2,0,1,4,5,6,7,3,8],.cycle [1,3,2,8],.cycle [1,3,2,8],.low,.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice87x0 : Span (ForgetGoal 87) 0 16 :=
  checked (ok:=forgetOK 87) (start:=0) forgetSound forgetSlice87x0Data (by decide +kernel)

private def forgetSlice87x16Data : List ForgetWitness := [.low,.cycle [3,5,6,7],.cycle [3,5,6,7],.cycle [3,5,6,7],.cycle [3,5,6,7],.cycle [3,5,6,7],.cycle [1,3,2,8],.cycle [1,3,2,8],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice87x16 : Span (ForgetGoal 87) 16 32 :=
  checked (ok:=forgetOK 87) (start:=16) forgetSound forgetSlice87x16Data (by decide +kernel)

private theorem forgetRow87 : ForgetRow 87 :=
  (splice 16 forgetSlice87x0 forgetSlice87x16)

private def forgetSlice88x0Data : List ForgetWitness := [.low,.low,.low,.iso 9 [1,0,2,3,5,6,7,4,8],.low,.iso 9 [2,0,1,3,5,6,7,4,8],.cycle [1,4,2,8],.cycle [1,4,2,8],.low,.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice88x0 : Span (ForgetGoal 88) 0 16 :=
  checked (ok:=forgetOK 88) (start:=0) forgetSound forgetSlice88x0Data (by decide +kernel)

private def forgetSlice88x16Data : List ForgetWitness := [.low,.cycle [4,5,6,7],.cycle [4,5,6,7],.cycle [4,5,6,7],.cycle [4,5,6,7],.cycle [4,5,6,7],.cycle [1,4,2,8],.cycle [1,4,2,8],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice88x16 : Span (ForgetGoal 88) 16 32 :=
  checked (ok:=forgetOK 88) (start:=16) forgetSound forgetSlice88x16Data (by decide +kernel)

private theorem forgetRow88 : ForgetRow 88 :=
  (splice 16 forgetSlice88x0 forgetSlice88x16)

private def forgetSlice89x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6,8],.low,.cycle [2,5,6,8],.cycle [1,5,2,8],.cycle [1,5,2,8],.low,.cycle [3,5,6,7],.cycle [1,5,6,8],.cycle [1,5,6,8],.cycle [2,5,6,8],.cycle [2,5,6,8],.cycle [1,5,2,8],.cycle [1,5,2,8]]
private theorem forgetSlice89x0 : Span (ForgetGoal 89) 0 16 :=
  checked (ok:=forgetOK 89) (start:=0) forgetSound forgetSlice89x0Data (by decide +kernel)

private def forgetSlice89x16Data : List ForgetWitness := [.low,.cycle [4,5,6,7],.cycle [1,5,6,8],.cycle [1,5,6,8],.cycle [2,5,6,8],.cycle [2,5,6,8],.cycle [1,5,2,8],.cycle [1,5,2,8],.cycle [3,5,4,7],.cycle [3,5,4,7],.cycle [1,5,6,8],.cycle [1,5,6,8],.cycle [2,5,6,8],.cycle [2,5,6,8],.cycle [1,5,2,8],.cycle [1,5,2,8]]
private theorem forgetSlice89x16 : Span (ForgetGoal 89) 16 32 :=
  checked (ok:=forgetOK 89) (start:=16) forgetSound forgetSlice89x16Data (by decide +kernel)

private theorem forgetRow89 : ForgetRow 89 :=
  (splice 16 forgetSlice89x0 forgetSlice89x16)

private def forgetSlice90x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,8],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8]]
private theorem forgetSlice90x0 : Span (ForgetGoal 90) 0 16 :=
  checked (ok:=forgetOK 90) (start:=0) forgetSound forgetSlice90x0Data (by decide +kernel)

private def forgetSlice90x16Data : List ForgetWitness := [.iso 12 [3,2,1,5,4,0,8,9,6,7],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,8],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8]]
private theorem forgetSlice90x16 : Span (ForgetGoal 90) 16 32 :=
  checked (ok:=forgetOK 90) (start:=16) forgetSound forgetSlice90x16Data (by decide +kernel)

private theorem forgetRow90 : ForgetRow 90 :=
  (splice 16 forgetSlice90x0 forgetSlice90x16)

private def forgetSlice91x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,6,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8]]
private theorem forgetSlice91x0 : Span (ForgetGoal 91) 0 16 :=
  checked (ok:=forgetOK 91) (start:=0) forgetSound forgetSlice91x0Data (by decide +kernel)

private def forgetSlice91x16Data : List ForgetWitness := [.cycle [1,5,6,7],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,3,6,5],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8],.cycle [1,4,8],.cycle [0,1,8],.cycle [1,2,7],.cycle [0,1,8]]
private theorem forgetSlice91x16 : Span (ForgetGoal 91) 16 32 :=
  checked (ok:=forgetOK 91) (start:=16) forgetSound forgetSlice91x16Data (by decide +kernel)

private theorem forgetRow91 : ForgetRow 91 :=
  (splice 16 forgetSlice91x0 forgetSlice91x16)

private def forgetSlice92x0Data : List ForgetWitness := [.low,.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [2,3,9],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [0,8,4,2,7,6,3,9],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [2,3,9],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9]]
private theorem forgetSlice92x0 : Span (ForgetGoal 92) 0 16 :=
  checked (ok:=forgetOK 92) (start:=0) forgetSound forgetSlice92x0Data (by decide +kernel)

private def forgetSlice92x16Data : List ForgetWitness := [.cycle [2,5,6,7],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [2,3,9],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [2,5,6,7],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9],.cycle [2,3,9],.cycle [0,2,9],.cycle [1,2,7],.cycle [0,2,9]]
private theorem forgetSlice92x16 : Span (ForgetGoal 92) 16 32 :=
  checked (ok:=forgetOK 92) (start:=16) forgetSound forgetSlice92x16Data (by decide +kernel)

private theorem forgetRow92 : ForgetRow 92 :=
  (splice 16 forgetSlice92x0 forgetSlice92x16)

private def forgetSlice93x0Data : List ForgetWitness := [.low,.cycle [0,3,9],.cycle [1,3,6,7],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [0,8,4,3,6,7,2,9],.cycle [0,3,9],.cycle [1,3,4,8],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9]]
private theorem forgetSlice93x0 : Span (ForgetGoal 93) 0 16 :=
  checked (ok:=forgetOK 93) (start:=0) forgetSound forgetSlice93x0Data (by decide +kernel)

private def forgetSlice93x16Data : List ForgetWitness := [.cycle [3,5,6],.cycle [0,3,9],.cycle [3,5,6],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [3,5,6],.cycle [0,3,9],.cycle [3,5,6],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9],.cycle [2,3,9],.cycle [0,3,9]]
private theorem forgetSlice93x16 : Span (ForgetGoal 93) 16 32 :=
  checked (ok:=forgetOK 93) (start:=16) forgetSound forgetSlice93x16Data (by decide +kernel)

private theorem forgetRow93 : ForgetRow 93 :=
  (splice 16 forgetSlice93x0 forgetSlice93x16)

private def forgetSlice94x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8],.cycle [2,4,3,9],.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8]]
private theorem forgetSlice94x0 : Span (ForgetGoal 94) 0 16 :=
  checked (ok:=forgetOK 94) (start:=0) forgetSound forgetSlice94x0Data (by decide +kernel)

private def forgetSlice94x16Data : List ForgetWitness := [.low,.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8],.cycle [0,8,4,2,7,6,3,9],.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8],.cycle [3,4,5,6],.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8],.cycle [2,4,3,9],.cycle [0,4,8],.cycle [1,4,8],.cycle [0,4,8]]
private theorem forgetSlice94x16 : Span (ForgetGoal 94) 16 32 :=
  checked (ok:=forgetOK 94) (start:=16) forgetSound forgetSlice94x16Data (by decide +kernel)

private theorem forgetRow94 : ForgetRow 94 :=
  (splice 16 forgetSlice94x0 forgetSlice94x16)

private def forgetSlice95x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,8],.low,.cycle [0,5,2,9],.cycle [1,5,2,7],.cycle [0,5,1,8],.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice95x0 : Span (ForgetGoal 95) 0 16 :=
  checked (ok:=forgetOK 95) (start:=0) forgetSound forgetSlice95x0Data (by decide +kernel)

private def forgetSlice95x16Data : List ForgetWitness := [.low,.cycle [0,5,4,8],.cycle [1,5,4,8],.cycle [0,5,1,8],.cycle [2,5,6,7],.cycle [0,5,2,9],.cycle [1,5,2,7],.cycle [0,5,1,8],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice95x16 : Span (ForgetGoal 95) 16 32 :=
  checked (ok:=forgetOK 95) (start:=16) forgetSound forgetSlice95x16Data (by decide +kernel)

private theorem forgetRow95 : ForgetRow 95 :=
  (splice 16 forgetSlice95x0 forgetSlice95x16)

theorem forgetGroup48 : Span ForgetRow 48 96 :=
  (splice 72 (splice 60 (splice 54 (splice 51 (splice 49 (rowUnit 48 forgetRow48) (splice 50 (rowUnit 49 forgetRow49) (rowUnit 50 forgetRow50))) (splice 52 (rowUnit 51 forgetRow51) (splice 53 (rowUnit 52 forgetRow52) (rowUnit 53 forgetRow53)))) (splice 57 (splice 55 (rowUnit 54 forgetRow54) (splice 56 (rowUnit 55 forgetRow55) (rowUnit 56 forgetRow56))) (splice 58 (rowUnit 57 forgetRow57) (splice 59 (rowUnit 58 forgetRow58) (rowUnit 59 forgetRow59))))) (splice 66 (splice 63 (splice 61 (rowUnit 60 forgetRow60) (splice 62 (rowUnit 61 forgetRow61) (rowUnit 62 forgetRow62))) (splice 64 (rowUnit 63 forgetRow63) (splice 65 (rowUnit 64 forgetRow64) (rowUnit 65 forgetRow65)))) (splice 69 (splice 67 (rowUnit 66 forgetRow66) (splice 68 (rowUnit 67 forgetRow67) (rowUnit 68 forgetRow68))) (splice 70 (rowUnit 69 forgetRow69) (splice 71 (rowUnit 70 forgetRow70) (rowUnit 71 forgetRow71)))))) (splice 84 (splice 78 (splice 75 (splice 73 (rowUnit 72 forgetRow72) (splice 74 (rowUnit 73 forgetRow73) (rowUnit 74 forgetRow74))) (splice 76 (rowUnit 75 forgetRow75) (splice 77 (rowUnit 76 forgetRow76) (rowUnit 77 forgetRow77)))) (splice 81 (splice 79 (rowUnit 78 forgetRow78) (splice 80 (rowUnit 79 forgetRow79) (rowUnit 80 forgetRow80))) (splice 82 (rowUnit 81 forgetRow81) (splice 83 (rowUnit 82 forgetRow82) (rowUnit 83 forgetRow83))))) (splice 90 (splice 87 (splice 85 (rowUnit 84 forgetRow84) (splice 86 (rowUnit 85 forgetRow85) (rowUnit 86 forgetRow86))) (splice 88 (rowUnit 87 forgetRow87) (splice 89 (rowUnit 88 forgetRow88) (rowUnit 89 forgetRow89)))) (splice 93 (splice 91 (rowUnit 90 forgetRow90) (splice 92 (rowUnit 91 forgetRow91) (rowUnit 92 forgetRow92))) (splice 94 (rowUnit 93 forgetRow93) (splice 95 (rowUnit 94 forgetRow94) (rowUnit 95 forgetRow95)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
