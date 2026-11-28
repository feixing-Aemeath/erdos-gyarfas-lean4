import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice96x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,2],.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,9,3],.cycle [0,2,9,3],.cycle [0,1,9,2]]
private theorem forgetSlice96x0 : Span (ForgetGoal 96) 0 16 :=
  checked (ok:=forgetOK 96) (start:=0) forgetSound forgetSlice96x0Data (by decide +kernel)

private def forgetSlice96x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,2],.low,.cycle [0,1,9,3],.cycle [0,2,7,5],.cycle [0,1,9,2],.low,.cycle [0,1,9,2,7,6,8,4],.cycle [0,2,7,5],.cycle [0,1,9,2],.cycle [0,3,8,4],.cycle [0,1,9,3],.cycle [0,2,7,5],.cycle [0,1,9,2]]
private theorem forgetSlice96x16 : Span (ForgetGoal 96) 16 32 :=
  checked (ok:=forgetOK 96) (start:=16) forgetSound forgetSlice96x16Data (by decide +kernel)

private theorem forgetRow96 : ForgetRow 96 :=
  (splice 16 forgetSlice96x0 forgetSlice96x16)

private def forgetSlice97x0Data : List ForgetWitness := [.low,.iso 13 [2,3,5,4,0,1,9,8,7,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice97x0 : Span (ForgetGoal 97) 0 16 :=
  checked (ok:=forgetOK 97) (start:=0) forgetSound forgetSlice97x0Data (by decide +kernel)

private def forgetSlice97x16Data : List ForgetWitness := [.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice97x16 : Span (ForgetGoal 97) 16 32 :=
  checked (ok:=forgetOK 97) (start:=16) forgetSound forgetSlice97x16Data (by decide +kernel)

private theorem forgetRow97 : ForgetRow 97 :=
  (splice 16 forgetSlice97x0 forgetSlice97x16)

private def forgetSlice98x0Data : List ForgetWitness := [.low,.iso 14 [3,1,4,0,5,2,6,7,8,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,6,7,2,4,8,3,9],.cycle [1,6,7,2,4,8,3,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice98x0 : Span (ForgetGoal 98) 0 16 :=
  checked (ok:=forgetOK 98) (start:=0) forgetSound forgetSlice98x0Data (by decide +kernel)

private def forgetSlice98x16Data : List ForgetWitness := [.cycle [2,5,7],.cycle [2,5,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,7],.cycle [2,5,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice98x16 : Span (ForgetGoal 98) 16 32 :=
  checked (ok:=forgetOK 98) (start:=16) forgetSound forgetSlice98x16Data (by decide +kernel)

private theorem forgetRow98 : ForgetRow 98 :=
  (splice 16 forgetSlice98x0 forgetSlice98x16)

private def forgetSlice99x0Data : List ForgetWitness := [.low,.iso 14 [2,1,5,0,4,3,6,8,7,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice99x0 : Span (ForgetGoal 99) 0 16 :=
  checked (ok:=forgetOK 99) (start:=0) forgetSound forgetSlice99x0Data (by decide +kernel)

private def forgetSlice99x16Data : List ForgetWitness := [.cycle [1,6,8,3,5,7,2,9],.cycle [1,6,8,3,5,7,2,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,8],.cycle [3,4,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice99x16 : Span (ForgetGoal 99) 16 32 :=
  checked (ok:=forgetOK 99) (start:=16) forgetSound forgetSlice99x16Data (by decide +kernel)

private theorem forgetRow99 : ForgetRow 99 :=
  (splice 16 forgetSlice99x0 forgetSlice99x16)

private def forgetSlice100x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [1,6,7,2,4,8,3,9],.cycle [1,4,2,9],.cycle [1,4,2,9],.low,.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice100x0 : Span (ForgetGoal 100) 0 16 :=
  checked (ok:=forgetOK 100) (start:=0) forgetSound forgetSlice100x0Data (by decide +kernel)

private def forgetSlice100x16Data : List ForgetWitness := [.low,.cycle [1,6,7,5,4,8,3,9],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,5,7],.cycle [2,4,5,7],.cycle [1,4,2,9],.cycle [1,4,2,9],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice100x16 : Span (ForgetGoal 100) 16 32 :=
  checked (ok:=forgetOK 100) (start:=16) forgetSound forgetSlice100x16Data (by decide +kernel)

private theorem forgetRow100 : ForgetRow 100 :=
  (splice 16 forgetSlice100x0 forgetSlice100x16)

private def forgetSlice101x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7,6],.low,.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7],.low,.cycle [1,6,8,3,5,7,2,9],.cycle [1,5,3,9],.cycle [1,5,3,9],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7]]
private theorem forgetSlice101x0 : Span (ForgetGoal 101) 0 16 :=
  checked (ok:=forgetOK 101) (start:=0) forgetSound forgetSlice101x0Data (by decide +kernel)

private def forgetSlice101x16Data : List ForgetWitness := [.low,.cycle [1,6,7,5,4,8,3,9],.cycle [1,5,7,6],.cycle [1,5,7,6],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7],.cycle [3,5,4,8],.cycle [3,5,4,8],.cycle [1,5,3,9],.cycle [1,5,3,9],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7],.cycle [2,5,7]]
private theorem forgetSlice101x16 : Span (ForgetGoal 101) 16 32 :=
  checked (ok:=forgetOK 101) (start:=16) forgetSound forgetSlice101x16Data (by decide +kernel)

private theorem forgetRow101 : ForgetRow 101 :=
  (splice 16 forgetSlice101x0 forgetSlice101x16)

private def forgetSlice102x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [0,2,7,6],.cycle [0,1,9],.cycle [0,3,8,6],.cycle [0,1,9],.cycle [0,2,7,6],.cycle [0,1,9],.cycle [0,4,8,6],.cycle [0,1,9],.cycle [0,2,7,6],.cycle [0,1,9],.cycle [0,3,8,4],.cycle [0,1,9],.cycle [0,2,7,6],.cycle [0,1,9]]
private theorem forgetSlice102x0 : Span (ForgetGoal 102) 0 16 :=
  checked (ok:=forgetOK 102) (start:=0) forgetSound forgetSlice102x0Data (by decide +kernel)

private def forgetSlice102x16Data : List ForgetWitness := [.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9]]
private theorem forgetSlice102x16 : Span (ForgetGoal 102) 16 32 :=
  checked (ok:=forgetOK 102) (start:=16) forgetSound forgetSlice102x16Data (by decide +kernel)

private theorem forgetRow102 : ForgetRow 102 :=
  (splice 16 forgetSlice102x0 forgetSlice102x16)

private def forgetSlice103x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.iso 15 [0,3,4,5,2,6,1,7,8,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.iso 15 [0,4,3,5,2,6,1,7,8,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.cycle [1,3,8,4],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9]]
private theorem forgetSlice103x0 : Span (ForgetGoal 103) 0 16 :=
  checked (ok:=forgetOK 103) (start:=0) forgetSound forgetSlice103x0Data (by decide +kernel)

private def forgetSlice103x16Data : List ForgetWitness := [.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9],.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,7],.cycle [0,1,9]]
private theorem forgetSlice103x16 : Span (ForgetGoal 103) 16 32 :=
  checked (ok:=forgetOK 103) (start:=16) forgetSound forgetSlice103x16Data (by decide +kernel)

private theorem forgetRow103 : ForgetRow 103 :=
  (splice 16 forgetSlice103x0 forgetSlice103x16)

private def forgetSlice104x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7],.low,.cycle [0,2,7,6],.cycle [1,2,7],.cycle [1,2,7],.low,.cycle [0,2,7,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,8,4],.cycle [0,2,7,6],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice104x0 : Span (ForgetGoal 104) 0 16 :=
  checked (ok:=forgetOK 104) (start:=0) forgetSound forgetSlice104x0Data (by decide +kernel)

private def forgetSlice104x16Data : List ForgetWitness := [.low,.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [0,6,8,3,2,7,1,9],.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [0,6,8,4,2,7,1,9],.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,8,4],.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice104x16 : Span (ForgetGoal 104) 16 32 :=
  checked (ok:=forgetOK 104) (start:=16) forgetSound forgetSlice104x16Data (by decide +kernel)

private theorem forgetRow104 : ForgetRow 104 :=
  (splice 16 forgetSlice104x0 forgetSlice104x16)

private def forgetSlice105x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,9],.low,.cycle [0,3,8,6],.cycle [1,3,2,7],.cycle [0,3,1,9],.low,.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice105x0 : Span (ForgetGoal 105) 0 16 :=
  checked (ok:=forgetOK 105) (start:=0) forgetSound forgetSlice105x0Data (by decide +kernel)

private def forgetSlice105x16Data : List ForgetWitness := [.low,.cycle [0,3,5,9],.cycle [1,3,5,9],.cycle [0,3,1,9],.cycle [0,6,8,3,2,7,1,9],.cycle [0,3,5,9],.cycle [1,3,2,7],.cycle [0,3,1,9],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice105x16 : Span (ForgetGoal 105) 16 32 :=
  checked (ok:=forgetOK 105) (start:=16) forgetSound forgetSlice105x16Data (by decide +kernel)

private theorem forgetRow105 : ForgetRow 105 :=
  (splice 16 forgetSlice105x0 forgetSlice105x16)

private def forgetSlice106x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,9],.low,.cycle [0,4,8,6],.cycle [1,4,2,7],.cycle [0,4,1,9],.low,.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice106x0 : Span (ForgetGoal 106) 0 16 :=
  checked (ok:=forgetOK 106) (start:=0) forgetSound forgetSlice106x0Data (by decide +kernel)

private def forgetSlice106x16Data : List ForgetWitness := [.low,.cycle [0,4,5,9],.cycle [1,4,5,9],.cycle [0,4,1,9],.cycle [0,6,8,4,2,7,1,9],.cycle [0,4,5,9],.cycle [1,4,2,7],.cycle [0,4,1,9],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8],.cycle [3,4,8]]
private theorem forgetSlice106x16 : Span (ForgetGoal 106) 16 32 :=
  checked (ok:=forgetOK 106) (start:=16) forgetSound forgetSlice106x16Data (by decide +kernel)

private theorem forgetRow106 : ForgetRow 106 :=
  (splice 16 forgetSlice106x0 forgetSlice106x16)

private def forgetSlice107x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.iso 12 [1,2,3,0,4,6,8,7,9,5],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9]]
private theorem forgetSlice107x0 : Span (ForgetGoal 107) 0 16 :=
  checked (ok:=forgetOK 107) (start:=0) forgetSound forgetSlice107x0Data (by decide +kernel)

private def forgetSlice107x16Data : List ForgetWitness := [.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.iso 12 [1,2,4,0,3,6,8,7,9,5],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [3,5,4,8],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [3,5,4,8],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9]]
private theorem forgetSlice107x16 : Span (ForgetGoal 107) 16 32 :=
  checked (ok:=forgetOK 107) (start:=16) forgetSound forgetSlice107x16Data (by decide +kernel)

private theorem forgetRow107 : ForgetRow 107 :=
  (splice 16 forgetSlice107x0 forgetSlice107x16)

private def forgetSlice108x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.iso 14 [1,3,4,5,2,6,0,8,9,7],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,4,9],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,4,9],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9]]
private theorem forgetSlice108x0 : Span (ForgetGoal 108) 0 16 :=
  checked (ok:=forgetOK 108) (start:=0) forgetSound forgetSlice108x0Data (by decide +kernel)

private def forgetSlice108x16Data : List ForgetWitness := [.cycle [0,5,6,8],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,5,6,8],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,4,9],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9],.cycle [0,4,9],.cycle [0,1,9],.cycle [0,2,8],.cycle [0,1,9]]
private theorem forgetSlice108x16 : Span (ForgetGoal 108) 16 32 :=
  checked (ok:=forgetOK 108) (start:=16) forgetSound forgetSlice108x16Data (by decide +kernel)

private theorem forgetRow108 : ForgetRow 108 :=
  (splice 16 forgetSlice108x0 forgetSlice108x16)

private def forgetSlice109x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.iso 14 [0,2,4,5,3,6,1,7,9,8],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,4,9],.cycle [0,1,9],.cycle [1,4,9],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9]]
private theorem forgetSlice109x0 : Span (ForgetGoal 109) 0 16 :=
  checked (ok:=forgetOK 109) (start:=0) forgetSound forgetSlice109x0Data (by decide +kernel)

private def forgetSlice109x16Data : List ForgetWitness := [.cycle [1,5,6,7],.cycle [0,1,9],.cycle [1,5,6,7],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,4,9],.cycle [0,1,9],.cycle [1,4,9],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9],.cycle [1,3,7],.cycle [0,1,9]]
private theorem forgetSlice109x16 : Span (ForgetGoal 109) 16 32 :=
  checked (ok:=forgetOK 109) (start:=16) forgetSound forgetSlice109x16Data (by decide +kernel)

private theorem forgetRow109 : ForgetRow 109 :=
  (splice 16 forgetSlice109x0 forgetSlice109x16)

private def forgetSlice110x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,3,7],.cycle [0,2,8],.low,.cycle [0,2,8],.cycle [1,2,4,9],.cycle [0,2,8],.cycle [0,8,6,7,3,2,4,9],.cycle [0,2,8],.cycle [1,2,3,7],.cycle [0,2,8]]
private theorem forgetSlice110x0 : Span (ForgetGoal 110) 0 16 :=
  checked (ok:=forgetOK 110) (start:=0) forgetSound forgetSlice110x0Data (by decide +kernel)

private def forgetSlice110x16Data : List ForgetWitness := [.low,.cycle [0,2,8],.cycle [2,5,6,8],.cycle [0,2,8],.cycle [2,5,6,8],.cycle [0,2,8],.cycle [1,2,3,7],.cycle [0,2,8],.cycle [2,5,6,8],.cycle [0,2,8],.cycle [1,2,4,9],.cycle [0,2,8],.cycle [2,5,6,8],.cycle [0,2,8],.cycle [1,2,3,7],.cycle [0,2,8]]
private theorem forgetSlice110x16 : Span (ForgetGoal 110) 16 32 :=
  checked (ok:=forgetOK 110) (start:=16) forgetSound forgetSlice110x16Data (by decide +kernel)

private theorem forgetRow110 : ForgetRow 110 :=
  (splice 16 forgetSlice110x0 forgetSlice110x16)

private def forgetSlice111x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,7],.low,.cycle [0,3,2,8],.cycle [1,3,7],.cycle [1,3,7],.low,.cycle [0,3,4,9],.cycle [1,3,7],.cycle [1,3,7],.cycle [1,7,6,8,2,3,4,9],.cycle [0,3,2,8],.cycle [1,3,7],.cycle [1,3,7]]
private theorem forgetSlice111x0 : Span (ForgetGoal 111) 0 16 :=
  checked (ok:=forgetOK 111) (start:=0) forgetSound forgetSlice111x0Data (by decide +kernel)

private def forgetSlice111x16Data : List ForgetWitness := [.low,.cycle [3,5,6,7],.cycle [1,3,7],.cycle [1,3,7],.cycle [3,5,6,7],.cycle [0,3,2,8],.cycle [1,3,7],.cycle [1,3,7],.cycle [3,5,6,7],.cycle [0,3,4,9],.cycle [1,3,7],.cycle [1,3,7],.cycle [3,5,6,7],.cycle [0,3,2,8],.cycle [1,3,7],.cycle [1,3,7]]
private theorem forgetSlice111x16 : Span (ForgetGoal 111) 16 32 :=
  checked (ok:=forgetOK 111) (start:=16) forgetSound forgetSlice111x16Data (by decide +kernel)

private theorem forgetRow111 : ForgetRow 111 :=
  (splice 16 forgetSlice111x0 forgetSlice111x16)

private def forgetSlice112x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9],.cycle [0,8,2,4,3,7,1,9],.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9]]
private theorem forgetSlice112x0 : Span (ForgetGoal 112) 0 16 :=
  checked (ok:=forgetOK 112) (start:=0) forgetSound forgetSlice112x0Data (by decide +kernel)

private def forgetSlice112x16Data : List ForgetWitness := [.low,.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9],.iso 12 [2,0,1,5,3,6,7,8,4,9],.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9],.iso 12 [3,1,0,5,2,6,8,7,4,9],.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9],.cycle [0,8,2,4,3,7,1,9],.cycle [0,4,9],.cycle [1,4,9],.cycle [0,4,9]]
private theorem forgetSlice112x16 : Span (ForgetGoal 112) 16 32 :=
  checked (ok:=forgetOK 112) (start:=16) forgetSound forgetSlice112x16Data (by decide +kernel)

private theorem forgetRow112 : ForgetRow 112 :=
  (splice 16 forgetSlice112x0 forgetSlice112x16)

private def forgetSlice113x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,9],.low,.cycle [0,5,2,8],.cycle [1,5,6,7],.cycle [0,5,1,9],.low,.cycle [0,5,6,8],.cycle [1,5,3,7],.cycle [0,5,1,9],.cycle [2,5,6,8],.cycle [0,5,2,8],.cycle [1,5,3,7],.cycle [0,5,1,9]]
private theorem forgetSlice113x0 : Span (ForgetGoal 113) 0 16 :=
  checked (ok:=forgetOK 113) (start:=0) forgetSound forgetSlice113x0Data (by decide +kernel)

private def forgetSlice113x16Data : List ForgetWitness := [.low,.cycle [0,5,4,9],.cycle [1,5,4,9],.cycle [0,5,1,9],.cycle [2,5,6,8],.cycle [0,5,2,8],.cycle [1,5,4,9],.cycle [0,5,1,9],.cycle [3,5,6,7],.cycle [0,5,4,9],.cycle [1,5,3,7],.cycle [0,5,1,9],.cycle [2,5,6,8],.cycle [0,5,2,8],.cycle [1,5,3,7],.cycle [0,5,1,9]]
private theorem forgetSlice113x16 : Span (ForgetGoal 113) 16 32 :=
  checked (ok:=forgetOK 113) (start:=16) forgetSound forgetSlice113x16Data (by decide +kernel)

private theorem forgetRow113 : ForgetRow 113 :=
  (splice 16 forgetSlice113x0 forgetSlice113x16)

private def forgetSlice114x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8,1,7,6,5,9],.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7]]
private theorem forgetSlice114x0 : Span (ForgetGoal 114) 0 16 :=
  checked (ok:=forgetOK 114) (start:=0) forgetSound forgetSlice114x0Data (by decide +kernel)

private def forgetSlice114x16Data : List ForgetWitness := [.cycle [0,5,9],.cycle [0,1,7],.cycle [0,5,9],.cycle [0,1,7],.cycle [0,5,9],.cycle [0,1,7],.cycle [0,5,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7],.cycle [0,4,9],.cycle [0,1,7]]
private theorem forgetSlice114x16 : Span (ForgetGoal 114) 16 32 :=
  checked (ok:=forgetOK 114) (start:=16) forgetSound forgetSlice114x16Data (by decide +kernel)

private theorem forgetRow114 : ForgetRow 114 :=
  (splice 16 forgetSlice114x0 forgetSlice114x16)

private def forgetSlice115x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,6,7],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [0,7,6,5,8,1,4,9],.cycle [0,1,7],.cycle [1,2,6,7],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7]]
private theorem forgetSlice115x0 : Span (ForgetGoal 115) 0 16 :=
  checked (ok:=forgetOK 115) (start:=0) forgetSound forgetSlice115x0Data (by decide +kernel)

private def forgetSlice115x16Data : List ForgetWitness := [.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,5,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7],.cycle [1,3,8],.cycle [0,1,7]]
private theorem forgetSlice115x16 : Span (ForgetGoal 115) 16 32 :=
  checked (ok:=forgetOK 115) (start:=16) forgetSound forgetSlice115x16Data (by decide +kernel)

private theorem forgetRow115 : ForgetRow 115 :=
  (splice 16 forgetSlice115x0 forgetSlice115x16)

private def forgetSlice116x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,1,7],.low,.cycle [0,2,6,7],.cycle [1,2,3,8],.cycle [0,2,1,7],.low,.cycle [0,2,4,9],.cycle [1,2,6,7],.cycle [0,2,1,7],.cycle [0,7,1,8,3,2,4,9],.cycle [0,2,4,9],.cycle [1,2,3,8],.cycle [0,2,1,7]]
private theorem forgetSlice116x0 : Span (ForgetGoal 116) 0 16 :=
  checked (ok:=forgetOK 116) (start:=0) forgetSound forgetSlice116x0Data (by decide +kernel)

private def forgetSlice116x16Data : List ForgetWitness := [.low,.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6]]
private theorem forgetSlice116x16 : Span (ForgetGoal 116) 16 32 :=
  checked (ok:=forgetOK 116) (start:=16) forgetSound forgetSlice116x16Data (by decide +kernel)

private theorem forgetRow116 : ForgetRow 116 :=
  (splice 16 forgetSlice116x0 forgetSlice116x16)

private def forgetSlice117x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8],.low,.cycle [0,3,2,6,5,8,1,7],.cycle [1,3,8],.cycle [1,3,8],.low,.cycle [0,3,4,9],.cycle [1,3,8],.cycle [1,3,8],.cycle [0,7,6,2,3,8,5,9],.cycle [0,3,4,9],.cycle [1,3,8],.cycle [1,3,8]]
private theorem forgetSlice117x0 : Span (ForgetGoal 117) 0 16 :=
  checked (ok:=forgetOK 117) (start:=0) forgetSound forgetSlice117x0Data (by decide +kernel)

private def forgetSlice117x16Data : List ForgetWitness := [.low,.cycle [3,5,8],.cycle [1,3,8],.cycle [1,3,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,3,8],.cycle [1,3,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,3,8],.cycle [1,3,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [1,3,8],.cycle [1,3,8]]
private theorem forgetSlice117x16 : Span (ForgetGoal 117) 16 32 :=
  checked (ok:=forgetOK 117) (start:=16) forgetSound forgetSlice117x16Data (by decide +kernel)

private theorem forgetRow117 : ForgetRow 117 :=
  (splice 16 forgetSlice117x0 forgetSlice117x16)

private def forgetSlice118x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [0,7,1,4,2,6,5,9],.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [1,4,3,8],.cycle [0,4,9],.cycle [0,7,6,5,8,3,4,9],.cycle [0,4,9],.cycle [1,4,3,8],.cycle [0,4,9]]
private theorem forgetSlice118x0 : Span (ForgetGoal 118) 0 16 :=
  checked (ok:=forgetOK 118) (start:=0) forgetSound forgetSlice118x0Data (by decide +kernel)

private def forgetSlice118x16Data : List ForgetWitness := [.low,.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9],.cycle [4,5,9],.cycle [0,4,9]]
private theorem forgetSlice118x16 : Span (ForgetGoal 118) 16 32 :=
  checked (ok:=forgetOK 118) (start:=16) forgetSound forgetSlice118x16Data (by decide +kernel)

private theorem forgetRow118 : ForgetRow 118 :=
  (splice 16 forgetSlice118x0 forgetSlice118x16)

private def forgetSlice119x0Data : List ForgetWitness := [.iso 13 [0,1,4,3,2,6,7,8,9,5],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [2,5,6],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [3,5,8],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [2,5,6],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9]]
private theorem forgetSlice119x0 : Span (ForgetGoal 119) 0 16 :=
  checked (ok:=forgetOK 119) (start:=0) forgetSound forgetSlice119x0Data (by decide +kernel)

private def forgetSlice119x16Data : List ForgetWitness := [.cycle [4,5,9],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [2,5,6],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [3,5,8],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9],.cycle [2,5,6],.cycle [0,5,9],.cycle [1,5,8],.cycle [0,5,9]]
private theorem forgetSlice119x16 : Span (ForgetGoal 119) 16 32 :=
  checked (ok:=forgetOK 119) (start:=16) forgetSound forgetSlice119x16Data (by decide +kernel)

private theorem forgetRow119 : ForgetRow 119 :=
  (splice 16 forgetSlice119x0 forgetSlice119x16)

private def forgetSlice120x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,3,8,6],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,4,7,6],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,3,8,6],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9]]
private theorem forgetSlice120x0 : Span (ForgetGoal 120) 0 16 :=
  checked (ok:=forgetOK 120) (start:=0) forgetSound forgetSlice120x0Data (by decide +kernel)

private def forgetSlice120x16Data : List ForgetWitness := [.cycle [0,5,9],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9],.cycle [0,5,9],.cycle [0,1,9],.cycle [0,2,9],.cycle [0,1,9]]
private theorem forgetSlice120x16 : Span (ForgetGoal 120) 16 32 :=
  checked (ok:=forgetOK 120) (start:=16) forgetSound forgetSlice120x16Data (by decide +kernel)

private theorem forgetRow120 : ForgetRow 120 :=
  (splice 16 forgetSlice120x0 forgetSlice120x16)

private def forgetSlice121x0Data : List ForgetWitness := [.low,.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [0,6,7,1,3,8,2,9],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [1,4,7],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [1,4,7],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9]]
private theorem forgetSlice121x0 : Span (ForgetGoal 121) 0 16 :=
  checked (ok:=forgetOK 121) (start:=0) forgetSound forgetSlice121x0Data (by decide +kernel)

private def forgetSlice121x16Data : List ForgetWitness := [.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [1,5,9],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [1,4,7],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9],.cycle [1,4,7],.cycle [0,1,9],.cycle [1,2,9],.cycle [0,1,9]]
private theorem forgetSlice121x16 : Span (ForgetGoal 121) 16 32 :=
  checked (ok:=forgetOK 121) (start:=16) forgetSound forgetSlice121x16Data (by decide +kernel)

private theorem forgetRow121 : ForgetRow 121 :=
  (splice 16 forgetSlice121x0 forgetSlice121x16)

private def forgetSlice122x0Data : List ForgetWitness := [.low,.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [2,3,8],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [0,6,8,2,4,7,1,9],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [2,3,8],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9]]
private theorem forgetSlice122x0 : Span (ForgetGoal 122) 0 16 :=
  checked (ok:=forgetOK 122) (start:=0) forgetSound forgetSlice122x0Data (by decide +kernel)

private def forgetSlice122x16Data : List ForgetWitness := [.cycle [2,5,9],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [2,3,8],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [2,5,9],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9],.cycle [2,3,8],.cycle [0,2,9],.cycle [1,2,9],.cycle [0,2,9]]
private theorem forgetSlice122x16 : Span (ForgetGoal 122) 16 32 :=
  checked (ok:=forgetOK 122) (start:=16) forgetSound forgetSlice122x16Data (by decide +kernel)

private theorem forgetRow122 : ForgetRow 122 :=
  (splice 16 forgetSlice122x0 forgetSlice122x16)

private def forgetSlice123x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,9],.low,.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.low,.cycle [0,3,8,6],.cycle [1,3,4,7],.cycle [0,3,1,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8]]
private theorem forgetSlice123x0 : Span (ForgetGoal 123) 0 16 :=
  checked (ok:=forgetOK 123) (start:=0) forgetSound forgetSlice123x0Data (by decide +kernel)

private def forgetSlice123x16Data : List ForgetWitness := [.low,.cycle [0,3,5,9],.cycle [1,3,5,9],.cycle [0,3,1,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [0,6,7,4,3,8,2,9],.cycle [0,3,5,9],.cycle [1,3,4,7],.cycle [0,3,1,9],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8],.cycle [2,3,8]]
private theorem forgetSlice123x16 : Span (ForgetGoal 123) 16 32 :=
  checked (ok:=forgetOK 123) (start:=16) forgetSound forgetSlice123x16Data (by decide +kernel)

private theorem forgetRow123 : ForgetRow 123 :=
  (splice 16 forgetSlice123x0 forgetSlice123x16)

private def forgetSlice124x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7],.low,.cycle [0,4,2,9],.cycle [1,4,7],.cycle [1,4,7],.low,.cycle [0,4,7,6],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,3,8],.cycle [0,4,2,9],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice124x0 : Span (ForgetGoal 124) 0 16 :=
  checked (ok:=forgetOK 124) (start:=0) forgetSound forgetSlice124x0Data (by decide +kernel)

private def forgetSlice124x16Data : List ForgetWitness := [.low,.cycle [0,4,5,9],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,5,9],.cycle [0,4,2,9],.cycle [1,4,7],.cycle [1,4,7],.cycle [0,6,7,4,3,8,2,9],.cycle [0,4,5,9],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,3,8],.cycle [0,4,2,9],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice124x16 : Span (ForgetGoal 124) 16 32 :=
  checked (ok:=forgetOK 124) (start:=16) forgetSound forgetSlice124x16Data (by decide +kernel)

private theorem forgetRow124 : ForgetRow 124 :=
  (splice 16 forgetSlice124x0 forgetSlice124x16)

private def forgetSlice125x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [2,5,9],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9]]
private theorem forgetSlice125x0 : Span (ForgetGoal 125) 0 16 :=
  checked (ok:=forgetOK 125) (start:=0) forgetSound forgetSlice125x0Data (by decide +kernel)

private def forgetSlice125x16Data : List ForgetWitness := [.low,.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [2,5,9],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [1,7,4,5,3,8,2,9],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9],.cycle [2,5,9],.cycle [0,5,9],.cycle [1,5,9],.cycle [0,5,9]]
private theorem forgetSlice125x16 : Span (ForgetGoal 125) 16 32 :=
  checked (ok:=forgetOK 125) (start:=16) forgetSound forgetSlice125x16Data (by decide +kernel)

private theorem forgetRow125 : ForgetRow 125 :=
  (splice 16 forgetSlice125x0 forgetSlice125x16)

private def forgetSlice126x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,3],.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,1,6,3],.cycle [0,2,8,4],.cycle [0,1,6,3]]
private theorem forgetSlice126x0 : Span (ForgetGoal 126) 0 16 :=
  checked (ok:=forgetOK 126) (start:=0) forgetSound forgetSlice126x0Data (by decide +kernel)

private def forgetSlice126x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,1,6,3],.cycle [0,3,9,5],.cycle [0,1,6,3],.low,.cycle [0,1,6,8,2,7,9,5],.cycle [0,2,8,4],.cycle [0,1,7,2],.cycle [0,3,9,5],.cycle [0,1,6,3],.cycle [0,2,8,4],.cycle [0,1,6,3]]
private theorem forgetSlice126x16 : Span (ForgetGoal 126) 16 32 :=
  checked (ok:=forgetOK 126) (start:=16) forgetSound forgetSlice126x16Data (by decide +kernel)

private theorem forgetRow126 : ForgetRow 126 :=
  (splice 16 forgetSlice126x0 forgetSlice126x16)

private def forgetSlice127x0Data : List ForgetWitness := [.low,.iso 15 [2,3,5,4,0,7,6,1,9,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice127x0 : Span (ForgetGoal 127) 0 16 :=
  checked (ok:=forgetOK 127) (start:=0) forgetSound forgetSlice127x0Data (by decide +kernel)

private def forgetSlice127x16Data : List ForgetWitness := [.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice127x16 : Span (ForgetGoal 127) 16 32 :=
  checked (ok:=forgetOK 127) (start:=16) forgetSound forgetSlice127x16Data (by decide +kernel)

private theorem forgetRow127 : ForgetRow 127 :=
  (splice 16 forgetSlice127x0 forgetSlice127x16)

private def forgetSlice128x0Data : List ForgetWitness := [.low,.iso 14 [3,1,5,4,0,8,7,2,9,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,8],.cycle [2,3,6,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8],.cycle [2,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8],.cycle [2,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice128x0 : Span (ForgetGoal 128) 0 16 :=
  checked (ok:=forgetOK 128) (start:=0) forgetSound forgetSlice128x0Data (by decide +kernel)

private def forgetSlice128x16Data : List ForgetWitness := [.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,8],.cycle [2,3,6,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8],.cycle [2,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8],.cycle [2,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice128x16 : Span (ForgetGoal 128) 16 32 :=
  checked (ok:=forgetOK 128) (start:=16) forgetSound forgetSlice128x16Data (by decide +kernel)

private theorem forgetRow128 : ForgetRow 128 :=
  (splice 16 forgetSlice128x0 forgetSlice128x16)

private def forgetSlice129x0Data : List ForgetWitness := [.low,.iso 14 [2,1,4,5,0,9,6,3,8,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6,8],.cycle [2,3,6,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,4,8,6],.cycle [3,4,8,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,4,8],.cycle [2,3,4,8],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice129x0 : Span (ForgetGoal 129) 0 16 :=
  checked (ok:=forgetOK 129) (start:=0) forgetSound forgetSlice129x0Data (by decide +kernel)

private def forgetSlice129x16Data : List ForgetWitness := [.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice129x16 : Span (ForgetGoal 129) 16 32 :=
  checked (ok:=forgetOK 129) (start:=16) forgetSound forgetSlice129x16Data (by decide +kernel)

private theorem forgetRow129 : ForgetRow 129 :=
  (splice 16 forgetSlice129x0 forgetSlice129x16)

private def forgetSlice130x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8,6],.low,.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8],.low,.cycle [3,4,8,6],.cycle [1,4,3,6],.cycle [1,4,3,6],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8]]
private theorem forgetSlice130x0 : Span (ForgetGoal 130) 0 16 :=
  checked (ok:=forgetOK 130) (start:=0) forgetSound forgetSlice130x0Data (by decide +kernel)

private def forgetSlice130x16Data : List ForgetWitness := [.low,.iso 12 [1,3,5,2,0,8,4,6,7,9],.cycle [1,4,8,6],.cycle [1,4,8,6],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8],.cycle [3,4,5,9],.cycle [3,4,5,9],.cycle [1,4,3,6],.cycle [1,4,3,6],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8],.cycle [2,4,8]]
private theorem forgetSlice130x16 : Span (ForgetGoal 130) 16 32 :=
  checked (ok:=forgetOK 130) (start:=16) forgetSound forgetSlice130x16Data (by decide +kernel)

private theorem forgetRow130 : ForgetRow 130 :=
  (splice 16 forgetSlice130x0 forgetSlice130x16)

private def forgetSlice131x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,7],.low,.cycle [2,5,9,7],.cycle [1,5,2,7],.cycle [1,5,2,7],.low,.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9]]
private theorem forgetSlice131x0 : Span (ForgetGoal 131) 0 16 :=
  checked (ok:=forgetOK 131) (start:=0) forgetSound forgetSlice131x0Data (by decide +kernel)

private def forgetSlice131x16Data : List ForgetWitness := [.low,.iso 12 [1,2,4,3,0,9,5,7,6,8],.cycle [1,5,9,7],.cycle [1,5,9,7],.cycle [2,5,4,8],.cycle [2,5,4,8],.cycle [1,5,2,7],.cycle [1,5,2,7],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [3,5,9]]
private theorem forgetSlice131x16 : Span (ForgetGoal 131) 16 32 :=
  checked (ok:=forgetOK 131) (start:=16) forgetSound forgetSlice131x16Data (by decide +kernel)

private theorem forgetRow131 : ForgetRow 131 :=
  (splice 16 forgetSlice131x0 forgetSlice131x16)

private def forgetSlice132x0Data : List ForgetWitness := [.low,.cycle [0,1,6,7],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,3,7],.cycle [0,3,7],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,4,8,9],.cycle [0,1,6,7],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,3,7],.cycle [0,3,7],.cycle [0,2,9],.cycle [0,2,9]]
private theorem forgetSlice132x0 : Span (ForgetGoal 132) 0 16 :=
  checked (ok:=forgetOK 132) (start:=0) forgetSound forgetSlice132x0Data (by decide +kernel)

private def forgetSlice132x16Data : List ForgetWitness := [.cycle [0,5,6,7],.cycle [0,1,6,5],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,3,7],.cycle [0,3,7],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,4,8,9],.cycle [0,1,6,5],.cycle [0,2,9],.cycle [0,2,9],.cycle [0,3,7],.cycle [0,3,7],.cycle [0,2,9],.cycle [0,2,9]]
private theorem forgetSlice132x16 : Span (ForgetGoal 132) 16 32 :=
  checked (ok:=forgetOK 132) (start:=16) forgetSound forgetSlice132x16Data (by decide +kernel)

private theorem forgetRow132 : ForgetRow 132 :=
  (splice 16 forgetSlice132x0 forgetSlice132x16)

private def forgetSlice133x0Data : List ForgetWitness := [.low,.cycle [0,1,6,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,7,6],.cycle [0,1,3,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice133x0 : Span (ForgetGoal 133) 0 16 :=
  checked (ok:=forgetOK 133) (start:=0) forgetSound forgetSlice133x0Data (by decide +kernel)

private def forgetSlice133x16Data : List ForgetWitness := [.cycle [1,5,6],.cycle [1,5,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice133x16 : Span (ForgetGoal 133) 16 32 :=
  checked (ok:=forgetOK 133) (start:=16) forgetSound forgetSlice133x16Data (by decide +kernel)

private theorem forgetRow133 : ForgetRow 133 :=
  (splice 16 forgetSlice133x0 forgetSlice133x16)

private def forgetSlice134x0Data : List ForgetWitness := [.low,.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,3,7,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,4,8,9],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,3,7,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9]]
private theorem forgetSlice134x0 : Span (ForgetGoal 134) 0 16 :=
  checked (ok:=forgetOK 134) (start:=0) forgetSound forgetSlice134x0Data (by decide +kernel)

private def forgetSlice134x16Data : List ForgetWitness := [.cycle [2,5,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,5,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,5,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9],.cycle [2,5,6],.cycle [0,2,9],.cycle [1,2,6],.cycle [0,2,9]]
private theorem forgetSlice134x16 : Span (ForgetGoal 134) 16 32 :=
  checked (ok:=forgetOK 134) (start:=16) forgetSound forgetSlice134x16Data (by decide +kernel)

private theorem forgetRow134 : ForgetRow 134 :=
  (splice 16 forgetSlice134x0 forgetSlice134x16)

private def forgetSlice135x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,7],.low,.cycle [0,3,7],.cycle [1,3,2,6],.cycle [0,3,7],.low,.cycle [0,3,7],.cycle [1,3,4,8],.cycle [0,3,7],.cycle [2,3,7,6],.cycle [0,3,7],.cycle [1,3,2,6],.cycle [0,3,7]]
private theorem forgetSlice135x0 : Span (ForgetGoal 135) 0 16 :=
  checked (ok:=forgetOK 135) (start:=0) forgetSound forgetSlice135x0Data (by decide +kernel)

private def forgetSlice135x16Data : List ForgetWitness := [.low,.cycle [0,3,7],.cycle [1,3,5,6],.cycle [0,3,7],.cycle [2,3,5,6],.cycle [0,3,7],.cycle [1,3,2,6],.cycle [0,3,7],.cycle [3,5,6,7],.cycle [0,3,7],.cycle [1,3,4,8],.cycle [0,3,7],.cycle [2,3,5,6],.cycle [0,3,7],.cycle [1,3,2,6],.cycle [0,3,7]]
private theorem forgetSlice135x16 : Span (ForgetGoal 135) 16 32 :=
  checked (ok:=forgetOK 135) (start:=16) forgetSound forgetSlice135x16Data (by decide +kernel)

private theorem forgetRow135 : ForgetRow 135 :=
  (splice 16 forgetSlice135x0 forgetSlice135x16)

private def forgetSlice136x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8],.low,.cycle [0,4,2,9],.cycle [1,4,8],.cycle [1,4,8],.low,.cycle [0,4,3,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,8,9],.cycle [0,4,2,9],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice136x0 : Span (ForgetGoal 136) 0 16 :=
  checked (ok:=forgetOK 136) (start:=0) forgetSound forgetSlice136x0Data (by decide +kernel)

private def forgetSlice136x16Data : List ForgetWitness := [.low,.cycle [0,4,8,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,5,6],.cycle [0,4,2,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [0,7,3,4,5,6,2,9],.cycle [0,4,3,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,5,6],.cycle [0,4,2,9],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice136x16 : Span (ForgetGoal 136) 16 32 :=
  checked (ok:=forgetOK 136) (start:=16) forgetSound forgetSlice136x16Data (by decide +kernel)

private theorem forgetRow136 : ForgetRow 136 :=
  (splice 16 forgetSlice136x0 forgetSlice136x16)

private def forgetSlice137x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6],.low,.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6],.low,.cycle [0,5,3,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice137x0 : Span (ForgetGoal 137) 0 16 :=
  checked (ok:=forgetOK 137) (start:=0) forgetSound forgetSlice137x0Data (by decide +kernel)

private def forgetSlice137x16Data : List ForgetWitness := [.low,.cycle [0,5,6,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [3,5,6,7],.cycle [0,5,3,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice137x16 : Span (ForgetGoal 137) 16 32 :=
  checked (ok:=forgetOK 137) (start:=16) forgetSound forgetSlice137x16Data (by decide +kernel)

private theorem forgetRow137 : ForgetRow 137 :=
  (splice 16 forgetSlice137x0 forgetSlice137x16)

private def forgetSlice138x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,9,8],.cycle [0,1,8],.cycle [0,3,9,8],.cycle [0,1,8],.cycle [0,2,9,3],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8]]
private theorem forgetSlice138x0 : Span (ForgetGoal 138) 0 16 :=
  checked (ok:=forgetOK 138) (start:=0) forgetSound forgetSlice138x0Data (by decide +kernel)

private def forgetSlice138x16Data : List ForgetWitness := [.cycle [0,5,6,7],.cycle [0,1,8],.cycle [0,2,9,8],.cycle [0,1,8],.cycle [0,3,9,8],.cycle [0,1,8],.cycle [0,2,9,3],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8],.cycle [0,4,7],.cycle [0,1,8]]
private theorem forgetSlice138x16 : Span (ForgetGoal 138) 16 32 :=
  checked (ok:=forgetOK 138) (start:=16) forgetSound forgetSlice138x16Data (by decide +kernel)

private theorem forgetRow138 : ForgetRow 138 :=
  (splice 16 forgetSlice138x0 forgetSlice138x16)

private def forgetSlice139x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,9,8],.cycle [0,1,8],.cycle [1,3,9,8],.cycle [0,1,8],.cycle [1,2,9,3],.cycle [0,1,8],.cycle [1,4,7,6],.cycle [0,1,8],.cycle [1,2,9,8],.cycle [0,1,8],.cycle [1,3,9,8],.cycle [0,1,8],.cycle [1,2,9,3],.cycle [0,1,8]]
private theorem forgetSlice139x0 : Span (ForgetGoal 139) 0 16 :=
  checked (ok:=forgetOK 139) (start:=0) forgetSound forgetSlice139x0Data (by decide +kernel)

private def forgetSlice139x16Data : List ForgetWitness := [.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8],.cycle [1,5,6],.cycle [0,1,8]]
private theorem forgetSlice139x16 : Span (ForgetGoal 139) 16 32 :=
  checked (ok:=forgetOK 139) (start:=16) forgetSound forgetSlice139x16Data (by decide +kernel)

private theorem forgetRow139 : ForgetRow 139 :=
  (splice 16 forgetSlice139x0 forgetSlice139x16)

private def forgetSlice140x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,1,8],.low,.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.low,.cycle [0,2,4,7],.cycle [1,2,9,8],.cycle [0,2,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice140x0 : Span (ForgetGoal 140) 0 16 :=
  checked (ok:=forgetOK 140) (start:=0) forgetSound forgetSlice140x0Data (by decide +kernel)

private def forgetSlice140x16Data : List ForgetWitness := [.low,.cycle [0,2,9,8],.cycle [1,2,5,6],.cycle [0,2,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [0,7,4,2,5,6,1,8],.cycle [0,2,4,7],.cycle [1,2,5,6],.cycle [0,2,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice140x16 : Span (ForgetGoal 140) 16 32 :=
  checked (ok:=forgetOK 140) (start:=16) forgetSound forgetSlice140x16Data (by decide +kernel)

private theorem forgetRow140 : ForgetRow 140 :=
  (splice 16 forgetSlice140x0 forgetSlice140x16)

private def forgetSlice141x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,8],.low,.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.low,.cycle [0,3,4,7],.cycle [1,3,9,8],.cycle [0,3,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice141x0 : Span (ForgetGoal 141) 0 16 :=
  checked (ok:=forgetOK 141) (start:=0) forgetSound forgetSlice141x0Data (by decide +kernel)

private def forgetSlice141x16Data : List ForgetWitness := [.low,.cycle [0,3,9,8],.cycle [1,3,5,6],.cycle [0,3,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [0,7,4,3,5,6,1,8],.cycle [0,3,4,7],.cycle [1,3,5,6],.cycle [0,3,1,8],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice141x16 : Span (ForgetGoal 141) 16 32 :=
  checked (ok:=forgetOK 141) (start:=16) forgetSound forgetSlice141x16Data (by decide +kernel)

private theorem forgetRow141 : ForgetRow 141 :=
  (splice 16 forgetSlice141x0 forgetSlice141x16)

private def forgetSlice142x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,7,6],.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,7,6],.cycle [0,4,7],.cycle [2,4,3,9],.cycle [0,4,7],.cycle [1,4,7,6],.cycle [0,4,7]]
private theorem forgetSlice142x0 : Span (ForgetGoal 142) 0 16 :=
  checked (ok:=forgetOK 142) (start:=0) forgetSound forgetSlice142x0Data (by decide +kernel)

private def forgetSlice142x16Data : List ForgetWitness := [.low,.cycle [0,4,7],.cycle [1,4,5,6],.cycle [0,4,7],.cycle [4,5,6,7],.cycle [0,4,7],.cycle [1,4,5,6],.cycle [0,4,7],.cycle [4,5,6,7],.cycle [0,4,7],.cycle [1,4,5,6],.cycle [0,4,7],.cycle [2,4,3,9],.cycle [0,4,7],.cycle [1,4,5,6],.cycle [0,4,7]]
private theorem forgetSlice142x16 : Span (ForgetGoal 142) 16 32 :=
  checked (ok:=forgetOK 142) (start:=16) forgetSound forgetSlice142x16Data (by decide +kernel)

private theorem forgetRow142 : ForgetRow 142 :=
  (splice 16 forgetSlice142x0 forgetSlice142x16)

private def forgetSlice143x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6],.low,.cycle [0,5,6,7],.cycle [1,5,6],.cycle [1,5,6],.low,.cycle [0,5,6,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,3,9],.cycle [0,5,6,7],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice143x0 : Span (ForgetGoal 143) 0 16 :=
  checked (ok:=forgetOK 143) (start:=0) forgetSound forgetSlice143x0Data (by decide +kernel)

private def forgetSlice143x16Data : List ForgetWitness := [.low,.cycle [0,5,4,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [4,5,6,7],.cycle [0,5,4,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [4,5,6,7],.cycle [0,5,4,7],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,3,9],.cycle [0,5,4,7],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice143x16 : Span (ForgetGoal 143) 16 32 :=
  checked (ok:=forgetOK 143) (start:=16) forgetSound forgetSlice143x16Data (by decide +kernel)

private theorem forgetRow143 : ForgetRow 143 :=
  (splice 16 forgetSlice143x0 forgetSlice143x16)

theorem forgetGroup96 : Span ForgetRow 96 144 :=
  (splice 120 (splice 108 (splice 102 (splice 99 (splice 97 (rowUnit 96 forgetRow96) (splice 98 (rowUnit 97 forgetRow97) (rowUnit 98 forgetRow98))) (splice 100 (rowUnit 99 forgetRow99) (splice 101 (rowUnit 100 forgetRow100) (rowUnit 101 forgetRow101)))) (splice 105 (splice 103 (rowUnit 102 forgetRow102) (splice 104 (rowUnit 103 forgetRow103) (rowUnit 104 forgetRow104))) (splice 106 (rowUnit 105 forgetRow105) (splice 107 (rowUnit 106 forgetRow106) (rowUnit 107 forgetRow107))))) (splice 114 (splice 111 (splice 109 (rowUnit 108 forgetRow108) (splice 110 (rowUnit 109 forgetRow109) (rowUnit 110 forgetRow110))) (splice 112 (rowUnit 111 forgetRow111) (splice 113 (rowUnit 112 forgetRow112) (rowUnit 113 forgetRow113)))) (splice 117 (splice 115 (rowUnit 114 forgetRow114) (splice 116 (rowUnit 115 forgetRow115) (rowUnit 116 forgetRow116))) (splice 118 (rowUnit 117 forgetRow117) (splice 119 (rowUnit 118 forgetRow118) (rowUnit 119 forgetRow119)))))) (splice 132 (splice 126 (splice 123 (splice 121 (rowUnit 120 forgetRow120) (splice 122 (rowUnit 121 forgetRow121) (rowUnit 122 forgetRow122))) (splice 124 (rowUnit 123 forgetRow123) (splice 125 (rowUnit 124 forgetRow124) (rowUnit 125 forgetRow125)))) (splice 129 (splice 127 (rowUnit 126 forgetRow126) (splice 128 (rowUnit 127 forgetRow127) (rowUnit 128 forgetRow128))) (splice 130 (rowUnit 129 forgetRow129) (splice 131 (rowUnit 130 forgetRow130) (rowUnit 131 forgetRow131))))) (splice 138 (splice 135 (splice 133 (rowUnit 132 forgetRow132) (splice 134 (rowUnit 133 forgetRow133) (rowUnit 134 forgetRow134))) (splice 136 (rowUnit 135 forgetRow135) (splice 137 (rowUnit 136 forgetRow136) (rowUnit 137 forgetRow137)))) (splice 141 (splice 139 (rowUnit 138 forgetRow138) (splice 140 (rowUnit 139 forgetRow139) (rowUnit 140 forgetRow140))) (splice 142 (rowUnit 141 forgetRow141) (splice 143 (rowUnit 142 forgetRow142) (rowUnit 143 forgetRow143)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
