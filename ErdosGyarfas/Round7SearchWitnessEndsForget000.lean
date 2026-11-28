import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice0x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [4,5,1,2,3,0],.low,.low,.low,.iso 1 [3,5,1,2,4,0],.low,.iso 1 [2,5,1,3,4,0],.iso 1 [1,5,2,3,4,0],.iso 2 [5,1,2,3,4,0]]
private theorem forgetSlice0x0 : Span (ForgetGoal 0) 0 16 :=
  checked (ok:=forgetOK 0) (start:=0) forgetSound forgetSlice0x0Data (by decide +kernel)

private def forgetSlice0x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [3,4,1,2,5,0],.low,.iso 1 [2,4,1,3,5,0],.iso 1 [1,4,2,3,5,0],.iso 2 [4,1,2,3,5,0],.low,.iso 1 [2,3,1,4,5,0],.iso 1 [1,3,2,4,5,0],.iso 2 [3,1,2,4,5,0],.iso 1 [1,2,3,4,5,0],.iso 2 [2,1,3,4,5,0],.iso 2 [1,2,3,4,5,0],.iso 3 [1,2,3,4,5,0]]
private theorem forgetSlice0x16 : Span (ForgetGoal 0) 16 32 :=
  checked (ok:=forgetOK 0) (start:=16) forgetSound forgetSlice0x16Data (by decide +kernel)

private theorem forgetRow0 : ForgetRow 0 :=
  (splice 16 forgetSlice0x0 forgetSlice0x16)

private def forgetSlice1x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [4,5,0,2,3,1],.low,.low,.low,.iso 1 [3,5,0,2,4,1],.low,.iso 1 [2,5,0,3,4,1],.iso 1 [0,5,2,3,4,1],.iso 2 [5,0,2,3,4,1]]
private theorem forgetSlice1x0 : Span (ForgetGoal 1) 0 16 :=
  checked (ok:=forgetOK 1) (start:=0) forgetSound forgetSlice1x0Data (by decide +kernel)

private def forgetSlice1x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [3,4,0,2,5,1],.low,.iso 1 [2,4,0,3,5,1],.iso 1 [0,4,2,3,5,1],.iso 2 [4,0,2,3,5,1],.low,.iso 1 [2,3,0,4,5,1],.iso 1 [0,3,2,4,5,1],.iso 2 [3,0,2,4,5,1],.iso 1 [0,2,3,4,5,1],.iso 2 [2,0,3,4,5,1],.iso 2 [0,2,3,4,5,1],.iso 3 [0,2,3,4,5,1]]
private theorem forgetSlice1x16 : Span (ForgetGoal 1) 16 32 :=
  checked (ok:=forgetOK 1) (start:=16) forgetSound forgetSlice1x16Data (by decide +kernel)

private theorem forgetRow1 : ForgetRow 1 :=
  (splice 16 forgetSlice1x0 forgetSlice1x16)

private def forgetSlice2x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [4,5,0,1,3,2],.low,.low,.low,.iso 1 [3,5,0,1,4,2],.low,.iso 1 [1,5,0,3,4,2],.iso 1 [0,5,1,3,4,2],.iso 2 [5,0,1,3,4,2]]
private theorem forgetSlice2x0 : Span (ForgetGoal 2) 0 16 :=
  checked (ok:=forgetOK 2) (start:=0) forgetSound forgetSlice2x0Data (by decide +kernel)

private def forgetSlice2x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [3,4,0,1,5,2],.low,.iso 1 [1,4,0,3,5,2],.iso 1 [0,4,1,3,5,2],.iso 2 [4,0,1,3,5,2],.low,.iso 1 [1,3,0,4,5,2],.iso 1 [0,3,1,4,5,2],.iso 2 [3,0,1,4,5,2],.iso 1 [0,1,3,4,5,2],.iso 2 [1,0,3,4,5,2],.iso 2 [0,1,3,4,5,2],.iso 3 [0,1,3,4,5,2]]
private theorem forgetSlice2x16 : Span (ForgetGoal 2) 16 32 :=
  checked (ok:=forgetOK 2) (start:=16) forgetSound forgetSlice2x16Data (by decide +kernel)

private theorem forgetRow2 : ForgetRow 2 :=
  (splice 16 forgetSlice2x0 forgetSlice2x16)

private def forgetSlice3x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [4,5,0,1,2,3],.low,.low,.low,.iso 1 [2,5,0,1,4,3],.low,.iso 1 [1,5,0,2,4,3],.iso 1 [0,5,1,2,4,3],.iso 2 [5,0,1,2,4,3]]
private theorem forgetSlice3x0 : Span (ForgetGoal 3) 0 16 :=
  checked (ok:=forgetOK 3) (start:=0) forgetSound forgetSlice3x0Data (by decide +kernel)

private def forgetSlice3x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [2,4,0,1,5,3],.low,.iso 1 [1,4,0,2,5,3],.iso 1 [0,4,1,2,5,3],.iso 2 [4,0,1,2,5,3],.low,.iso 1 [1,2,0,4,5,3],.iso 1 [0,2,1,4,5,3],.iso 2 [2,0,1,4,5,3],.iso 1 [0,1,2,4,5,3],.iso 2 [1,0,2,4,5,3],.iso 2 [0,1,2,4,5,3],.iso 3 [0,1,2,4,5,3]]
private theorem forgetSlice3x16 : Span (ForgetGoal 3) 16 32 :=
  checked (ok:=forgetOK 3) (start:=16) forgetSound forgetSlice3x16Data (by decide +kernel)

private theorem forgetRow3 : ForgetRow 3 :=
  (splice 16 forgetSlice3x0 forgetSlice3x16)

private def forgetSlice4x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [3,5,0,1,2,4],.low,.low,.low,.iso 1 [2,5,0,1,3,4],.low,.iso 1 [1,5,0,2,3,4],.iso 1 [0,5,1,2,3,4],.iso 2 [5,0,1,2,3,4]]
private theorem forgetSlice4x0 : Span (ForgetGoal 4) 0 16 :=
  checked (ok:=forgetOK 4) (start:=0) forgetSound forgetSlice4x0Data (by decide +kernel)

private def forgetSlice4x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [2,3,0,1,5,4],.low,.iso 1 [1,3,0,2,5,4],.iso 1 [0,3,1,2,5,4],.iso 2 [3,0,1,2,5,4],.low,.iso 1 [1,2,0,3,5,4],.iso 1 [0,2,1,3,5,4],.iso 2 [2,0,1,3,5,4],.iso 1 [0,1,2,3,5,4],.iso 2 [1,0,2,3,5,4],.iso 2 [0,1,2,3,5,4],.iso 3 [0,1,2,3,5,4]]
private theorem forgetSlice4x16 : Span (ForgetGoal 4) 16 32 :=
  checked (ok:=forgetOK 4) (start:=16) forgetSound forgetSlice4x16Data (by decide +kernel)

private theorem forgetRow4 : ForgetRow 4 :=
  (splice 16 forgetSlice4x0 forgetSlice4x16)

private def forgetSlice5x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 1 [3,4,0,1,2,5],.low,.low,.low,.iso 1 [2,4,0,1,3,5],.low,.iso 1 [1,4,0,2,3,5],.iso 1 [0,4,1,2,3,5],.iso 2 [4,0,1,2,3,5]]
private theorem forgetSlice5x0 : Span (ForgetGoal 5) 0 16 :=
  checked (ok:=forgetOK 5) (start:=0) forgetSound forgetSlice5x0Data (by decide +kernel)

private def forgetSlice5x16Data : List ForgetWitness := [.low,.low,.low,.iso 1 [2,3,0,1,4,5],.low,.iso 1 [1,3,0,2,4,5],.iso 1 [0,3,1,2,4,5],.iso 2 [3,0,1,2,4,5],.low,.iso 1 [1,2,0,3,4,5],.iso 1 [0,2,1,3,4,5],.iso 2 [2,0,1,3,4,5],.iso 1 [0,1,2,3,4,5],.iso 2 [1,0,2,3,4,5],.iso 2 [0,1,2,3,4,5],.iso 3 [0,1,2,3,4,5]]
private theorem forgetSlice5x16 : Span (ForgetGoal 5) 16 32 :=
  checked (ok:=forgetOK 5) (start:=16) forgetSound forgetSlice5x16Data (by decide +kernel)

private theorem forgetRow5 : ForgetRow 5 :=
  (splice 16 forgetSlice5x0 forgetSlice5x16)

private def forgetSlice6x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 4 [3,4,5,1,2,0,6],.low,.low,.low,.iso 4 [4,3,5,1,2,0,6],.low,.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,3,6,4]]
private theorem forgetSlice6x0 : Span (ForgetGoal 6) 0 16 :=
  checked (ok:=forgetOK 6) (start:=0) forgetSound forgetSlice6x0Data (by decide +kernel)

private def forgetSlice6x16Data : List ForgetWitness := [.low,.low,.low,.iso 4 [5,3,4,1,2,0,6],.low,.cycle [0,3,6,5],.cycle [0,3,6,5],.cycle [0,3,6,5],.low,.cycle [0,4,6,5],.cycle [0,4,6,5],.cycle [0,4,6,5],.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,3,6,4]]
private theorem forgetSlice6x16 : Span (ForgetGoal 6) 16 32 :=
  checked (ok:=forgetOK 6) (start:=16) forgetSound forgetSlice6x16Data (by decide +kernel)

private theorem forgetRow6 : ForgetRow 6 :=
  (splice 16 forgetSlice6x0 forgetSlice6x16)

private def forgetSlice7x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 4 [3,4,5,0,2,1,6],.low,.low,.low,.iso 4 [4,3,5,0,2,1,6],.low,.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,3,6,4]]
private theorem forgetSlice7x0 : Span (ForgetGoal 7) 0 16 :=
  checked (ok:=forgetOK 7) (start:=0) forgetSound forgetSlice7x0Data (by decide +kernel)

private def forgetSlice7x16Data : List ForgetWitness := [.low,.low,.low,.iso 4 [5,3,4,0,2,1,6],.low,.cycle [1,3,6,5],.cycle [1,3,6,5],.cycle [1,3,6,5],.low,.cycle [1,4,6,5],.cycle [1,4,6,5],.cycle [1,4,6,5],.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,3,6,4]]
private theorem forgetSlice7x16 : Span (ForgetGoal 7) 16 32 :=
  checked (ok:=forgetOK 7) (start:=16) forgetSound forgetSlice7x16Data (by decide +kernel)

private theorem forgetRow7 : ForgetRow 7 :=
  (splice 16 forgetSlice7x0 forgetSlice7x16)

private def forgetSlice8x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.iso 4 [3,4,5,0,1,2,6],.low,.low,.low,.iso 4 [4,3,5,0,1,2,6],.low,.cycle [2,3,6,4],.cycle [2,3,6,4],.cycle [2,3,6,4]]
private theorem forgetSlice8x0 : Span (ForgetGoal 8) 0 16 :=
  checked (ok:=forgetOK 8) (start:=0) forgetSound forgetSlice8x0Data (by decide +kernel)

private def forgetSlice8x16Data : List ForgetWitness := [.low,.low,.low,.iso 4 [5,3,4,0,1,2,6],.low,.cycle [2,3,6,5],.cycle [2,3,6,5],.cycle [2,3,6,5],.low,.cycle [2,4,6,5],.cycle [2,4,6,5],.cycle [2,4,6,5],.cycle [2,3,6,4],.cycle [2,3,6,4],.cycle [2,3,6,4],.cycle [2,3,6,4]]
private theorem forgetSlice8x16 : Span (ForgetGoal 8) 16 32 :=
  checked (ok:=forgetOK 8) (start:=16) forgetSound forgetSlice8x16Data (by decide +kernel)

private theorem forgetRow8 : ForgetRow 8 :=
  (splice 16 forgetSlice8x0 forgetSlice8x16)

private def forgetSlice9x0Data : List ForgetWitness := [.low,.low,.low,.iso 5 [2,4,5,0,1,3,6],.low,.iso 5 [1,4,5,0,2,3,6],.iso 5 [0,4,5,1,2,3,6],.iso 6 [0,1,2,4,5,3,6],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice9x0 : Span (ForgetGoal 9) 0 16 :=
  checked (ok:=forgetOK 9) (start:=0) forgetSound forgetSlice9x0Data (by decide +kernel)

private def forgetSlice9x16Data : List ForgetWitness := [.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice9x16 : Span (ForgetGoal 9) 16 32 :=
  checked (ok:=forgetOK 9) (start:=16) forgetSound forgetSlice9x16Data (by decide +kernel)

private theorem forgetRow9 : ForgetRow 9 :=
  (splice 16 forgetSlice9x0 forgetSlice9x16)

private def forgetSlice10x0Data : List ForgetWitness := [.low,.low,.low,.iso 5 [2,3,5,0,1,4,6],.low,.iso 5 [1,3,5,0,2,4,6],.iso 5 [0,3,5,1,2,4,6],.iso 6 [0,1,2,3,5,4,6],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice10x0 : Span (ForgetGoal 10) 0 16 :=
  checked (ok:=forgetOK 10) (start:=0) forgetSound forgetSlice10x0Data (by decide +kernel)

private def forgetSlice10x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6]]
private theorem forgetSlice10x16 : Span (ForgetGoal 10) 16 32 :=
  checked (ok:=forgetOK 10) (start:=16) forgetSound forgetSlice10x16Data (by decide +kernel)

private theorem forgetRow10 : ForgetRow 10 :=
  (splice 16 forgetSlice10x0 forgetSlice10x16)

private def forgetSlice11x0Data : List ForgetWitness := [.low,.low,.low,.iso 5 [2,3,4,0,1,5,6],.low,.iso 5 [1,3,4,0,2,5,6],.iso 5 [0,3,4,1,2,5,6],.iso 6 [0,1,2,3,4,5,6],.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice11x0 : Span (ForgetGoal 11) 0 16 :=
  checked (ok:=forgetOK 11) (start:=0) forgetSound forgetSlice11x0Data (by decide +kernel)

private def forgetSlice11x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6]]
private theorem forgetSlice11x16 : Span (ForgetGoal 11) 16 32 :=
  checked (ok:=forgetOK 11) (start:=16) forgetSound forgetSlice11x16Data (by decide +kernel)

private theorem forgetRow11 : ForgetRow 11 :=
  (splice 16 forgetSlice11x0 forgetSlice11x16)

private def forgetSlice12x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,6,3],.low,.low,.low,.cycle [0,2,6,4],.low,.cycle [0,3,6,4],.cycle [0,2,6,3],.cycle [0,2,6,3]]
private theorem forgetSlice12x0 : Span (ForgetGoal 12) 0 16 :=
  checked (ok:=forgetOK 12) (start:=0) forgetSound forgetSlice12x0Data (by decide +kernel)

private def forgetSlice12x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,6,5],.low,.cycle [0,3,6,5],.cycle [0,2,6,3],.cycle [0,2,6,3],.low,.cycle [0,4,6,5],.cycle [0,2,6,4],.cycle [0,2,6,4],.cycle [0,3,6,4],.cycle [0,3,6,4],.cycle [0,2,6,3],.cycle [0,2,6,3]]
private theorem forgetSlice12x16 : Span (ForgetGoal 12) 16 32 :=
  checked (ok:=forgetOK 12) (start:=16) forgetSound forgetSlice12x16Data (by decide +kernel)

private theorem forgetRow12 : ForgetRow 12 :=
  (splice 16 forgetSlice12x0 forgetSlice12x16)

private def forgetSlice13x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [1,2,6,3],.low,.low,.low,.cycle [1,2,6,4],.low,.cycle [1,3,6,4],.cycle [1,2,6,3],.cycle [1,2,6,3]]
private theorem forgetSlice13x0 : Span (ForgetGoal 13) 0 16 :=
  checked (ok:=forgetOK 13) (start:=0) forgetSound forgetSlice13x0Data (by decide +kernel)

private def forgetSlice13x16Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,6,5],.low,.cycle [1,3,6,5],.cycle [1,2,6,3],.cycle [1,2,6,3],.low,.cycle [1,4,6,5],.cycle [1,2,6,4],.cycle [1,2,6,4],.cycle [1,3,6,4],.cycle [1,3,6,4],.cycle [1,2,6,3],.cycle [1,2,6,3]]
private theorem forgetSlice13x16 : Span (ForgetGoal 13) 16 32 :=
  checked (ok:=forgetOK 13) (start:=16) forgetSound forgetSlice13x16Data (by decide +kernel)

private theorem forgetRow13 : ForgetRow 13 :=
  (splice 16 forgetSlice13x0 forgetSlice13x16)

private def forgetSlice14x0Data : List ForgetWitness := [.low,.low,.low,.iso 6 [3,4,5,0,1,6,2],.low,.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.low,.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice14x0 : Span (ForgetGoal 14) 0 16 :=
  checked (ok:=forgetOK 14) (start:=0) forgetSound forgetSlice14x0Data (by decide +kernel)

private def forgetSlice14x16Data : List ForgetWitness := [.low,.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice14x16 : Span (ForgetGoal 14) 16 32 :=
  checked (ok:=forgetOK 14) (start:=16) forgetSound forgetSlice14x16Data (by decide +kernel)

private theorem forgetRow14 : ForgetRow 14 :=
  (splice 16 forgetSlice14x0 forgetSlice14x16)

private def forgetSlice15x0Data : List ForgetWitness := [.low,.low,.low,.iso 6 [2,4,5,0,1,6,3],.low,.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice15x0 : Span (ForgetGoal 15) 0 16 :=
  checked (ok:=forgetOK 15) (start:=0) forgetSound forgetSlice15x0Data (by decide +kernel)

private def forgetSlice15x16Data : List ForgetWitness := [.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice15x16 : Span (ForgetGoal 15) 16 32 :=
  checked (ok:=forgetOK 15) (start:=16) forgetSound forgetSlice15x16Data (by decide +kernel)

private theorem forgetRow15 : ForgetRow 15 :=
  (splice 16 forgetSlice15x0 forgetSlice15x16)

private def forgetSlice16x0Data : List ForgetWitness := [.low,.low,.low,.iso 6 [2,3,5,0,1,6,4],.low,.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.low,.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6]]
private theorem forgetSlice16x0 : Span (ForgetGoal 16) 0 16 :=
  checked (ok:=forgetOK 16) (start:=0) forgetSound forgetSlice16x0Data (by decide +kernel)

private def forgetSlice16x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6]]
private theorem forgetSlice16x16 : Span (ForgetGoal 16) 16 32 :=
  checked (ok:=forgetOK 16) (start:=16) forgetSound forgetSlice16x16Data (by decide +kernel)

private theorem forgetRow16 : ForgetRow 16 :=
  (splice 16 forgetSlice16x0 forgetSlice16x16)

private def forgetSlice17x0Data : List ForgetWitness := [.low,.low,.low,.iso 6 [2,3,4,0,1,6,5],.low,.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.low,.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6]]
private theorem forgetSlice17x0 : Span (ForgetGoal 17) 0 16 :=
  checked (ok:=forgetOK 17) (start:=0) forgetSound forgetSlice17x0Data (by decide +kernel)

private def forgetSlice17x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6]]
private theorem forgetSlice17x16 : Span (ForgetGoal 17) 16 32 :=
  checked (ok:=forgetOK 17) (start:=16) forgetSound forgetSlice17x16Data (by decide +kernel)

private theorem forgetRow17 : ForgetRow 17 :=
  (splice 16 forgetSlice17x0 forgetSlice17x16)

private def forgetSlice18x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,2],.low,.low,.low,.cycle [0,1,6,2],.low,.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2]]
private theorem forgetSlice18x0 : Span (ForgetGoal 18) 0 16 :=
  checked (ok:=forgetOK 18) (start:=0) forgetSound forgetSlice18x0Data (by decide +kernel)

private def forgetSlice18x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,2],.low,.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2],.low,.cycle [0,1,6,4],.cycle [0,2,6,4],.cycle [0,1,6,2],.cycle [0,3,6,4],.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2]]
private theorem forgetSlice18x16 : Span (ForgetGoal 18) 16 32 :=
  checked (ok:=forgetOK 18) (start:=16) forgetSound forgetSlice18x16Data (by decide +kernel)

private theorem forgetRow18 : ForgetRow 18 :=
  (splice 16 forgetSlice18x0 forgetSlice18x16)

private def forgetSlice19x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,6],.low,.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6],.low,.cycle [1,4,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice19x0 : Span (ForgetGoal 19) 0 16 :=
  checked (ok:=forgetOK 19) (start:=0) forgetSound forgetSlice19x0Data (by decide +kernel)

private def forgetSlice19x16Data : List ForgetWitness := [.low,.cycle [1,5,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,6],.cycle [1,4,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice19x16 : Span (ForgetGoal 19) 16 32 :=
  checked (ok:=forgetOK 19) (start:=16) forgetSound forgetSlice19x16Data (by decide +kernel)

private theorem forgetRow19 : ForgetRow 19 :=
  (splice 16 forgetSlice19x0 forgetSlice19x16)

private def forgetSlice20x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,6],.low,.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6],.low,.cycle [2,4,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice20x0 : Span (ForgetGoal 20) 0 16 :=
  checked (ok:=forgetOK 20) (start:=0) forgetSound forgetSlice20x0Data (by decide +kernel)

private def forgetSlice20x16Data : List ForgetWitness := [.low,.cycle [2,5,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice20x16 : Span (ForgetGoal 20) 16 32 :=
  checked (ok:=forgetOK 20) (start:=16) forgetSound forgetSlice20x16Data (by decide +kernel)

private theorem forgetRow20 : ForgetRow 20 :=
  (splice 16 forgetSlice20x0 forgetSlice20x16)

private def forgetSlice21x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6],.low,.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6],.low,.cycle [3,4,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice21x0 : Span (ForgetGoal 21) 0 16 :=
  checked (ok:=forgetOK 21) (start:=0) forgetSound forgetSlice21x0Data (by decide +kernel)

private def forgetSlice21x16Data : List ForgetWitness := [.low,.cycle [3,5,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice21x16 : Span (ForgetGoal 21) 16 32 :=
  checked (ok:=forgetOK 21) (start:=16) forgetSound forgetSlice21x16Data (by decide +kernel)

private theorem forgetRow21 : ForgetRow 21 :=
  (splice 16 forgetSlice21x0 forgetSlice21x16)

private def forgetSlice22x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,6],.low,.cycle [2,4,6],.cycle [1,4,6],.cycle [1,4,6],.low,.cycle [3,4,6],.cycle [1,4,6],.cycle [1,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,4,6],.cycle [1,4,6]]
private theorem forgetSlice22x0 : Span (ForgetGoal 22) 0 16 :=
  checked (ok:=forgetOK 22) (start:=0) forgetSound forgetSlice22x0Data (by decide +kernel)

private def forgetSlice22x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [1,4,6],.cycle [1,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,4,6],.cycle [1,4,6],.cycle [3,4,6],.cycle [3,4,6],.cycle [1,4,6],.cycle [1,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,4,6],.cycle [1,4,6]]
private theorem forgetSlice22x16 : Span (ForgetGoal 22) 16 32 :=
  checked (ok:=forgetOK 22) (start:=16) forgetSound forgetSlice22x16Data (by decide +kernel)

private theorem forgetRow22 : ForgetRow 22 :=
  (splice 16 forgetSlice22x0 forgetSlice22x16)

private def forgetSlice23x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,6],.low,.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6],.low,.cycle [3,5,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice23x0 : Span (ForgetGoal 23) 0 16 :=
  checked (ok:=forgetOK 23) (start:=0) forgetSound forgetSlice23x0Data (by decide +kernel)

private def forgetSlice23x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [3,5,6],.cycle [3,5,6],.cycle [1,5,6],.cycle [1,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,5,6],.cycle [1,5,6]]
private theorem forgetSlice23x16 : Span (ForgetGoal 23) 16 32 :=
  checked (ok:=forgetOK 23) (start:=16) forgetSound forgetSlice23x16Data (by decide +kernel)

private theorem forgetRow23 : ForgetRow 23 :=
  (splice 16 forgetSlice23x0 forgetSlice23x16)

private def forgetSlice24x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,6,2],.low,.low,.low,.cycle [0,1,6,2],.low,.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2]]
private theorem forgetSlice24x0 : Span (ForgetGoal 24) 0 16 :=
  checked (ok:=forgetOK 24) (start:=0) forgetSound forgetSlice24x0Data (by decide +kernel)

private def forgetSlice24x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6,2],.low,.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2],.low,.cycle [0,1,7,4],.cycle [0,4,7,5],.cycle [0,1,6,2],.cycle [0,4,7,5],.cycle [0,1,6,3],.cycle [0,2,6,3],.cycle [0,1,6,2]]
private theorem forgetSlice24x16 : Span (ForgetGoal 24) 16 32 :=
  checked (ok:=forgetOK 24) (start:=16) forgetSound forgetSlice24x16Data (by decide +kernel)

private theorem forgetRow24 : ForgetRow 24 :=
  (splice 16 forgetSlice24x0 forgetSlice24x16)

private def forgetSlice25x0Data : List ForgetWitness := [.low,.iso 7 [0,2,3,4,5,1,6,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice25x0 : Span (ForgetGoal 25) 0 16 :=
  checked (ok:=forgetOK 25) (start:=0) forgetSound forgetSlice25x0Data (by decide +kernel)

private def forgetSlice25x16Data : List ForgetWitness := [.cycle [1,5,7],.cycle [1,5,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice25x16 : Span (ForgetGoal 25) 16 32 :=
  checked (ok:=forgetOK 25) (start:=16) forgetSound forgetSlice25x16Data (by decide +kernel)

private theorem forgetRow25 : ForgetRow 25 :=
  (splice 16 forgetSlice25x0 forgetSlice25x16)

private def forgetSlice26x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,6],.low,.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6],.low,.iso 8 [1,4,5,3,0,2,6,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice26x0 : Span (ForgetGoal 26) 0 16 :=
  checked (ok:=forgetOK 26) (start:=0) forgetSound forgetSlice26x0Data (by decide +kernel)

private def forgetSlice26x16Data : List ForgetWitness := [.low,.iso 8 [1,5,4,3,0,2,6,7],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,4,7,5],.cycle [2,4,7,5],.cycle [1,2,6],.cycle [1,2,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,2,6],.cycle [1,2,6]]
private theorem forgetSlice26x16 : Span (ForgetGoal 26) 16 32 :=
  checked (ok:=forgetOK 26) (start:=16) forgetSound forgetSlice26x16Data (by decide +kernel)

private theorem forgetRow26 : ForgetRow 26 :=
  (splice 16 forgetSlice26x0 forgetSlice26x16)

private def forgetSlice27x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6],.low,.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6],.low,.iso 8 [1,4,5,2,0,3,6,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice27x0 : Span (ForgetGoal 27) 0 16 :=
  checked (ok:=forgetOK 27) (start:=0) forgetSound forgetSlice27x0Data (by decide +kernel)

private def forgetSlice27x16Data : List ForgetWitness := [.low,.iso 8 [1,5,4,2,0,3,6,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,4,7,5],.cycle [3,4,7,5],.cycle [1,3,6],.cycle [1,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice27x16 : Span (ForgetGoal 27) 16 32 :=
  checked (ok:=forgetOK 27) (start:=16) forgetSound forgetSlice27x16Data (by decide +kernel)

private theorem forgetRow27 : ForgetRow 27 :=
  (splice 16 forgetSlice27x0 forgetSlice27x16)

private def forgetSlice28x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7],.low,.iso 8 [1,2,3,5,0,4,7,6],.cycle [1,4,7],.cycle [1,4,7],.low,.iso 8 [1,3,2,5,0,4,7,6],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,3,6],.cycle [2,4,3,6],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice28x0 : Span (ForgetGoal 28) 0 16 :=
  checked (ok:=forgetOK 28) (start:=0) forgetSound forgetSlice28x0Data (by decide +kernel)

private def forgetSlice28x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice28x16 : Span (ForgetGoal 28) 16 32 :=
  checked (ok:=forgetOK 28) (start:=16) forgetSound forgetSlice28x16Data (by decide +kernel)

private theorem forgetRow28 : ForgetRow 28 :=
  (splice 16 forgetSlice28x0 forgetSlice28x16)

private def forgetSlice29x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7],.low,.iso 8 [1,2,3,4,0,5,7,6],.cycle [1,5,7],.cycle [1,5,7],.low,.iso 8 [1,3,2,4,0,5,7,6],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,3,6],.cycle [2,5,3,6],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice29x0 : Span (ForgetGoal 29) 0 16 :=
  checked (ok:=forgetOK 29) (start:=0) forgetSound forgetSlice29x0Data (by decide +kernel)

private def forgetSlice29x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice29x16 : Span (ForgetGoal 29) 16 32 :=
  checked (ok:=forgetOK 29) (start:=16) forgetSound forgetSlice29x16Data (by decide +kernel)

private theorem forgetRow29 : ForgetRow 29 :=
  (splice 16 forgetSlice29x0 forgetSlice29x16)

private def forgetSlice30x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,4,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7]]
private theorem forgetSlice30x0 : Span (ForgetGoal 30) 0 16 :=
  checked (ok:=forgetOK 30) (start:=0) forgetSound forgetSlice30x0Data (by decide +kernel)

private def forgetSlice30x16Data : List ForgetWitness := [.cycle [0,5,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,4,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,6],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7]]
private theorem forgetSlice30x16 : Span (ForgetGoal 30) 16 32 :=
  checked (ok:=forgetOK 30) (start:=16) forgetSound forgetSlice30x16Data (by decide +kernel)

private theorem forgetRow30 : ForgetRow 30 :=
  (splice 16 forgetSlice30x0 forgetSlice30x16)

private def forgetSlice31x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,7],.low,.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.low,.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,6,4],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7]]
private theorem forgetSlice31x0 : Span (ForgetGoal 31) 0 16 :=
  checked (ok:=forgetOK 31) (start:=0) forgetSound forgetSlice31x0Data (by decide +kernel)

private def forgetSlice31x16Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,6,5],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,4,6,5],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,6,4],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7]]
private theorem forgetSlice31x16 : Span (ForgetGoal 31) 16 32 :=
  checked (ok:=forgetOK 31) (start:=16) forgetSound forgetSlice31x16Data (by decide +kernel)

private theorem forgetRow31 : ForgetRow 31 :=
  (splice 16 forgetSlice31x0 forgetSlice31x16)

private def forgetSlice32x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,7],.low,.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.low,.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,6,4],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7]]
private theorem forgetSlice32x0 : Span (ForgetGoal 32) 0 16 :=
  checked (ok:=forgetOK 32) (start:=0) forgetSound forgetSlice32x0Data (by decide +kernel)

private def forgetSlice32x16Data : List ForgetWitness := [.low,.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,6,5],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,4,6,5],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,6,4],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7]]
private theorem forgetSlice32x16 : Span (ForgetGoal 32) 16 32 :=
  checked (ok:=forgetOK 32) (start:=16) forgetSound forgetSlice32x16Data (by decide +kernel)

private theorem forgetRow32 : ForgetRow 32 :=
  (splice 16 forgetSlice32x0 forgetSlice32x16)

private def forgetSlice33x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [1,3,2,7],.cycle [0,3,6],.low,.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6]]
private theorem forgetSlice33x0 : Span (ForgetGoal 33) 0 16 :=
  checked (ok:=forgetOK 33) (start:=0) forgetSound forgetSlice33x0Data (by decide +kernel)

private def forgetSlice33x16Data : List ForgetWitness := [.low,.cycle [0,3,6],.cycle [3,5,6],.cycle [0,3,6],.cycle [3,5,6],.cycle [0,3,6],.cycle [3,5,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6],.cycle [3,4,6],.cycle [0,3,6]]
private theorem forgetSlice33x16 : Span (ForgetGoal 33) 16 32 :=
  checked (ok:=forgetOK 33) (start:=16) forgetSound forgetSlice33x16Data (by decide +kernel)

private theorem forgetRow33 : ForgetRow 33 :=
  (splice 16 forgetSlice33x0 forgetSlice33x16)

private def forgetSlice34x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,6],.low,.cycle [0,4,6],.cycle [1,4,2,7],.cycle [0,4,6],.low,.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6]]
private theorem forgetSlice34x0 : Span (ForgetGoal 34) 0 16 :=
  checked (ok:=forgetOK 34) (start:=0) forgetSound forgetSlice34x0Data (by decide +kernel)

private def forgetSlice34x16Data : List ForgetWitness := [.low,.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [4,5,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6],.cycle [3,4,6],.cycle [0,4,6]]
private theorem forgetSlice34x16 : Span (ForgetGoal 34) 16 32 :=
  checked (ok:=forgetOK 34) (start:=16) forgetSound forgetSlice34x16Data (by decide +kernel)

private theorem forgetRow34 : ForgetRow 34 :=
  (splice 16 forgetSlice34x0 forgetSlice34x16)

private def forgetSlice35x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,6],.low,.cycle [0,5,6],.cycle [1,5,2,7],.cycle [0,5,6],.low,.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6]]
private theorem forgetSlice35x0 : Span (ForgetGoal 35) 0 16 :=
  checked (ok:=forgetOK 35) (start:=0) forgetSound forgetSlice35x0Data (by decide +kernel)

private def forgetSlice35x16Data : List ForgetWitness := [.low,.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [4,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6],.cycle [3,5,6],.cycle [0,5,6]]
private theorem forgetSlice35x16 : Span (ForgetGoal 35) 16 32 :=
  checked (ok:=forgetOK 35) (start:=16) forgetSound forgetSlice35x16Data (by decide +kernel)

private theorem forgetRow35 : ForgetRow 35 :=
  (splice 16 forgetSlice35x0 forgetSlice35x16)

private def forgetSlice36x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6],.low,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.low,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,3,7,4],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6]]
private theorem forgetSlice36x0 : Span (ForgetGoal 36) 0 16 :=
  checked (ok:=forgetOK 36) (start:=0) forgetSound forgetSlice36x0Data (by decide +kernel)

private def forgetSlice36x16Data : List ForgetWitness := [.low,.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,3,7,5],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,4,7,5],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6],.cycle [0,3,7,4],.cycle [0,1,6],.cycle [0,2,6],.cycle [0,1,6]]
private theorem forgetSlice36x16 : Span (ForgetGoal 36) 16 32 :=
  checked (ok:=forgetOK 36) (start:=16) forgetSound forgetSlice36x16Data (by decide +kernel)

private theorem forgetRow36 : ForgetRow 36 :=
  (splice 16 forgetSlice36x0 forgetSlice36x16)

private def forgetSlice37x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,6],.low,.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6],.low,.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6],.cycle [1,3,7,4],.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6]]
private theorem forgetSlice37x0 : Span (ForgetGoal 37) 0 16 :=
  checked (ok:=forgetOK 37) (start:=0) forgetSound forgetSlice37x0Data (by decide +kernel)

private def forgetSlice37x16Data : List ForgetWitness := [.low,.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6],.cycle [1,3,7,5],.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6],.cycle [1,4,7,5],.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6],.cycle [1,3,7,4],.cycle [0,1,6],.cycle [1,2,6],.cycle [0,1,6]]
private theorem forgetSlice37x16 : Span (ForgetGoal 37) 16 32 :=
  checked (ok:=forgetOK 37) (start:=16) forgetSound forgetSlice37x16Data (by decide +kernel)

private theorem forgetRow37 : ForgetRow 37 :=
  (splice 16 forgetSlice37x0 forgetSlice37x16)

private def forgetSlice38x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,6],.low,.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6],.low,.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6],.cycle [2,3,7,4],.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6]]
private theorem forgetSlice38x0 : Span (ForgetGoal 38) 0 16 :=
  checked (ok:=forgetOK 38) (start:=0) forgetSound forgetSlice38x0Data (by decide +kernel)

private def forgetSlice38x16Data : List ForgetWitness := [.low,.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6],.cycle [2,3,7,5],.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6],.cycle [2,4,7,5],.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6],.cycle [2,3,7,4],.cycle [0,2,6],.cycle [1,2,6],.cycle [0,2,6]]
private theorem forgetSlice38x16 : Span (ForgetGoal 38) 16 32 :=
  checked (ok:=forgetOK 38) (start:=16) forgetSound forgetSlice38x16Data (by decide +kernel)

private theorem forgetRow38 : ForgetRow 38 :=
  (splice 16 forgetSlice38x0 forgetSlice38x16)

private def forgetSlice39x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,6],.low,.cycle [0,3,2,6],.cycle [1,3,2,6],.cycle [0,3,1,6],.low,.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice39x0 : Span (ForgetGoal 39) 0 16 :=
  checked (ok:=forgetOK 39) (start:=0) forgetSound forgetSlice39x0Data (by decide +kernel)

private def forgetSlice39x16Data : List ForgetWitness := [.low,.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice39x16 : Span (ForgetGoal 39) 16 32 :=
  checked (ok:=forgetOK 39) (start:=16) forgetSound forgetSlice39x16Data (by decide +kernel)

private theorem forgetRow39 : ForgetRow 39 :=
  (splice 16 forgetSlice39x0 forgetSlice39x16)

private def forgetSlice40x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,6],.low,.cycle [0,4,2,6],.cycle [1,4,2,6],.cycle [0,4,1,6],.low,.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice40x0 : Span (ForgetGoal 40) 0 16 :=
  checked (ok:=forgetOK 40) (start:=0) forgetSound forgetSlice40x0Data (by decide +kernel)

private def forgetSlice40x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7]]
private theorem forgetSlice40x16 : Span (ForgetGoal 40) 16 32 :=
  checked (ok:=forgetOK 40) (start:=16) forgetSound forgetSlice40x16Data (by decide +kernel)

private theorem forgetRow40 : ForgetRow 40 :=
  (splice 16 forgetSlice40x0 forgetSlice40x16)

private def forgetSlice41x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,6],.low,.cycle [0,5,2,6],.cycle [1,5,2,6],.cycle [0,5,1,6],.low,.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7]]
private theorem forgetSlice41x0 : Span (ForgetGoal 41) 0 16 :=
  checked (ok:=forgetOK 41) (start:=0) forgetSound forgetSlice41x0Data (by decide +kernel)

private def forgetSlice41x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7],.cycle [3,5,7]]
private theorem forgetSlice41x16 : Span (ForgetGoal 41) 16 32 :=
  checked (ok:=forgetOK 41) (start:=16) forgetSound forgetSlice41x16Data (by decide +kernel)

private theorem forgetRow41 : ForgetRow 41 :=
  (splice 16 forgetSlice41x0 forgetSlice41x16)

private def forgetSlice42x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,6,3],.low,.low,.low,.iso 8 [2,4,1,3,5,7,6,0],.low,.iso 8 [3,4,1,2,5,7,6,0],.cycle [0,2,6,3],.cycle [0,2,6,3]]
private theorem forgetSlice42x0 : Span (ForgetGoal 42) 0 16 :=
  checked (ok:=forgetOK 42) (start:=0) forgetSound forgetSlice42x0Data (by decide +kernel)

private def forgetSlice42x16Data : List ForgetWitness := [.low,.low,.low,.iso 8 [2,5,1,3,4,7,6,0],.low,.iso 8 [3,5,1,2,4,7,6,0],.cycle [0,2,6,3],.cycle [0,2,6,3],.low,.cycle [0,4,7,5],.cycle [0,4,7,5],.cycle [0,4,7,5],.cycle [0,4,7,5],.cycle [0,4,7,5],.cycle [0,2,6,3],.cycle [0,2,6,3]]
private theorem forgetSlice42x16 : Span (ForgetGoal 42) 16 32 :=
  checked (ok:=forgetOK 42) (start:=16) forgetSound forgetSlice42x16Data (by decide +kernel)

private theorem forgetRow42 : ForgetRow 42 :=
  (splice 16 forgetSlice42x0 forgetSlice42x16)

private def forgetSlice43x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [1,2,6,3],.low,.low,.low,.iso 8 [2,4,0,3,5,7,6,1],.low,.iso 8 [3,4,0,2,5,7,6,1],.cycle [1,2,6,3],.cycle [1,2,6,3]]
private theorem forgetSlice43x0 : Span (ForgetGoal 43) 0 16 :=
  checked (ok:=forgetOK 43) (start:=0) forgetSound forgetSlice43x0Data (by decide +kernel)

private def forgetSlice43x16Data : List ForgetWitness := [.low,.low,.low,.iso 8 [2,5,0,3,4,7,6,1],.low,.iso 8 [3,5,0,2,4,7,6,1],.cycle [1,2,6,3],.cycle [1,2,6,3],.low,.cycle [1,4,7,5],.cycle [1,4,7,5],.cycle [1,4,7,5],.cycle [1,4,7,5],.cycle [1,4,7,5],.cycle [1,2,6,3],.cycle [1,2,6,3]]
private theorem forgetSlice43x16 : Span (ForgetGoal 43) 16 32 :=
  checked (ok:=forgetOK 43) (start:=16) forgetSound forgetSlice43x16Data (by decide +kernel)

private theorem forgetRow43 : ForgetRow 43 :=
  (splice 16 forgetSlice43x0 forgetSlice43x16)

private def forgetSlice44x0Data : List ForgetWitness := [.low,.low,.low,.iso 7 [3,0,1,4,5,6,2,7],.low,.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.low,.cycle [2,4,7,6],.cycle [2,4,7,6],.cycle [2,4,7,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice44x0 : Span (ForgetGoal 44) 0 16 :=
  checked (ok:=forgetOK 44) (start:=0) forgetSound forgetSlice44x0Data (by decide +kernel)

private def forgetSlice44x16Data : List ForgetWitness := [.low,.cycle [2,5,7,6],.cycle [2,5,7,6],.cycle [2,5,7,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,4,7,5],.cycle [2,4,7,5],.cycle [2,4,7,5],.cycle [2,4,7,5],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice44x16 : Span (ForgetGoal 44) 16 32 :=
  checked (ok:=forgetOK 44) (start:=16) forgetSound forgetSlice44x16Data (by decide +kernel)

private theorem forgetRow44 : ForgetRow 44 :=
  (splice 16 forgetSlice44x0 forgetSlice44x16)

private def forgetSlice45x0Data : List ForgetWitness := [.low,.low,.low,.iso 7 [2,0,1,4,5,6,3,7],.low,.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.low,.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice45x0 : Span (ForgetGoal 45) 0 16 :=
  checked (ok:=forgetOK 45) (start:=0) forgetSound forgetSlice45x0Data (by decide +kernel)

private def forgetSlice45x16Data : List ForgetWitness := [.low,.cycle [3,5,7,6],.cycle [3,5,7,6],.cycle [3,5,7,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [3,4,7,5],.cycle [3,4,7,5],.cycle [3,4,7,5],.cycle [3,4,7,5],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6],.cycle [2,3,6]]
private theorem forgetSlice45x16 : Span (ForgetGoal 45) 16 32 :=
  checked (ok:=forgetOK 45) (start:=16) forgetSound forgetSlice45x16Data (by decide +kernel)

private theorem forgetRow45 : ForgetRow 45 :=
  (splice 16 forgetSlice45x0 forgetSlice45x16)

private def forgetSlice46x0Data : List ForgetWitness := [.low,.low,.low,.iso 7 [5,0,1,2,3,7,4,6],.low,.cycle [2,4,7,6],.cycle [2,4,7,6],.cycle [2,4,7,6],.low,.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [3,4,7,6],.cycle [2,4,3,6],.cycle [2,4,3,6],.cycle [2,4,3,6],.cycle [2,4,3,6]]
private theorem forgetSlice46x0 : Span (ForgetGoal 46) 0 16 :=
  checked (ok:=forgetOK 46) (start:=0) forgetSound forgetSlice46x0Data (by decide +kernel)

private def forgetSlice46x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7]]
private theorem forgetSlice46x16 : Span (ForgetGoal 46) 16 32 :=
  checked (ok:=forgetOK 46) (start:=16) forgetSound forgetSlice46x16Data (by decide +kernel)

private theorem forgetRow46 : ForgetRow 46 :=
  (splice 16 forgetSlice46x0 forgetSlice46x16)

private def forgetSlice47x0Data : List ForgetWitness := [.low,.low,.low,.iso 7 [4,0,1,2,3,7,5,6],.low,.cycle [2,5,7,6],.cycle [2,5,7,6],.cycle [2,5,7,6],.low,.cycle [3,5,7,6],.cycle [3,5,7,6],.cycle [3,5,7,6],.cycle [2,5,3,6],.cycle [2,5,3,6],.cycle [2,5,3,6],.cycle [2,5,3,6]]
private theorem forgetSlice47x0 : Span (ForgetGoal 47) 0 16 :=
  checked (ok:=forgetOK 47) (start:=0) forgetSound forgetSlice47x0Data (by decide +kernel)

private def forgetSlice47x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7]]
private theorem forgetSlice47x16 : Span (ForgetGoal 47) 16 32 :=
  checked (ok:=forgetOK 47) (start:=16) forgetSound forgetSlice47x16Data (by decide +kernel)

private theorem forgetRow47 : ForgetRow 47 :=
  (splice 16 forgetSlice47x0 forgetSlice47x16)

theorem forgetGroup0 : Span ForgetRow 0 48 :=
  (splice 24 (splice 12 (splice 6 (splice 3 (splice 1 (rowUnit 0 forgetRow0) (splice 2 (rowUnit 1 forgetRow1) (rowUnit 2 forgetRow2))) (splice 4 (rowUnit 3 forgetRow3) (splice 5 (rowUnit 4 forgetRow4) (rowUnit 5 forgetRow5)))) (splice 9 (splice 7 (rowUnit 6 forgetRow6) (splice 8 (rowUnit 7 forgetRow7) (rowUnit 8 forgetRow8))) (splice 10 (rowUnit 9 forgetRow9) (splice 11 (rowUnit 10 forgetRow10) (rowUnit 11 forgetRow11))))) (splice 18 (splice 15 (splice 13 (rowUnit 12 forgetRow12) (splice 14 (rowUnit 13 forgetRow13) (rowUnit 14 forgetRow14))) (splice 16 (rowUnit 15 forgetRow15) (splice 17 (rowUnit 16 forgetRow16) (rowUnit 17 forgetRow17)))) (splice 21 (splice 19 (rowUnit 18 forgetRow18) (splice 20 (rowUnit 19 forgetRow19) (rowUnit 20 forgetRow20))) (splice 22 (rowUnit 21 forgetRow21) (splice 23 (rowUnit 22 forgetRow22) (rowUnit 23 forgetRow23)))))) (splice 36 (splice 30 (splice 27 (splice 25 (rowUnit 24 forgetRow24) (splice 26 (rowUnit 25 forgetRow25) (rowUnit 26 forgetRow26))) (splice 28 (rowUnit 27 forgetRow27) (splice 29 (rowUnit 28 forgetRow28) (rowUnit 29 forgetRow29)))) (splice 33 (splice 31 (rowUnit 30 forgetRow30) (splice 32 (rowUnit 31 forgetRow31) (rowUnit 32 forgetRow32))) (splice 34 (rowUnit 33 forgetRow33) (splice 35 (rowUnit 34 forgetRow34) (rowUnit 35 forgetRow35))))) (splice 42 (splice 39 (splice 37 (rowUnit 36 forgetRow36) (splice 38 (rowUnit 37 forgetRow37) (rowUnit 38 forgetRow38))) (splice 40 (rowUnit 39 forgetRow39) (splice 41 (rowUnit 40 forgetRow40) (rowUnit 41 forgetRow41)))) (splice 45 (splice 43 (rowUnit 42 forgetRow42) (splice 44 (rowUnit 43 forgetRow43) (rowUnit 44 forgetRow44))) (splice 46 (rowUnit 45 forgetRow45) (splice 47 (rowUnit 46 forgetRow46) (rowUnit 47 forgetRow47)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
