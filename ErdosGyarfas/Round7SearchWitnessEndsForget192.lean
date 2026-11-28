import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice192x0Data : List ForgetWitness := [.low,.cycle [0,1,9,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,9,10],.cycle [0,1,9,3],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice192x0 : Span (ForgetGoal 192) 0 16 :=
  checked (ok:=forgetOK 192) (start:=0) forgetSound forgetSlice192x0Data (by decide +kernel)

private def forgetSlice192x16Data : List ForgetWitness := [.iso 19 [2,1,5,3,4,0,10,6,8,9,7],.cycle [0,1,7,5],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,9,10],.cycle [0,1,7,5],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice192x16 : Span (ForgetGoal 192) 16 32 :=
  checked (ok:=forgetOK 192) (start:=16) forgetSound forgetSlice192x16Data (by decide +kernel)

private theorem forgetRow192 : ForgetRow 192 :=
  (splice 16 forgetSlice192x0 forgetSlice192x16)

private def forgetSlice193x0Data : List ForgetWitness := [.low,.cycle [0,1,9,10],.cycle [1,2,6,7],.cycle [0,1,2,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,8,4,1,7,6,2,10],.cycle [0,1,4,8],.cycle [1,2,6,7],.cycle [0,1,2,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice193x0 : Span (ForgetGoal 193) 0 16 :=
  checked (ok:=forgetOK 193) (start:=0) forgetSound forgetSlice193x0Data (by decide +kernel)

private def forgetSlice193x16Data : List ForgetWitness := [.cycle [1,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [1,5,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice193x16 : Span (ForgetGoal 193) 16 32 :=
  checked (ok:=forgetOK 193) (start:=16) forgetSound forgetSlice193x16Data (by decide +kernel)

private theorem forgetRow193 : ForgetRow 193 :=
  (splice 16 forgetSlice193x0 forgetSlice193x16)

private def forgetSlice194x0Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [1,2,6,7],.cycle [0,2,10],.cycle [2,3,9,10],.cycle [0,2,10],.cycle [1,2,3,9],.cycle [0,2,10],.cycle [2,4,8,6],.cycle [0,2,10],.cycle [1,2,6,7],.cycle [0,2,10],.cycle [2,3,9,10],.cycle [0,2,10],.cycle [1,2,3,9],.cycle [0,2,10]]
private theorem forgetSlice194x0 : Span (ForgetGoal 194) 0 16 :=
  checked (ok:=forgetOK 194) (start:=0) forgetSound forgetSlice194x0Data (by decide +kernel)

private def forgetSlice194x16Data : List ForgetWitness := [.cycle [2,5,7,6],.cycle [0,2,10],.cycle [1,2,5,7],.cycle [0,2,10],.cycle [2,3,9,10],.cycle [0,2,10],.cycle [1,2,3,9],.cycle [0,2,10],.cycle [2,4,8,6],.cycle [0,2,10],.cycle [1,2,5,7],.cycle [0,2,10],.cycle [2,3,9,10],.cycle [0,2,10],.cycle [1,2,3,9],.cycle [0,2,10]]
private theorem forgetSlice194x16 : Span (ForgetGoal 194) 16 32 :=
  checked (ok:=forgetOK 194) (start:=16) forgetSound forgetSlice194x16Data (by decide +kernel)

private theorem forgetRow194 : ForgetRow 194 :=
  (splice 16 forgetSlice194x0 forgetSlice194x16)

private def forgetSlice195x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,9],.low,.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9],.low,.cycle [0,3,4,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,10],.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice195x0 : Span (ForgetGoal 195) 0 16 :=
  checked (ok:=forgetOK 195) (start:=0) forgetSound forgetSlice195x0Data (by decide +kernel)

private def forgetSlice195x16Data : List ForgetWitness := [.low,.cycle [0,3,9,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,10],.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,8,6,7,5,3,9,10],.cycle [0,3,4,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,10],.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice195x16 : Span (ForgetGoal 195) 16 32 :=
  checked (ok:=forgetOK 195) (start:=16) forgetSound forgetSlice195x16Data (by decide +kernel)

private theorem forgetRow195 : ForgetRow 195 :=
  (splice 16 forgetSlice195x0 forgetSlice195x16)

private def forgetSlice196x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,4,3,9],.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.cycle [1,4,3,9],.cycle [0,4,8]]
private theorem forgetSlice196x0 : Span (ForgetGoal 196) 0 16 :=
  checked (ok:=forgetOK 196) (start:=0) forgetSound forgetSlice196x0Data (by decide +kernel)

private def forgetSlice196x16Data : List ForgetWitness := [.low,.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8],.cycle [0,8,4,5,7,1,9,10],.cycle [0,4,8],.cycle [1,4,3,9],.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.cycle [1,4,3,9],.cycle [0,4,8]]
private theorem forgetSlice196x16 : Span (ForgetGoal 196) 16 32 :=
  checked (ok:=forgetOK 196) (start:=16) forgetSound forgetSlice196x16Data (by decide +kernel)

private theorem forgetRow196 : ForgetRow 196 :=
  (splice 16 forgetSlice196x0 forgetSlice196x16)

private def forgetSlice197x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7],.low,.cycle [0,5,2,10],.cycle [1,5,7],.cycle [1,5,7],.low,.cycle [0,5,3,9,1,7,6,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,7,6],.cycle [0,5,2,10],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice197x0 : Span (ForgetGoal 197) 0 16 :=
  checked (ok:=forgetOK 197) (start:=0) forgetSound forgetSlice197x0Data (by decide +kernel)

private def forgetSlice197x16Data : List ForgetWitness := [.low,.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,7,6],.cycle [0,5,2,10],.cycle [1,5,7],.cycle [1,5,7],.cycle [0,8,4,5,7,1,9,10],.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,7,6],.cycle [0,5,2,10],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice197x16 : Span (ForgetGoal 197) 16 32 :=
  checked (ok:=forgetOK 197) (start:=16) forgetSound forgetSlice197x16Data (by decide +kernel)

private theorem forgetRow197 : ForgetRow 197 :=
  (splice 16 forgetSlice197x0 forgetSlice197x16)

private def forgetSlice198x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,10,9],.cycle [0,1,8],.cycle [0,3,7,6,8,1,10,9],.cycle [0,1,8],.cycle [0,2,7,3],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8]]
private theorem forgetSlice198x0 : Span (ForgetGoal 198) 0 16 :=
  checked (ok:=forgetOK 198) (start:=0) forgetSound forgetSlice198x0Data (by decide +kernel)

private def forgetSlice198x16Data : List ForgetWitness := [.cycle [0,5,6,8],.cycle [0,1,8],.cycle [0,2,10,9],.cycle [0,1,8],.cycle [0,5,6,8],.cycle [0,1,8],.cycle [0,2,7,3],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8],.cycle [0,4,9],.cycle [0,1,8]]
private theorem forgetSlice198x16 : Span (ForgetGoal 198) 16 32 :=
  checked (ok:=forgetOK 198) (start:=16) forgetSound forgetSlice198x16Data (by decide +kernel)

private theorem forgetRow198 : ForgetRow 198 :=
  (splice 16 forgetSlice198x0 forgetSlice198x16)

private def forgetSlice199x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [0,8,1,3,7,2,10,9],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,4,9,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,4,9,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8]]
private theorem forgetSlice199x0 : Span (ForgetGoal 199) 0 16 :=
  checked (ok:=forgetOK 199) (start:=0) forgetSound forgetSlice199x0Data (by decide +kernel)

private def forgetSlice199x16Data : List ForgetWitness := [.cycle [1,5,6,8],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,5,6,8],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,4,9,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,4,9,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8]]
private theorem forgetSlice199x16 : Span (ForgetGoal 199) 16 32 :=
  checked (ok:=forgetOK 199) (start:=16) forgetSound forgetSlice199x16Data (by decide +kernel)

private theorem forgetRow199 : ForgetRow 199 :=
  (splice 16 forgetSlice199x0 forgetSlice199x16)

private def forgetSlice200x0Data : List ForgetWitness := [.low,.cycle [0,2,10,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,9,10],.cycle [0,2,4,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice200x0 : Span (ForgetGoal 200) 0 16 :=
  checked (ok:=forgetOK 200) (start:=0) forgetSound forgetSlice200x0Data (by decide +kernel)

private def forgetSlice200x16Data : List ForgetWitness := [.cycle [2,5,6,7],.cycle [0,2,10,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,9,10],.cycle [0,2,4,9],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,7],.cycle [2,3,7],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice200x16 : Span (ForgetGoal 200) 16 32 :=
  checked (ok:=forgetOK 200) (start:=16) forgetSound forgetSlice200x16Data (by decide +kernel)

private theorem forgetRow200 : ForgetRow 200 :=
  (splice 16 forgetSlice200x0 forgetSlice200x16)

private def forgetSlice201x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,8],.low,.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7],.low,.cycle [0,3,4,9],.cycle [0,8,1,3,7,2,10,9],.cycle [0,3,1,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7]]
private theorem forgetSlice201x0 : Span (ForgetGoal 201) 0 16 :=
  checked (ok:=forgetOK 201) (start:=0) forgetSound forgetSlice201x0Data (by decide +kernel)

private def forgetSlice201x16Data : List ForgetWitness := [.low,.cycle [3,5,6,7],.cycle [3,5,6,7],.cycle [0,3,1,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7],.cycle [3,5,6,7],.cycle [0,3,4,9],.cycle [3,5,6,7],.cycle [0,3,1,8],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7],.cycle [2,3,7]]
private theorem forgetSlice201x16 : Span (ForgetGoal 201) 16 32 :=
  checked (ok:=forgetOK 201) (start:=16) forgetSound forgetSlice201x16Data (by decide +kernel)

private theorem forgetRow201 : ForgetRow 201 :=
  (splice 16 forgetSlice201x0 forgetSlice201x16)

private def forgetSlice202x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [1,4,2,10],.cycle [0,4,9],.low,.cycle [0,4,9],.cycle [1,4,9,10],.cycle [0,4,9],.cycle [2,4,3,7],.cycle [0,4,9],.cycle [1,4,2,10],.cycle [0,4,9]]
private theorem forgetSlice202x0 : Span (ForgetGoal 202) 0 16 :=
  checked (ok:=forgetOK 202) (start:=0) forgetSound forgetSlice202x0Data (by decide +kernel)

private def forgetSlice202x16Data : List ForgetWitness := [.low,.cycle [0,4,9],.cycle [1,4,9,10],.cycle [0,4,9],.cycle [2,4,9,10],.cycle [0,4,9],.cycle [1,4,2,10],.cycle [0,4,9],.cycle [1,8,6,7,3,4,9,10],.cycle [0,4,9],.cycle [1,4,9,10],.cycle [0,4,9],.cycle [2,4,3,7],.cycle [0,4,9],.cycle [1,4,2,10],.cycle [0,4,9]]
private theorem forgetSlice202x16 : Span (ForgetGoal 202) 16 32 :=
  checked (ok:=forgetOK 202) (start:=16) forgetSound forgetSlice202x16Data (by decide +kernel)

private theorem forgetRow202 : ForgetRow 202 :=
  (splice 16 forgetSlice202x0 forgetSlice202x16)

private def forgetSlice203x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,8],.low,.cycle [0,5,6,8],.cycle [1,5,2,10],.cycle [0,5,1,8],.low,.cycle [0,5,6,8],.cycle [1,5,6,8],.cycle [0,5,1,8],.cycle [2,5,3,7],.cycle [0,5,6,8],.cycle [1,5,2,10],.cycle [0,5,1,8]]
private theorem forgetSlice203x0 : Span (ForgetGoal 203) 0 16 :=
  checked (ok:=forgetOK 203) (start:=0) forgetSound forgetSlice203x0Data (by decide +kernel)

private def forgetSlice203x16Data : List ForgetWitness := [.low,.cycle [0,5,4,9],.cycle [1,5,6,8],.cycle [0,5,1,8],.cycle [2,5,6,7],.cycle [0,5,4,9],.cycle [1,5,2,10],.cycle [0,5,1,8],.cycle [3,5,6,7],.cycle [0,5,4,9],.cycle [1,5,6,8],.cycle [0,5,1,8],.cycle [2,5,3,7],.cycle [0,5,4,9],.cycle [1,5,2,10],.cycle [0,5,1,8]]
private theorem forgetSlice203x16 : Span (ForgetGoal 203) 16 32 :=
  checked (ok:=forgetOK 203) (start:=16) forgetSound forgetSlice203x16Data (by decide +kernel)

private theorem forgetRow203 : ForgetRow 203 :=
  (splice 16 forgetSlice203x0 forgetSlice203x16)

private def forgetSlice204x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,4,9,6,2,10,1,7],.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7]]
private theorem forgetSlice204x0 : Span (ForgetGoal 204) 0 16 :=
  checked (ok:=forgetOK 204) (start:=0) forgetSound forgetSlice204x0Data (by decide +kernel)

private def forgetSlice204x16Data : List ForgetWitness := [.cycle [0,5,9,6,2,10,1,7],.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,4,9,5],.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7]]
private theorem forgetSlice204x16 : Span (ForgetGoal 204) 16 32 :=
  checked (ok:=forgetOK 204) (start:=16) forgetSound forgetSlice204x16Data (by decide +kernel)

private theorem forgetRow204 : ForgetRow 204 :=
  (splice 16 forgetSlice204x0 forgetSlice204x16)

private def forgetSlice205x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [1,3,8,10],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [0,7,6,9,4,1,10,8],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [1,3,8,10],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7]]
private theorem forgetSlice205x0 : Span (ForgetGoal 205) 0 16 :=
  checked (ok:=forgetOK 205) (start:=0) forgetSound forgetSlice205x0Data (by decide +kernel)

private def forgetSlice205x16Data : List ForgetWitness := [.cycle [0,7,6,9,5,1,10,8],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [1,3,8,10],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [1,4,9,5],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7],.cycle [1,3,8,10],.cycle [0,1,7],.cycle [1,2,10],.cycle [0,1,7]]
private theorem forgetSlice205x16 : Span (ForgetGoal 205) 16 32 :=
  checked (ok:=forgetOK 205) (start:=16) forgetSound forgetSlice205x16Data (by decide +kernel)

private theorem forgetRow205 : ForgetRow 205 :=
  (splice 16 forgetSlice205x0 forgetSlice205x16)

private def forgetSlice206x0Data : List ForgetWitness := [.low,.cycle [0,2,6,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,8,10],.cycle [0,2,3,8],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,9,6],.cycle [0,2,6,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,8,10],.cycle [0,2,3,8],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice206x0 : Span (ForgetGoal 206) 0 16 :=
  checked (ok:=forgetOK 206) (start:=0) forgetSound forgetSlice206x0Data (by decide +kernel)

private def forgetSlice206x16Data : List ForgetWitness := [.cycle [2,5,9,6],.cycle [0,2,6,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,8,10],.cycle [0,2,3,8],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,4,9,5],.cycle [0,2,6,7],.cycle [1,2,10],.cycle [1,2,10],.cycle [2,3,8,10],.cycle [0,2,3,8],.cycle [1,2,10],.cycle [1,2,10]]
private theorem forgetSlice206x16 : Span (ForgetGoal 206) 16 32 :=
  checked (ok:=forgetOK 206) (start:=16) forgetSound forgetSlice206x16Data (by decide +kernel)

private theorem forgetRow206 : ForgetRow 206 :=
  (splice 16 forgetSlice206x0 forgetSlice206x16)

private def forgetSlice207x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,2,10],.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8,10],.cycle [0,3,8],.cycle [2,3,8,10],.cycle [0,3,8],.cycle [1,3,2,10],.cycle [0,3,8]]
private theorem forgetSlice207x0 : Span (ForgetGoal 207) 0 16 :=
  checked (ok:=forgetOK 207) (start:=0) forgetSound forgetSlice207x0Data (by decide +kernel)

private def forgetSlice207x16Data : List ForgetWitness := [.low,.cycle [0,3,8],.cycle [1,3,8,10],.cycle [0,3,8],.cycle [2,3,8,10],.cycle [0,3,8],.cycle [1,3,2,10],.cycle [0,3,8],.cycle [3,4,9,5],.cycle [0,3,8],.cycle [1,3,8,10],.cycle [0,3,8],.cycle [2,3,8,10],.cycle [0,3,8],.cycle [1,3,2,10],.cycle [0,3,8]]
private theorem forgetSlice207x16 : Span (ForgetGoal 207) 16 32 :=
  checked (ok:=forgetOK 207) (start:=16) forgetSound forgetSlice207x16Data (by decide +kernel)

private theorem forgetRow207 : ForgetRow 207 :=
  (splice 16 forgetSlice207x0 forgetSlice207x16)

private def forgetSlice208x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7],.low,.cycle [2,4,9,6],.cycle [1,4,2,10],.cycle [0,4,1,7],.low,.cycle [0,4,3,8],.cycle [0,7,6,9,4,1,10,8],.cycle [0,4,1,7],.cycle [2,4,9,6],.cycle [0,4,3,8],.cycle [1,4,2,10],.cycle [0,4,1,7]]
private theorem forgetSlice208x0 : Span (ForgetGoal 208) 0 16 :=
  checked (ok:=forgetOK 208) (start:=0) forgetSound forgetSlice208x0Data (by decide +kernel)

private def forgetSlice208x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice208x16 : Span (ForgetGoal 208) 16 32 :=
  checked (ok:=forgetOK 208) (start:=16) forgetSound forgetSlice208x16Data (by decide +kernel)

private theorem forgetRow208 : ForgetRow 208 :=
  (splice 16 forgetSlice208x0 forgetSlice208x16)

private def forgetSlice209x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,7],.low,.cycle [2,5,9,6],.cycle [1,5,2,10],.cycle [0,5,1,7],.low,.cycle [0,5,3,8],.cycle [0,7,6,9,5,1,10,8],.cycle [0,5,1,7],.cycle [2,5,9,6],.cycle [0,5,3,8],.cycle [1,5,2,10],.cycle [0,5,1,7]]
private theorem forgetSlice209x0 : Span (ForgetGoal 209) 0 16 :=
  checked (ok:=forgetOK 209) (start:=0) forgetSound forgetSlice209x0Data (by decide +kernel)

private def forgetSlice209x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice209x16 : Span (ForgetGoal 209) 16 32 :=
  checked (ok:=forgetOK 209) (start:=16) forgetSound forgetSlice209x16Data (by decide +kernel)

private theorem forgetRow209 : ForgetRow 209 :=
  (splice 16 forgetSlice209x0 forgetSlice209x16)

private def forgetSlice210x0Data : List ForgetWitness := [.low,.cycle [0,1,10],.cycle [0,2,6,8],.cycle [0,1,10],.cycle [0,3,9,10],.cycle [0,1,10],.cycle [0,2,6,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10]]
private theorem forgetSlice210x0 : Span (ForgetGoal 210) 0 16 :=
  checked (ok:=forgetOK 210) (start:=0) forgetSound forgetSlice210x0Data (by decide +kernel)

private def forgetSlice210x16Data : List ForgetWitness := [.iso 18 [2,5,1,3,4,0,6,10,8,9,7],.cycle [0,1,10],.cycle [0,2,6,8],.cycle [0,1,10],.cycle [0,3,9,10],.cycle [0,1,10],.cycle [0,2,6,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10],.cycle [0,4,8],.cycle [0,1,10]]
private theorem forgetSlice210x16 : Span (ForgetGoal 210) 16 32 :=
  checked (ok:=forgetOK 210) (start:=16) forgetSound forgetSlice210x16Data (by decide +kernel)

private theorem forgetRow210 : ForgetRow 210 :=
  (splice 16 forgetSlice210x0 forgetSlice210x16)

private def forgetSlice211x0Data : List ForgetWitness := [.low,.cycle [0,1,10],.cycle [1,2,6,7],.cycle [0,1,10],.cycle [1,3,9,10],.cycle [0,1,10],.cycle [1,2,6,7],.cycle [0,1,10],.iso 18 [2,4,0,3,5,1,6,10,7,9,8],.cycle [0,1,10],.cycle [1,2,6,7],.cycle [0,1,10],.cycle [1,3,9,10],.cycle [0,1,10],.cycle [1,2,6,7],.cycle [0,1,10]]
private theorem forgetSlice211x0 : Span (ForgetGoal 211) 0 16 :=
  checked (ok:=forgetOK 211) (start:=0) forgetSound forgetSlice211x0Data (by decide +kernel)

private def forgetSlice211x16Data : List ForgetWitness := [.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10],.cycle [1,5,7],.cycle [0,1,10]]
private theorem forgetSlice211x16 : Span (ForgetGoal 211) 16 32 :=
  checked (ok:=forgetOK 211) (start:=16) forgetSound forgetSlice211x16Data (by decide +kernel)

private theorem forgetRow211 : ForgetRow 211 :=
  (splice 16 forgetSlice211x0 forgetSlice211x16)

private def forgetSlice212x0Data : List ForgetWitness := [.low,.cycle [0,2,6,8],.cycle [1,2,6,7],.cycle [0,2,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,4,8,6],.cycle [0,2,4,8],.cycle [1,2,6,7],.cycle [0,2,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice212x0 : Span (ForgetGoal 212) 0 16 :=
  checked (ok:=forgetOK 212) (start:=0) forgetSound forgetSlice212x0Data (by decide +kernel)

private def forgetSlice212x16Data : List ForgetWitness := [.cycle [2,5,7,6],.cycle [0,2,6,8],.cycle [1,2,5,7],.cycle [0,2,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,4,8,6],.cycle [0,2,4,8],.cycle [1,2,5,7],.cycle [0,2,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice212x16 : Span (ForgetGoal 212) 16 32 :=
  checked (ok:=forgetOK 212) (start:=16) forgetSound forgetSlice212x16Data (by decide +kernel)

private theorem forgetRow212 : ForgetRow 212 :=
  (splice 16 forgetSlice212x0 forgetSlice212x16)

private def forgetSlice213x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,1,10],.low,.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.low,.cycle [0,3,4,8],.cycle [1,3,9,10],.cycle [0,3,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice213x0 : Span (ForgetGoal 213) 0 16 :=
  checked (ok:=forgetOK 213) (start:=0) forgetSound forgetSlice213x0Data (by decide +kernel)

private def forgetSlice213x16Data : List ForgetWitness := [.low,.cycle [0,3,9,10],.cycle [1,3,5,7],.cycle [0,3,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [0,8,4,3,5,7,1,10],.cycle [0,3,4,8],.cycle [1,3,5,7],.cycle [0,3,1,10],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9],.cycle [2,3,9]]
private theorem forgetSlice213x16 : Span (ForgetGoal 213) 16 32 :=
  checked (ok:=forgetOK 213) (start:=16) forgetSound forgetSlice213x16Data (by decide +kernel)

private theorem forgetRow213 : ForgetRow 213 :=
  (splice 16 forgetSlice213x0 forgetSlice213x16)

private def forgetSlice214x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,7,6,8,4,3,9,10],.cycle [0,4,8],.cycle [2,4,3,9],.cycle [0,4,8],.cycle [2,4,3,9],.cycle [0,4,8]]
private theorem forgetSlice214x0 : Span (ForgetGoal 214) 0 16 :=
  checked (ok:=forgetOK 214) (start:=0) forgetSound forgetSlice214x0Data (by decide +kernel)

private def forgetSlice214x16Data : List ForgetWitness := [.low,.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8],.cycle [2,4,8,6],.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8],.cycle [1,7,6,8,4,3,9,10],.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8],.cycle [2,4,3,9],.cycle [0,4,8],.cycle [1,4,5,7],.cycle [0,4,8]]
private theorem forgetSlice214x16 : Span (ForgetGoal 214) 16 32 :=
  checked (ok:=forgetOK 214) (start:=16) forgetSound forgetSlice214x16Data (by decide +kernel)

private theorem forgetRow214 : ForgetRow 214 :=
  (splice 16 forgetSlice214x0 forgetSlice214x16)

private def forgetSlice215x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,7],.low,.cycle [2,5,7,6],.cycle [1,5,7],.cycle [1,5,7],.low,.cycle [0,8,6,7,5,3,9,10],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,3,9],.cycle [2,5,3,9],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice215x0 : Span (ForgetGoal 215) 0 16 :=
  checked (ok:=forgetOK 215) (start:=0) forgetSound forgetSlice215x0Data (by decide +kernel)

private def forgetSlice215x16Data : List ForgetWitness := [.low,.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,7,6],.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [0,8,6,7,5,3,9,10],.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7],.cycle [2,5,3,9],.cycle [0,5,4,8],.cycle [1,5,7],.cycle [1,5,7]]
private theorem forgetSlice215x16 : Span (ForgetGoal 215) 16 32 :=
  checked (ok:=forgetOK 215) (start:=16) forgetSound forgetSlice215x16Data (by decide +kernel)

private theorem forgetRow215 : ForgetRow 215 :=
  (splice 16 forgetSlice215x0 forgetSlice215x16)

private def forgetSlice216x0Data : List ForgetWitness := [.low,.cycle [0,1,7,10],.cycle [0,2,7,10],.cycle [0,1,7,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,4,7,10],.cycle [0,1,7,4],.cycle [0,2,7,4],.cycle [0,1,7,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10]]
private theorem forgetSlice216x0 : Span (ForgetGoal 216) 0 16 :=
  checked (ok:=forgetOK 216) (start:=0) forgetSound forgetSlice216x0Data (by decide +kernel)

private def forgetSlice216x16Data : List ForgetWitness := [.cycle [0,5,8,6],.cycle [0,1,7,10],.cycle [0,2,7,10],.cycle [0,1,7,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,4,7,10],.cycle [0,1,7,4],.cycle [0,2,7,4],.cycle [0,1,7,2],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10],.cycle [0,3,10]]
private theorem forgetSlice216x16 : Span (ForgetGoal 216) 16 32 :=
  checked (ok:=forgetOK 216) (start:=16) forgetSound forgetSlice216x16Data (by decide +kernel)

private theorem forgetRow216 : ForgetRow 216 :=
  (splice 16 forgetSlice216x0 forgetSlice216x16)

private def forgetSlice217x0Data : List ForgetWitness := [.low,.cycle [0,1,7,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,10,7],.cycle [0,1,3,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice217x0 : Span (ForgetGoal 217) 0 16 :=
  checked (ok:=forgetOK 217) (start:=0) forgetSound forgetSlice217x0Data (by decide +kernel)

private def forgetSlice217x16Data : List ForgetWitness := [.cycle [1,5,8],.cycle [1,5,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,5,8],.cycle [1,5,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice217x16 : Span (ForgetGoal 217) 16 32 :=
  checked (ok:=forgetOK 217) (start:=16) forgetSound forgetSlice217x16Data (by decide +kernel)

private theorem forgetRow217 : ForgetRow 217 :=
  (splice 16 forgetSlice217x0 forgetSlice217x16)

private def forgetSlice218x0Data : List ForgetWitness := [.low,.cycle [0,2,7,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice218x0 : Span (ForgetGoal 218) 0 16 :=
  checked (ok:=forgetOK 218) (start:=0) forgetSound forgetSlice218x0Data (by decide +kernel)

private def forgetSlice218x16Data : List ForgetWitness := [.cycle [0,6,8,5,2,9,3,10],.cycle [0,2,7,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,9],.cycle [2,3,9],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice218x16 : Span (ForgetGoal 218) 16 32 :=
  checked (ok:=forgetOK 218) (start:=16) forgetSound forgetSlice218x16Data (by decide +kernel)

private theorem forgetRow218 : ForgetRow 218 :=
  (splice 16 forgetSlice218x0 forgetSlice218x16)

private def forgetSlice219x0Data : List ForgetWitness := [.low,.cycle [0,3,10],.cycle [1,3,10,7],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [3,4,7,10],.cycle [0,3,10],.cycle [1,3,4,7],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10]]
private theorem forgetSlice219x0 : Span (ForgetGoal 219) 0 16 :=
  checked (ok:=forgetOK 219) (start:=0) forgetSound forgetSlice219x0Data (by decide +kernel)

private def forgetSlice219x16Data : List ForgetWitness := [.cycle [2,7,10,3,5,8,6,9],.cycle [0,3,10],.cycle [1,3,5,8],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [3,4,7,10],.cycle [0,3,10],.cycle [1,3,4,7],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10],.cycle [2,3,9],.cycle [0,3,10]]
private theorem forgetSlice219x16 : Span (ForgetGoal 219) 16 32 :=
  checked (ok:=forgetOK 219) (start:=16) forgetSound forgetSlice219x16Data (by decide +kernel)

private theorem forgetRow219 : ForgetRow 219 :=
  (splice 16 forgetSlice219x0 forgetSlice219x16)

private def forgetSlice220x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,7],.low,.cycle [2,4,7],.cycle [1,4,7],.cycle [1,4,7],.low,.cycle [0,4,3,10],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice220x0 : Span (ForgetGoal 220) 0 16 :=
  checked (ok:=forgetOK 220) (start:=0) forgetSound forgetSlice220x0Data (by decide +kernel)

private def forgetSlice220x16Data : List ForgetWitness := [.low,.cycle [0,4,7,10],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,4,7],.cycle [1,4,7],.cycle [3,4,7,10],.cycle [0,4,3,10],.cycle [1,4,7],.cycle [1,4,7],.cycle [2,4,7],.cycle [2,4,7],.cycle [1,4,7],.cycle [1,4,7]]
private theorem forgetSlice220x16 : Span (ForgetGoal 220) 16 32 :=
  checked (ok:=forgetOK 220) (start:=16) forgetSound forgetSlice220x16Data (by decide +kernel)

private theorem forgetRow220 : ForgetRow 220 :=
  (splice 16 forgetSlice220x0 forgetSlice220x16)

private def forgetSlice221x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,8],.low,.cycle [0,5,8,6],.cycle [1,5,8],.cycle [1,5,8],.low,.cycle [0,5,3,10],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,3,9],.cycle [0,5,3,10],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice221x0 : Span (ForgetGoal 221) 0 16 :=
  checked (ok:=forgetOK 221) (start:=0) forgetSound forgetSlice221x0Data (by decide +kernel)

private def forgetSlice221x16Data : List ForgetWitness := [.low,.cycle [0,5,8,6],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,4,7],.cycle [0,5,8,6],.cycle [1,5,8],.cycle [1,5,8],.cycle [0,6,9,3,5,4,7,10],.cycle [0,5,3,10],.cycle [1,5,8],.cycle [1,5,8],.cycle [2,5,3,9],.cycle [0,5,3,10],.cycle [1,5,8],.cycle [1,5,8]]
private theorem forgetSlice221x16 : Span (ForgetGoal 221) 16 32 :=
  checked (ok:=forgetOK 221) (start:=16) forgetSound forgetSlice221x16Data (by decide +kernel)

private theorem forgetRow221 : ForgetRow 221 :=
  (splice 16 forgetSlice221x0 forgetSlice221x16)

private def forgetSlice222x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,10,7],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,4,7],.cycle [0,1,7],.cycle [0,4,7],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7]]
private theorem forgetSlice222x0 : Span (ForgetGoal 222) 0 16 :=
  checked (ok:=forgetOK 222) (start:=0) forgetSound forgetSlice222x0Data (by decide +kernel)

private def forgetSlice222x16Data : List ForgetWitness := [.cycle [0,5,8,6,9,3,10,7],.cycle [0,1,7],.cycle [0,2,8,5],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,4,7],.cycle [0,1,7],.cycle [0,4,7],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7],.cycle [0,3,9],.cycle [0,1,7]]
private theorem forgetSlice222x16 : Span (ForgetGoal 222) 16 32 :=
  checked (ok:=forgetOK 222) (start:=16) forgetSound forgetSlice222x16Data (by decide +kernel)

private theorem forgetRow222 : ForgetRow 222 :=
  (splice 16 forgetSlice222x0 forgetSlice222x16)

private def forgetSlice223x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,8,6],.cycle [0,1,7],.cycle [1,3,9,6],.cycle [0,1,7],.cycle [1,2,8,6],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7]]
private theorem forgetSlice223x0 : Span (ForgetGoal 223) 0 16 :=
  checked (ok:=forgetOK 223) (start:=0) forgetSound forgetSlice223x0Data (by decide +kernel)

private def forgetSlice223x16Data : List ForgetWitness := [.cycle [1,5,8,6],.cycle [0,1,7],.cycle [1,2,8,5],.cycle [0,1,7],.cycle [1,3,9,6],.cycle [0,1,7],.cycle [1,2,8,5],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7],.cycle [1,4,7],.cycle [0,1,7]]
private theorem forgetSlice223x16 : Span (ForgetGoal 223) 16 32 :=
  checked (ok:=forgetOK 223) (start:=16) forgetSound forgetSlice223x16Data (by decide +kernel)

private theorem forgetRow223 : ForgetRow 223 :=
  (splice 16 forgetSlice223x0 forgetSlice223x16)

private def forgetSlice224x0Data : List ForgetWitness := [.low,.cycle [0,2,10,7],.cycle [1,2,8,6],.cycle [0,2,1,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,4,7,10],.cycle [0,2,4,7],.cycle [1,2,4,7],.cycle [0,2,1,7],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice224x0 : Span (ForgetGoal 224) 0 16 :=
  checked (ok:=forgetOK 224) (start:=0) forgetSound forgetSlice224x0Data (by decide +kernel)

private def forgetSlice224x16Data : List ForgetWitness := [.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [2,3,10]]
private theorem forgetSlice224x16 : Span (ForgetGoal 224) 16 32 :=
  checked (ok:=forgetOK 224) (start:=16) forgetSound forgetSlice224x16Data (by decide +kernel)

private theorem forgetRow224 : ForgetRow 224 :=
  (splice 16 forgetSlice224x0 forgetSlice224x16)

private def forgetSlice225x0Data : List ForgetWitness := [.low,.cycle [0,3,9],.cycle [1,3,9,6],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [3,4,7,10],.cycle [0,3,9],.cycle [1,3,4,7],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9]]
private theorem forgetSlice225x0 : Span (ForgetGoal 225) 0 16 :=
  checked (ok:=forgetOK 225) (start:=0) forgetSound forgetSlice225x0Data (by decide +kernel)

private def forgetSlice225x16Data : List ForgetWitness := [.cycle [0,7,1,6,8,5,3,9],.cycle [0,3,9],.cycle [1,3,9,6],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [3,4,7,10],.cycle [0,3,9],.cycle [1,3,4,7],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9],.cycle [2,3,10],.cycle [0,3,9]]
private theorem forgetSlice225x16 : Span (ForgetGoal 225) 16 32 :=
  checked (ok:=forgetOK 225) (start:=16) forgetSound forgetSlice225x16Data (by decide +kernel)

private theorem forgetRow225 : ForgetRow 225 :=
  (splice 16 forgetSlice225x0 forgetSlice225x16)

private def forgetSlice226x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7],.low,.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7],.cycle [2,4,3,10],.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7]]
private theorem forgetSlice226x0 : Span (ForgetGoal 226) 0 16 :=
  checked (ok:=forgetOK 226) (start:=0) forgetSound forgetSlice226x0Data (by decide +kernel)

private def forgetSlice226x16Data : List ForgetWitness := [.low,.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7],.cycle [2,4,5,8],.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7],.cycle [3,4,7,10],.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7],.cycle [2,4,3,10],.cycle [0,4,7],.cycle [1,4,7],.cycle [0,4,7]]
private theorem forgetSlice226x16 : Span (ForgetGoal 226) 16 32 :=
  checked (ok:=forgetOK 226) (start:=16) forgetSound forgetSlice226x16Data (by decide +kernel)

private theorem forgetRow226 : ForgetRow 226 :=
  (splice 16 forgetSlice226x0 forgetSlice226x16)

private def forgetSlice227x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,7],.low,.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.low,.cycle [0,5,3,9],.cycle [1,5,8,6],.cycle [0,5,1,7],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8]]
private theorem forgetSlice227x0 : Span (ForgetGoal 227) 0 16 :=
  checked (ok:=forgetOK 227) (start:=0) forgetSound forgetSlice227x0Data (by decide +kernel)

private def forgetSlice227x16Data : List ForgetWitness := [.low,.cycle [0,5,4,7],.cycle [1,5,4,7],.cycle [0,5,1,7],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [0,7,1,6,8,5,3,9],.cycle [0,5,3,9],.cycle [1,5,4,7],.cycle [0,5,1,7],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8]]
private theorem forgetSlice227x16 : Span (ForgetGoal 227) 16 32 :=
  checked (ok:=forgetOK 227) (start:=16) forgetSound forgetSlice227x16Data (by decide +kernel)

private theorem forgetRow227 : ForgetRow 227 :=
  (splice 16 forgetSlice227x0 forgetSlice227x16)

private def forgetSlice228x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,10,7],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,4,10,7],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,3,10,4],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7]]
private theorem forgetSlice228x0 : Span (ForgetGoal 228) 0 16 :=
  checked (ok:=forgetOK 228) (start:=0) forgetSound forgetSlice228x0Data (by decide +kernel)

private def forgetSlice228x16Data : List ForgetWitness := [.cycle [0,5,8],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,5,8],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,5,8],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7],.cycle [0,5,8],.cycle [0,1,7],.cycle [0,2,7],.cycle [0,1,7]]
private theorem forgetSlice228x16 : Span (ForgetGoal 228) 16 32 :=
  checked (ok:=forgetOK 228) (start:=16) forgetSound forgetSlice228x16Data (by decide +kernel)

private theorem forgetRow228 : ForgetRow 228 :=
  (splice 16 forgetSlice228x0 forgetSlice228x16)

private def forgetSlice229x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,9],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,4,10,7],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,9],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7]]
private theorem forgetSlice229x0 : Span (ForgetGoal 229) 0 16 :=
  checked (ok:=forgetOK 229) (start:=0) forgetSound forgetSlice229x0Data (by decide +kernel)

private def forgetSlice229x16Data : List ForgetWitness := [.cycle [0,7,2,6,9,1,5,8],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,9],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,4,10,7],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7],.cycle [1,3,9],.cycle [0,1,7],.cycle [1,2,7],.cycle [0,1,7]]
private theorem forgetSlice229x16 : Span (ForgetGoal 229) 16 32 :=
  checked (ok:=forgetOK 229) (start:=16) forgetSound forgetSlice229x16Data (by decide +kernel)

private theorem forgetRow229 : ForgetRow 229 :=
  (splice 16 forgetSlice229x0 forgetSlice229x16)

private def forgetSlice230x0Data : List ForgetWitness := [.low,.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,9,6],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,4,10,7],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,9,6],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7]]
private theorem forgetSlice230x0 : Span (ForgetGoal 230) 0 16 :=
  checked (ok:=forgetOK 230) (start:=0) forgetSound forgetSlice230x0Data (by decide +kernel)

private def forgetSlice230x16Data : List ForgetWitness := [.cycle [2,5,8,6],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,9,6],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,4,10,7],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7],.cycle [2,3,9,6],.cycle [0,2,7],.cycle [1,2,7],.cycle [0,2,7]]
private theorem forgetSlice230x16 : Span (ForgetGoal 230) 16 32 :=
  checked (ok:=forgetOK 230) (start:=16) forgetSound forgetSlice230x16Data (by decide +kernel)

private theorem forgetRow230 : ForgetRow 230 :=
  (splice 16 forgetSlice230x0 forgetSlice230x16)

private def forgetSlice231x0Data : List ForgetWitness := [.low,.cycle [0,3,10,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,6],.cycle [0,3,2,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,10],.cycle [3,4,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,10],.cycle [3,4,10],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice231x0 : Span (ForgetGoal 231) 0 16 :=
  checked (ok:=forgetOK 231) (start:=0) forgetSound forgetSlice231x0Data (by decide +kernel)

private def forgetSlice231x16Data : List ForgetWitness := [.cycle [0,7,2,6,9,3,5,8],.cycle [0,3,5,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,6],.cycle [0,3,2,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,10],.cycle [3,4,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,10],.cycle [3,4,10],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice231x16 : Span (ForgetGoal 231) 16 32 :=
  checked (ok:=forgetOK 231) (start:=16) forgetSound forgetSlice231x16Data (by decide +kernel)

private theorem forgetRow231 : ForgetRow 231 :=
  (splice 16 forgetSlice231x0 forgetSlice231x16)

private def forgetSlice232x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7],.low,.cycle [0,4,2,7],.cycle [1,4,2,7],.cycle [0,4,1,7],.low,.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10]]
private theorem forgetSlice232x0 : Span (ForgetGoal 232) 0 16 :=
  checked (ok:=forgetOK 232) (start:=0) forgetSound forgetSlice232x0Data (by decide +kernel)

private def forgetSlice232x16Data : List ForgetWitness := [.low,.cycle [0,4,5,8],.cycle [1,4,10,7],.cycle [0,4,1,7],.cycle [2,4,10,7],.cycle [0,4,2,7],.cycle [1,4,2,7],.cycle [0,4,1,7],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10],.cycle [3,4,10]]
private theorem forgetSlice232x16 : Span (ForgetGoal 232) 16 32 :=
  checked (ok:=forgetOK 232) (start:=16) forgetSound forgetSlice232x16Data (by decide +kernel)

private theorem forgetRow232 : ForgetRow 232 :=
  (splice 16 forgetSlice232x0 forgetSlice232x16)

private def forgetSlice233x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,8],.low,.cycle [0,5,8],.cycle [1,5,2,7],.cycle [0,5,8],.low,.cycle [0,5,8],.cycle [1,5,3,9],.cycle [0,5,8],.cycle [2,5,8,6],.cycle [0,5,8],.cycle [1,5,2,7],.cycle [0,5,8]]
private theorem forgetSlice233x0 : Span (ForgetGoal 233) 0 16 :=
  checked (ok:=forgetOK 233) (start:=0) forgetSound forgetSlice233x0Data (by decide +kernel)

private def forgetSlice233x16Data : List ForgetWitness := [.low,.cycle [0,5,8],.cycle [0,7,2,6,9,1,5,8],.cycle [0,5,8],.cycle [2,5,8,6],.cycle [0,5,8],.cycle [1,5,2,7],.cycle [0,5,8],.cycle [3,5,4,10],.cycle [0,5,8],.cycle [1,5,3,9],.cycle [0,5,8],.cycle [2,5,8,6],.cycle [0,5,8],.cycle [1,5,2,7],.cycle [0,5,8]]
private theorem forgetSlice233x16 : Span (ForgetGoal 233) 16 32 :=
  checked (ok:=forgetOK 233) (start:=16) forgetSound forgetSlice233x16Data (by decide +kernel)

private theorem forgetRow233 : ForgetRow 233 :=
  (splice 16 forgetSlice233x0 forgetSlice233x16)

private def forgetSlice234x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,7,2],.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,1,8,4],.cycle [0,2,7,1,8,10,6,3],.cycle [0,1,7,2]]
private theorem forgetSlice234x0 : Span (ForgetGoal 234) 0 16 :=
  checked (ok:=forgetOK 234) (start:=0) forgetSound forgetSlice234x0Data (by decide +kernel)

private def forgetSlice234x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,7,2],.low,.cycle [0,1,7,2,9,10,6,3],.cycle [0,2,9,5],.cycle [0,1,7,2],.low,.cycle [0,1,8,4],.cycle [0,2,9,5],.cycle [0,1,7,2],.cycle [0,4,8,1,7,2,9,5],.cycle [0,1,8,4],.cycle [0,2,9,5],.cycle [0,1,7,2]]
private theorem forgetSlice234x16 : Span (ForgetGoal 234) 16 32 :=
  checked (ok:=forgetOK 234) (start:=16) forgetSound forgetSlice234x16Data (by decide +kernel)

private theorem forgetRow234 : ForgetRow 234 :=
  (splice 16 forgetSlice234x0 forgetSlice234x16)

private def forgetSlice235x0Data : List ForgetWitness := [.low,.iso 20 [2,5,0,3,4,7,6,8,1,9,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6,7],.cycle [1,3,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice235x0 : Span (ForgetGoal 235) 0 16 :=
  checked (ok:=forgetOK 235) (start:=0) forgetSound forgetSlice235x0Data (by decide +kernel)

private def forgetSlice235x16Data : List ForgetWitness := [.cycle [1,5,9,2,7,6,10,8],.cycle [1,5,9,2,7,6,10,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6,7],.cycle [1,3,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice235x16 : Span (ForgetGoal 235) 16 32 :=
  checked (ok:=forgetOK 235) (start:=16) forgetSound forgetSlice235x16Data (by decide +kernel)

private theorem forgetRow235 : ForgetRow 235 :=
  (splice 16 forgetSlice235x0 forgetSlice235x16)

private def forgetSlice236x0Data : List ForgetWitness := [.low,.iso 20 [1,4,0,3,5,7,6,9,2,8,10],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,7,6,10,9,2,4,8],.cycle [1,7,6,10,9,2,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice236x0 : Span (ForgetGoal 236) 0 16 :=
  checked (ok:=forgetOK 236) (start:=0) forgetSound forgetSlice236x0Data (by decide +kernel)

private def forgetSlice236x16Data : List ForgetWitness := [.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice236x16 : Span (ForgetGoal 236) 16 32 :=
  checked (ok:=forgetOK 236) (start:=16) forgetSound forgetSlice236x16Data (by decide +kernel)

private theorem forgetRow236 : ForgetRow 236 :=
  (splice 16 forgetSlice236x0 forgetSlice236x16)

private def forgetSlice237x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6,7],.low,.cycle [2,3,6,7],.cycle [1,3,2,7],.cycle [1,3,2,7],.low,.cycle [2,7,6,3,4,8,10,9],.cycle [1,3,4,8],.cycle [1,3,4,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,3,2,7],.cycle [1,3,2,7]]
private theorem forgetSlice237x0 : Span (ForgetGoal 237) 0 16 :=
  checked (ok:=forgetOK 237) (start:=0) forgetSound forgetSlice237x0Data (by decide +kernel)

private def forgetSlice237x16Data : List ForgetWitness := [.low,.cycle [1,7,6,3,5,9,10,8],.cycle [1,3,6,7],.cycle [1,3,6,7],.cycle [2,3,5,9],.cycle [2,3,5,9],.cycle [1,3,2,7],.cycle [1,3,2,7],.cycle [1,7,2,9,5,3,4,8],.cycle [1,7,2,9,5,3,4,8],.cycle [1,3,4,8],.cycle [1,3,4,8],.cycle [2,3,5,9],.cycle [2,3,5,9],.cycle [1,3,2,7],.cycle [1,3,2,7]]
private theorem forgetSlice237x16 : Span (ForgetGoal 237) 16 32 :=
  checked (ok:=forgetOK 237) (start:=16) forgetSound forgetSlice237x16Data (by decide +kernel)

private theorem forgetRow237 : ForgetRow 237 :=
  (splice 16 forgetSlice237x0 forgetSlice237x16)

private def forgetSlice238x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8],.low,.cycle [1,7,6,10,9,2,4,8],.cycle [1,4,8],.cycle [1,4,8],.low,.cycle [2,7,6,3,4,8,10,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,7,2,4,3,6,10,8],.cycle [1,7,2,4,3,6,10,8],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice238x0 : Span (ForgetGoal 238) 0 16 :=
  checked (ok:=forgetOK 238) (start:=0) forgetSound forgetSlice238x0Data (by decide +kernel)

private def forgetSlice238x16Data : List ForgetWitness := [.low,.cycle [1,7,6,10,9,5,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,5,9],.cycle [2,4,5,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,7,6,10,9,5,4,8],.cycle [1,7,6,10,9,5,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [2,4,5,9],.cycle [2,4,5,9],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice238x16 : Span (ForgetGoal 238) 16 32 :=
  checked (ok:=forgetOK 238) (start:=16) forgetSound forgetSlice238x16Data (by decide +kernel)

private theorem forgetRow238 : ForgetRow 238 :=
  (splice 16 forgetSlice238x0 forgetSlice238x16)

private def forgetSlice239x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9,2,7,6,10,8],.low,.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9],.low,.cycle [1,7,6,3,5,9,10,8],.cycle [1,5,3,6,10,9,2,7],.cycle [1,5,3,6,10,9,2,7],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9]]
private theorem forgetSlice239x0 : Span (ForgetGoal 239) 0 16 :=
  checked (ok:=forgetOK 239) (start:=0) forgetSound forgetSlice239x0Data (by decide +kernel)

private def forgetSlice239x16Data : List ForgetWitness := [.low,.cycle [1,7,6,10,9,5,4,8],.cycle [1,5,4,8],.cycle [1,5,4,8],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9],.cycle [1,7,6,3,5,9,10,8],.cycle [1,7,6,3,5,9,10,8],.cycle [1,5,4,8],.cycle [1,5,4,8],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9],.cycle [2,5,9]]
private theorem forgetSlice239x16 : Span (ForgetGoal 239) 16 32 :=
  checked (ok:=forgetOK 239) (start:=16) forgetSound forgetSlice239x16Data (by decide +kernel)

private theorem forgetRow239 : ForgetRow 239 :=
  (splice 16 forgetSlice239x0 forgetSlice239x16)

theorem forgetGroup192 : Span ForgetRow 192 240 :=
  (splice 216 (splice 204 (splice 198 (splice 195 (splice 193 (rowUnit 192 forgetRow192) (splice 194 (rowUnit 193 forgetRow193) (rowUnit 194 forgetRow194))) (splice 196 (rowUnit 195 forgetRow195) (splice 197 (rowUnit 196 forgetRow196) (rowUnit 197 forgetRow197)))) (splice 201 (splice 199 (rowUnit 198 forgetRow198) (splice 200 (rowUnit 199 forgetRow199) (rowUnit 200 forgetRow200))) (splice 202 (rowUnit 201 forgetRow201) (splice 203 (rowUnit 202 forgetRow202) (rowUnit 203 forgetRow203))))) (splice 210 (splice 207 (splice 205 (rowUnit 204 forgetRow204) (splice 206 (rowUnit 205 forgetRow205) (rowUnit 206 forgetRow206))) (splice 208 (rowUnit 207 forgetRow207) (splice 209 (rowUnit 208 forgetRow208) (rowUnit 209 forgetRow209)))) (splice 213 (splice 211 (rowUnit 210 forgetRow210) (splice 212 (rowUnit 211 forgetRow211) (rowUnit 212 forgetRow212))) (splice 214 (rowUnit 213 forgetRow213) (splice 215 (rowUnit 214 forgetRow214) (rowUnit 215 forgetRow215)))))) (splice 228 (splice 222 (splice 219 (splice 217 (rowUnit 216 forgetRow216) (splice 218 (rowUnit 217 forgetRow217) (rowUnit 218 forgetRow218))) (splice 220 (rowUnit 219 forgetRow219) (splice 221 (rowUnit 220 forgetRow220) (rowUnit 221 forgetRow221)))) (splice 225 (splice 223 (rowUnit 222 forgetRow222) (splice 224 (rowUnit 223 forgetRow223) (rowUnit 224 forgetRow224))) (splice 226 (rowUnit 225 forgetRow225) (splice 227 (rowUnit 226 forgetRow226) (rowUnit 227 forgetRow227))))) (splice 234 (splice 231 (splice 229 (rowUnit 228 forgetRow228) (splice 230 (rowUnit 229 forgetRow229) (rowUnit 230 forgetRow230))) (splice 232 (rowUnit 231 forgetRow231) (splice 233 (rowUnit 232 forgetRow232) (rowUnit 233 forgetRow233)))) (splice 237 (splice 235 (rowUnit 234 forgetRow234) (splice 236 (rowUnit 235 forgetRow235) (rowUnit 236 forgetRow236))) (splice 238 (rowUnit 237 forgetRow237) (splice 239 (rowUnit 238 forgetRow238) (rowUnit 239 forgetRow239)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
