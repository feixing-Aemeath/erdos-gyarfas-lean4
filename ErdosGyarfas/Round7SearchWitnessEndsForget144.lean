import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false
set_option maxRecDepth 4096

namespace ErdosGyarfas.Round7Search.Transfer.EndRules

private def forgetSlice144x0Data : List ForgetWitness := [.low,.cycle [0,1,6,9],.cycle [0,2,7,8],.cycle [0,1,6,9],.cycle [0,3,6,9],.cycle [0,1,6,3],.cycle [0,2,7,8],.cycle [0,1,6,3],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8]]
private theorem forgetSlice144x0 : Span (ForgetGoal 144) 0 16 :=
  checked (ok:=forgetOK 144) (start:=0) forgetSound forgetSlice144x0Data (by decide +kernel)

private def forgetSlice144x16Data : List ForgetWitness := [.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,5,9],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8],.cycle [0,4,8]]
private theorem forgetSlice144x16 : Span (ForgetGoal 144) 16 32 :=
  checked (ok:=forgetOK 144) (start:=16) forgetSound forgetSlice144x16Data (by decide +kernel)

private theorem forgetRow144 : ForgetRow 144 :=
  (splice 16 forgetSlice144x0 forgetSlice144x16)

private def forgetSlice145x0Data : List ForgetWitness := [.low,.cycle [0,1,6,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8,7],.cycle [0,1,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice145x0 : Span (ForgetGoal 145) 0 16 :=
  checked (ok:=forgetOK 145) (start:=0) forgetSound forgetSlice145x0Data (by decide +kernel)

private def forgetSlice145x16Data : List ForgetWitness := [.cycle [1,5,9,6],.cycle [0,1,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,4,8,7],.cycle [0,1,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [1,3,6],.cycle [1,3,6],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice145x16 : Span (ForgetGoal 145) 16 32 :=
  checked (ok:=forgetOK 145) (start:=16) forgetSound forgetSlice145x16Data (by decide +kernel)

private theorem forgetRow145 : ForgetRow 145 :=
  (splice 16 forgetSlice145x0 forgetSlice145x16)

private def forgetSlice146x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7],.low,.cycle [0,2,7,8],.cycle [1,2,7],.cycle [1,2,7],.low,.cycle [0,2,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8,7],.cycle [0,2,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice146x0 : Span (ForgetGoal 146) 0 16 :=
  checked (ok:=forgetOK 146) (start:=0) forgetSound forgetSlice146x0Data (by decide +kernel)

private def forgetSlice146x16Data : List ForgetWitness := [.low,.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7],.iso 12 [3,5,0,1,4,7,8,2,6,9],.cycle [0,2,5,9],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8,7],.cycle [0,2,4,8],.cycle [1,2,7],.cycle [1,2,7],.cycle [2,4,8,7],.cycle [0,2,4,8],.cycle [1,2,7],.cycle [1,2,7]]
private theorem forgetSlice146x16 : Span (ForgetGoal 146) 16 32 :=
  checked (ok:=forgetOK 146) (start:=16) forgetSound forgetSlice146x16Data (by decide +kernel)

private theorem forgetRow146 : ForgetRow 146 :=
  (splice 16 forgetSlice146x0 forgetSlice146x16)

private def forgetSlice147x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6],.low,.cycle [0,3,6,9],.cycle [1,3,6],.cycle [1,3,6],.low,.cycle [0,3,4,8],.cycle [1,3,6],.cycle [1,3,6],.iso 12 [2,4,0,1,5,6,9,3,7,8],.cycle [0,3,4,8],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice147x0 : Span (ForgetGoal 147) 0 16 :=
  checked (ok:=forgetOK 147) (start:=0) forgetSound forgetSlice147x0Data (by decide +kernel)

private def forgetSlice147x16Data : List ForgetWitness := [.low,.cycle [0,3,5,9],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9,6],.cycle [0,3,5,9],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9,6],.cycle [0,3,4,8],.cycle [1,3,6],.cycle [1,3,6],.cycle [3,5,9,6],.cycle [0,3,4,8],.cycle [1,3,6],.cycle [1,3,6]]
private theorem forgetSlice147x16 : Span (ForgetGoal 147) 16 32 :=
  checked (ok:=forgetOK 147) (start:=16) forgetSound forgetSlice147x16Data (by decide +kernel)

private theorem forgetRow147 : ForgetRow 147 :=
  (splice 16 forgetSlice147x0 forgetSlice147x16)

private def forgetSlice148x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,4,2,7],.cycle [0,4,8],.low,.cycle [0,4,8],.cycle [1,4,3,6],.cycle [0,4,8],.cycle [2,4,8,7],.cycle [0,4,8],.cycle [1,4,2,7],.cycle [0,4,8]]
private theorem forgetSlice148x0 : Span (ForgetGoal 148) 0 16 :=
  checked (ok:=forgetOK 148) (start:=0) forgetSound forgetSlice148x0Data (by decide +kernel)

private def forgetSlice148x16Data : List ForgetWitness := [.low,.cycle [0,4,8],.cycle [1,4,8,7],.cycle [0,4,8],.cycle [2,4,8,7],.cycle [0,4,8],.cycle [1,4,2,7],.cycle [0,4,8],.iso 12 [5,3,1,0,2,8,7,4,9,6],.cycle [0,4,8],.cycle [1,4,3,6],.cycle [0,4,8],.cycle [2,4,8,7],.cycle [0,4,8],.cycle [1,4,2,7],.cycle [0,4,8]]
private theorem forgetSlice148x16 : Span (ForgetGoal 148) 16 32 :=
  checked (ok:=forgetOK 148) (start:=16) forgetSound forgetSlice148x16Data (by decide +kernel)

private theorem forgetRow148 : ForgetRow 148 :=
  (splice 16 forgetSlice148x0 forgetSlice148x16)

private def forgetSlice149x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,2,7],.cycle [0,5,9],.low,.cycle [0,5,9],.cycle [1,5,3,6],.cycle [0,5,9],.cycle [3,5,9,6],.cycle [0,5,9],.cycle [1,5,2,7],.cycle [0,5,9]]
private theorem forgetSlice149x0 : Span (ForgetGoal 149) 0 16 :=
  checked (ok:=forgetOK 149) (start:=0) forgetSound forgetSlice149x0Data (by decide +kernel)

private def forgetSlice149x16Data : List ForgetWitness := [.low,.cycle [0,5,9],.cycle [1,5,9,6],.cycle [0,5,9],.iso 12 [4,2,1,0,3,9,6,5,8,7],.cycle [0,5,9],.cycle [1,5,2,7],.cycle [0,5,9],.cycle [3,5,9,6],.cycle [0,5,9],.cycle [1,5,3,6],.cycle [0,5,9],.cycle [3,5,9,6],.cycle [0,5,9],.cycle [1,5,2,7],.cycle [0,5,9]]
private theorem forgetSlice149x16 : Span (ForgetGoal 149) 16 32 :=
  checked (ok:=forgetOK 149) (start:=16) forgetSound forgetSlice149x16Data (by decide +kernel)

private theorem forgetRow149 : ForgetRow 149 :=
  (splice 16 forgetSlice149x0 forgetSlice149x16)

private def forgetSlice150x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [0,2,6,7],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,4,6,7],.cycle [0,1,7],.cycle [0,2,6,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7]]
private theorem forgetSlice150x0 : Span (ForgetGoal 150) 0 16 :=
  checked (ok:=forgetOK 150) (start:=0) forgetSound forgetSlice150x0Data (by decide +kernel)

private def forgetSlice150x16Data : List ForgetWitness := [.cycle [0,5,6,7],.cycle [0,1,7],.cycle [0,2,6,5],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,4,6,5],.cycle [0,1,7],.cycle [0,2,6,4],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7],.cycle [0,3,8],.cycle [0,1,7]]
private theorem forgetSlice150x16 : Span (ForgetGoal 150) 16 32 :=
  checked (ok:=forgetOK 150) (start:=16) forgetSound forgetSlice150x16Data (by decide +kernel)

private theorem forgetRow150 : ForgetRow 150 :=
  (splice 16 forgetSlice150x0 forgetSlice150x16)

private def forgetSlice151x0Data : List ForgetWitness := [.low,.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,3,8,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,4,6,7],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,3,8,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7]]
private theorem forgetSlice151x0 : Span (ForgetGoal 151) 0 16 :=
  checked (ok:=forgetOK 151) (start:=0) forgetSound forgetSlice151x0Data (by decide +kernel)

private def forgetSlice151x16Data : List ForgetWitness := [.cycle [1,5,6,7],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,3,8,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,4,6,5],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7],.cycle [1,3,8,9],.cycle [0,1,7],.cycle [1,2,9],.cycle [0,1,7]]
private theorem forgetSlice151x16 : Span (ForgetGoal 151) 16 32 :=
  checked (ok:=forgetOK 151) (start:=16) forgetSound forgetSlice151x16Data (by decide +kernel)

private theorem forgetRow151 : ForgetRow 151 :=
  (splice 16 forgetSlice151x0 forgetSlice151x16)

private def forgetSlice152x0Data : List ForgetWitness := [.low,.cycle [0,2,6,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,3,8,9],.cycle [0,2,3,8],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice152x0 : Span (ForgetGoal 152) 0 16 :=
  checked (ok:=forgetOK 152) (start:=0) forgetSound forgetSlice152x0Data (by decide +kernel)

private def forgetSlice152x16Data : List ForgetWitness := [.cycle [2,5,6],.cycle [2,5,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,5,6],.cycle [2,5,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,2,9],.cycle [1,2,9],.cycle [2,4,6],.cycle [2,4,6],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice152x16 : Span (ForgetGoal 152) 16 32 :=
  checked (ok:=forgetOK 152) (start:=16) forgetSound forgetSlice152x16Data (by decide +kernel)

private theorem forgetRow152 : ForgetRow 152 :=
  (splice 16 forgetSlice152x0 forgetSlice152x16)

private def forgetSlice153x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,2,9],.cycle [0,3,8],.low,.cycle [0,3,8],.cycle [1,3,8,9],.cycle [0,3,8],.cycle [2,3,4,6],.cycle [0,3,8],.cycle [1,3,2,9],.cycle [0,3,8]]
private theorem forgetSlice153x0 : Span (ForgetGoal 153) 0 16 :=
  checked (ok:=forgetOK 153) (start:=0) forgetSound forgetSlice153x0Data (by decide +kernel)

private def forgetSlice153x16Data : List ForgetWitness := [.low,.cycle [0,3,8],.cycle [1,3,8,9],.cycle [0,3,8],.cycle [2,3,5,6],.cycle [0,3,8],.cycle [1,3,2,9],.cycle [0,3,8],.cycle [3,4,6,5],.cycle [0,3,8],.cycle [1,3,8,9],.cycle [0,3,8],.cycle [2,3,4,6],.cycle [0,3,8],.cycle [1,3,2,9],.cycle [0,3,8]]
private theorem forgetSlice153x16 : Span (ForgetGoal 153) 16 32 :=
  checked (ok:=forgetOK 153) (start:=16) forgetSound forgetSlice153x16Data (by decide +kernel)

private theorem forgetRow153 : ForgetRow 153 :=
  (splice 16 forgetSlice153x0 forgetSlice153x16)

private def forgetSlice154x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,7],.low,.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.low,.cycle [0,4,3,8],.cycle [1,4,6,7],.cycle [0,4,1,7],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6]]
private theorem forgetSlice154x0 : Span (ForgetGoal 154) 0 16 :=
  checked (ok:=forgetOK 154) (start:=0) forgetSound forgetSlice154x0Data (by decide +kernel)

private def forgetSlice154x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6],.cycle [2,4,6]]
private theorem forgetSlice154x16 : Span (ForgetGoal 154) 16 32 :=
  checked (ok:=forgetOK 154) (start:=16) forgetSound forgetSlice154x16Data (by decide +kernel)

private theorem forgetRow154 : ForgetRow 154 :=
  (splice 16 forgetSlice154x0 forgetSlice154x16)

private def forgetSlice155x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,7],.low,.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.low,.cycle [0,5,3,8],.cycle [1,5,6,7],.cycle [0,5,1,7],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6]]
private theorem forgetSlice155x0 : Span (ForgetGoal 155) 0 16 :=
  checked (ok:=forgetOK 155) (start:=0) forgetSound forgetSlice155x0Data (by decide +kernel)

private def forgetSlice155x16Data : List ForgetWitness := [.low,.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [4,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6],.cycle [2,5,6]]
private theorem forgetSlice155x16 : Span (ForgetGoal 155) 16 32 :=
  checked (ok:=forgetOK 155) (start:=16) forgetSound forgetSlice155x16Data (by decide +kernel)

private theorem forgetRow155 : ForgetRow 155 :=
  (splice 16 forgetSlice155x0 forgetSlice155x16)

private def forgetSlice156x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,2,7,9,1,8,6,3],.low,.low,.low,.cycle [0,1,8,4],.low,.cycle [0,1,8,4],.cycle [0,2,7,9,1,8,6,3],.cycle [0,1,8,4]]
private theorem forgetSlice156x0 : Span (ForgetGoal 156) 0 16 :=
  checked (ok:=forgetOK 156) (start:=0) forgetSound forgetSlice156x0Data (by decide +kernel)

private def forgetSlice156x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,9,5],.low,.cycle [0,1,9,5],.cycle [0,2,7,6,8,1,9,5],.cycle [0,1,9,5],.low,.cycle [0,1,8,4],.cycle [0,2,7,6,8,1,9,5],.cycle [0,1,8,4],.cycle [0,3,6,7,9,1,8,4],.cycle [0,1,8,4],.cycle [0,2,7,6,8,1,9,5],.cycle [0,1,8,4]]
private theorem forgetSlice156x16 : Span (ForgetGoal 156) 16 32 :=
  checked (ok:=forgetOK 156) (start:=16) forgetSound forgetSlice156x16Data (by decide +kernel)

private theorem forgetRow156 : ForgetRow 156 :=
  (splice 16 forgetSlice156x0 forgetSlice156x16)

private def forgetSlice157x0Data : List ForgetWitness := [.low,.iso 16 [0,4,5,2,3,1,8,9,7,6],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,3,6,8],.cycle [1,3,6,8],.cycle [1,2,7,9],.cycle [1,2,7,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice157x0 : Span (ForgetGoal 157) 0 16 :=
  checked (ok:=forgetOK 157) (start:=0) forgetSound forgetSlice157x0Data (by decide +kernel)

private def forgetSlice157x16Data : List ForgetWitness := [.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice157x16 : Span (ForgetGoal 157) 16 32 :=
  checked (ok:=forgetOK 157) (start:=16) forgetSound forgetSlice157x16Data (by decide +kernel)

private theorem forgetRow157 : ForgetRow 157 :=
  (splice 16 forgetSlice157x0 forgetSlice157x16)

private def forgetSlice158x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,2,7,9],.low,.cycle [2,3,6,7],.cycle [1,2,7,9],.cycle [1,2,7,9],.low,.iso 13 [1,4,5,0,3,6,8,2,9,7],.cycle [1,2,4,8],.cycle [1,2,4,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,4,8],.cycle [1,2,4,8]]
private theorem forgetSlice158x0 : Span (ForgetGoal 158) 0 16 :=
  checked (ok:=forgetOK 158) (start:=0) forgetSound forgetSlice158x0Data (by decide +kernel)

private def forgetSlice158x16Data : List ForgetWitness := [.low,.cycle [2,5,9,7],.cycle [1,2,5,9],.cycle [1,2,5,9],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,5,9],.cycle [1,2,5,9],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,2,4,8],.cycle [1,2,4,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,2,4,8],.cycle [1,2,4,8]]
private theorem forgetSlice158x16 : Span (ForgetGoal 158) 16 32 :=
  checked (ok:=forgetOK 158) (start:=16) forgetSound forgetSlice158x16Data (by decide +kernel)

private theorem forgetRow158 : ForgetRow 158 :=
  (splice 16 forgetSlice158x0 forgetSlice158x16)

private def forgetSlice159x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,6,8],.low,.cycle [2,3,6,7],.cycle [1,3,6,8],.cycle [1,3,6,8],.low,.cycle [3,4,8,6],.cycle [1,3,4,8],.cycle [1,3,4,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,3,4,8],.cycle [1,3,4,8]]
private theorem forgetSlice159x0 : Span (ForgetGoal 159) 0 16 :=
  checked (ok:=forgetOK 159) (start:=0) forgetSound forgetSlice159x0Data (by decide +kernel)

private def forgetSlice159x16Data : List ForgetWitness := [.low,.iso 13 [1,5,4,0,2,7,9,3,8,6],.cycle [1,3,5,9],.cycle [1,3,5,9],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,3,5,9],.cycle [1,3,5,9],.cycle [3,4,8,6],.cycle [3,4,8,6],.cycle [1,3,4,8],.cycle [1,3,4,8],.cycle [2,3,6,7],.cycle [2,3,6,7],.cycle [1,3,4,8],.cycle [1,3,4,8]]
private theorem forgetSlice159x16 : Span (ForgetGoal 159) 16 32 :=
  checked (ok:=forgetOK 159) (start:=16) forgetSound forgetSlice159x16Data (by decide +kernel)

private theorem forgetRow159 : ForgetRow 159 :=
  (splice 16 forgetSlice159x0 forgetSlice159x16)

private def forgetSlice160x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,8],.low,.iso 15 [1,2,0,5,3,8,7,6,4,9],.cycle [1,4,8],.cycle [1,4,8],.low,.cycle [3,4,8,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [3,4,8,6],.cycle [3,4,8,6],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice160x0 : Span (ForgetGoal 160) 0 16 :=
  checked (ok:=forgetOK 160) (start:=0) forgetSound forgetSlice160x0Data (by decide +kernel)

private def forgetSlice160x16Data : List ForgetWitness := [.low,.iso 14 [5,1,0,2,3,7,8,6,4,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [1,8,6,7,2,4,5,9],.cycle [1,8,6,7,2,4,5,9],.cycle [1,4,8],.cycle [1,4,8],.cycle [3,4,8,6],.cycle [3,4,8,6],.cycle [1,4,8],.cycle [1,4,8],.cycle [3,4,8,6],.cycle [3,4,8,6],.cycle [1,4,8],.cycle [1,4,8]]
private theorem forgetSlice160x16 : Span (ForgetGoal 160) 16 32 :=
  checked (ok:=forgetOK 160) (start:=16) forgetSound forgetSlice160x16Data (by decide +kernel)

private theorem forgetRow160 : ForgetRow 160 :=
  (splice 16 forgetSlice160x0 forgetSlice160x16)

private def forgetSlice161x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,9],.low,.cycle [2,5,9,7],.cycle [1,5,9],.cycle [1,5,9],.low,.iso 15 [1,3,0,4,2,9,6,7,5,8],.cycle [1,5,9],.cycle [1,5,9],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,5,9],.cycle [1,5,9]]
private theorem forgetSlice161x0 : Span (ForgetGoal 161) 0 16 :=
  checked (ok:=forgetOK 161) (start:=0) forgetSound forgetSlice161x0Data (by decide +kernel)

private def forgetSlice161x16Data : List ForgetWitness := [.low,.iso 14 [4,1,0,3,2,6,9,7,5,8],.cycle [1,5,9],.cycle [1,5,9],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,8,4,5,3,6,7,9],.cycle [1,8,4,5,3,6,7,9],.cycle [1,5,9],.cycle [1,5,9],.cycle [2,5,9,7],.cycle [2,5,9,7],.cycle [1,5,9],.cycle [1,5,9]]
private theorem forgetSlice161x16 : Span (ForgetGoal 161) 16 32 :=
  checked (ok:=forgetOK 161) (start:=16) forgetSound forgetSlice161x16Data (by decide +kernel)

private theorem forgetRow161 : ForgetRow 161 :=
  (splice 16 forgetSlice161x0 forgetSlice161x16)

private def forgetSlice162x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,9,5,10,2,8,6],.cycle [0,1,8,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,7,6],.cycle [0,1,8,6],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,7,6],.cycle [0,1,8,6],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice162x0 : Span (ForgetGoal 162) 0 16 :=
  checked (ok:=forgetOK 162) (start:=0) forgetSound forgetSlice162x0Data (by decide +kernel)

private def forgetSlice162x16Data : List ForgetWitness := [.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice162x16 : Span (ForgetGoal 162) 16 32 :=
  checked (ok:=forgetOK 162) (start:=16) forgetSound forgetSlice162x16Data (by decide +kernel)

private theorem forgetRow162 : ForgetRow 162 :=
  (splice 16 forgetSlice162x0 forgetSlice162x16)

private def forgetSlice163x0Data : List ForgetWitness := [.low,.cycle [0,1,8,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [0,6,7,4,1,8,2,10],.cycle [0,1,8,6],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice163x0 : Span (ForgetGoal 163) 0 16 :=
  checked (ok:=forgetOK 163) (start:=0) forgetSound forgetSlice163x0Data (by decide +kernel)

private def forgetSlice163x16Data : List ForgetWitness := [.cycle [1,5,9],.cycle [1,5,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,5,9],.cycle [1,5,9],.cycle [1,2,8],.cycle [1,2,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,2,8],.cycle [1,2,8]]
private theorem forgetSlice163x16 : Span (ForgetGoal 163) 16 32 :=
  checked (ok:=forgetOK 163) (start:=16) forgetSound forgetSlice163x16Data (by decide +kernel)

private theorem forgetRow163 : ForgetRow 163 :=
  (splice 16 forgetSlice163x0 forgetSlice163x16)

private def forgetSlice164x0Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [0,6,7,5,9,3,2,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [0,6,8,2,4,7,5,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [0,6,7,5,9,3,2,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10]]
private theorem forgetSlice164x0 : Span (ForgetGoal 164) 0 16 :=
  checked (ok:=forgetOK 164) (start:=0) forgetSound forgetSlice164x0Data (by decide +kernel)

private def forgetSlice164x16Data : List ForgetWitness := [.cycle [2,5,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [1,2,8],.cycle [0,2,10]]
private theorem forgetSlice164x16 : Span (ForgetGoal 164) 16 32 :=
  checked (ok:=forgetOK 164) (start:=16) forgetSound forgetSlice164x16Data (by decide +kernel)

private theorem forgetRow164 : ForgetRow 164 :=
  (splice 16 forgetSlice164x0 forgetSlice164x16)

private def forgetSlice165x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,9],.low,.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9],.low,.cycle [0,3,4,7,6,8,2,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [0,6,7,4,3,9,5,10],.cycle [0,3,2,10],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice165x0 : Span (ForgetGoal 165) 0 16 :=
  checked (ok:=forgetOK 165) (start:=0) forgetSound forgetSlice165x0Data (by decide +kernel)

private def forgetSlice165x16Data : List ForgetWitness := [.low,.cycle [3,5,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,5,9],.cycle [3,5,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice165x16 : Span (ForgetGoal 165) 16 32 :=
  checked (ok:=forgetOK 165) (start:=16) forgetSound forgetSlice165x16Data (by decide +kernel)

private theorem forgetRow165 : ForgetRow 165 :=
  (splice 16 forgetSlice165x0 forgetSlice165x16)

private def forgetSlice166x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,7,6],.low,.cycle [0,4,2,10],.cycle [1,4,2,8],.cycle [0,4,2,10],.low,.cycle [0,4,7,6],.cycle [1,4,3,9],.cycle [0,4,7,6],.cycle [0,6,7,4,3,9,5,10],.cycle [0,4,2,10],.cycle [1,4,2,8],.cycle [0,4,2,10]]
private theorem forgetSlice166x0 : Span (ForgetGoal 166) 0 16 :=
  checked (ok:=forgetOK 166) (start:=0) forgetSound forgetSlice166x0Data (by decide +kernel)

private def forgetSlice166x16Data : List ForgetWitness := [.low,.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7],.cycle [4,5,7]]
private theorem forgetSlice166x16 : Span (ForgetGoal 166) 16 32 :=
  checked (ok:=forgetOK 166) (start:=16) forgetSound forgetSlice166x16Data (by decide +kernel)

private theorem forgetRow166 : ForgetRow 166 :=
  (splice 16 forgetSlice166x0 forgetSlice166x16)

private def forgetSlice167x0Data : List ForgetWitness := [.iso 17 [1,2,0,3,4,6,7,10,8,9,5],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [3,5,9],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10]]
private theorem forgetSlice167x0 : Span (ForgetGoal 167) 0 16 :=
  checked (ok:=forgetOK 167) (start:=0) forgetSound forgetSlice167x0Data (by decide +kernel)

private def forgetSlice167x16Data : List ForgetWitness := [.cycle [4,5,7],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [3,5,9],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [1,5,9],.cycle [0,5,10]]
private theorem forgetSlice167x16 : Span (ForgetGoal 167) 16 32 :=
  checked (ok:=forgetOK 167) (start:=16) forgetSound forgetSlice167x16Data (by decide +kernel)

private theorem forgetRow167 : ForgetRow 167 :=
  (splice 16 forgetSlice167x0 forgetSlice167x16)

private def forgetSlice168x0Data : List ForgetWitness := [.low,.cycle [0,1,8,7],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,7],.cycle [0,1,8,3],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,10],.cycle [0,4,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,10],.cycle [0,4,10],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice168x0 : Span (ForgetGoal 168) 0 16 :=
  checked (ok:=forgetOK 168) (start:=0) forgetSound forgetSlice168x0Data (by decide +kernel)

private def forgetSlice168x16Data : List ForgetWitness := [.cycle [0,5,6,7],.cycle [0,1,8,7],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,7],.cycle [0,1,8,3],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,10],.cycle [0,4,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,10],.cycle [0,4,10],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice168x16 : Span (ForgetGoal 168) 16 32 :=
  checked (ok:=forgetOK 168) (start:=16) forgetSound forgetSlice168x16Data (by decide +kernel)

private theorem forgetRow168 : ForgetRow 168 :=
  (splice 16 forgetSlice168x0 forgetSlice168x16)

private def forgetSlice169x0Data : List ForgetWitness := [.low,.cycle [0,1,8,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8],.cycle [1,3,8],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,4,10,2,9,6,7,8],.cycle [0,1,4,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8],.cycle [1,3,8],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice169x0 : Span (ForgetGoal 169) 0 16 :=
  checked (ok:=forgetOK 169) (start:=0) forgetSound forgetSlice169x0Data (by decide +kernel)

private def forgetSlice169x16Data : List ForgetWitness := [.cycle [1,5,6,9],.cycle [0,1,8,7],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8],.cycle [1,3,8],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,5,6,9],.cycle [0,1,4,10],.cycle [1,2,9],.cycle [1,2,9],.cycle [1,3,8],.cycle [1,3,8],.cycle [1,2,9],.cycle [1,2,9]]
private theorem forgetSlice169x16 : Span (ForgetGoal 169) 16 32 :=
  checked (ok:=forgetOK 169) (start:=16) forgetSound forgetSlice169x16Data (by decide +kernel)

private theorem forgetRow169 : ForgetRow 169 :=
  (splice 16 forgetSlice169x0 forgetSlice169x16)

private def forgetSlice170x0Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.iso 18 [0,1,3,4,5,9,7,2,6,10,8],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.cycle [2,4,10],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.cycle [2,4,10],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10]]
private theorem forgetSlice170x0 : Span (ForgetGoal 170) 0 16 :=
  checked (ok:=forgetOK 170) (start:=0) forgetSound forgetSlice170x0Data (by decide +kernel)

private def forgetSlice170x16Data : List ForgetWitness := [.cycle [2,5,6,9],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.cycle [2,5,6,9],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.cycle [2,4,10],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10],.cycle [2,4,10],.cycle [0,2,10],.cycle [1,2,9],.cycle [0,2,10]]
private theorem forgetSlice170x16 : Span (ForgetGoal 170) 16 32 :=
  checked (ok:=forgetOK 170) (start:=16) forgetSound forgetSlice170x16Data (by decide +kernel)

private theorem forgetRow170 : ForgetRow 170 :=
  (splice 16 forgetSlice170x0 forgetSlice170x16)

private def forgetSlice171x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,8],.low,.cycle [0,3,2,10],.cycle [1,3,8],.cycle [1,3,8],.low,.cycle [0,3,4,10],.cycle [1,3,8],.cycle [1,3,8],.cycle [2,3,4,10],.cycle [0,3,2,10],.cycle [1,3,8],.cycle [1,3,8]]
private theorem forgetSlice171x0 : Span (ForgetGoal 171) 0 16 :=
  checked (ok:=forgetOK 171) (start:=0) forgetSound forgetSlice171x0Data (by decide +kernel)

private def forgetSlice171x16Data : List ForgetWitness := [.low,.cycle [0,3,8,7],.cycle [1,3,8],.cycle [1,3,8],.cycle [1,8,7,6,5,3,2,9],.cycle [0,3,2,10],.cycle [1,3,8],.cycle [1,3,8],.cycle [2,9,6,7,8,3,4,10],.cycle [0,3,4,10],.cycle [1,3,8],.cycle [1,3,8],.cycle [2,3,4,10],.cycle [0,3,2,10],.cycle [1,3,8],.cycle [1,3,8]]
private theorem forgetSlice171x16 : Span (ForgetGoal 171) 16 32 :=
  checked (ok:=forgetOK 171) (start:=16) forgetSound forgetSlice171x16Data (by decide +kernel)

private theorem forgetRow171 : ForgetRow 171 :=
  (splice 16 forgetSlice171x0 forgetSlice171x16)

private def forgetSlice172x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,10],.low,.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10],.low,.cycle [0,4,10],.cycle [1,4,3,8],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10]]
private theorem forgetSlice172x0 : Span (ForgetGoal 172) 0 16 :=
  checked (ok:=forgetOK 172) (start:=0) forgetSound forgetSlice172x0Data (by decide +kernel)

private def forgetSlice172x16Data : List ForgetWitness := [.low,.cycle [0,4,10],.cycle [1,4,10,2,9,6,7,8],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10],.cycle [2,9,6,7,8,3,4,10],.cycle [0,4,10],.cycle [1,4,3,8],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10],.cycle [2,4,10],.cycle [0,4,10]]
private theorem forgetSlice172x16 : Span (ForgetGoal 172) 16 32 :=
  checked (ok:=forgetOK 172) (start:=16) forgetSound forgetSlice172x16Data (by decide +kernel)

private theorem forgetRow172 : ForgetRow 172 :=
  (splice 16 forgetSlice172x0 forgetSlice172x16)

private def forgetSlice173x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,6,7],.low,.cycle [0,5,2,10],.cycle [1,5,2,9],.cycle [0,5,2,10],.low,.cycle [0,5,6,7],.cycle [1,5,3,8],.cycle [0,5,6,7],.cycle [2,5,6,9],.cycle [0,5,2,10],.cycle [1,5,2,9],.cycle [0,5,2,10]]
private theorem forgetSlice173x0 : Span (ForgetGoal 173) 0 16 :=
  checked (ok:=forgetOK 173) (start:=0) forgetSound forgetSlice173x0Data (by decide +kernel)

private def forgetSlice173x16Data : List ForgetWitness := [.low,.cycle [0,5,4,10],.cycle [1,5,6,9],.cycle [0,5,4,10],.cycle [2,5,4,10],.cycle [0,5,2,10],.cycle [1,5,2,9],.cycle [0,5,2,10],.cycle [1,8,3,5,4,10,2,9],.cycle [0,5,4,10],.cycle [1,5,3,8],.cycle [0,5,4,10],.cycle [2,5,4,10],.cycle [0,5,2,10],.cycle [1,5,2,9],.cycle [0,5,2,10]]
private theorem forgetSlice173x16 : Span (ForgetGoal 173) 16 32 :=
  checked (ok:=forgetOK 173) (start:=16) forgetSound forgetSlice173x16Data (by decide +kernel)

private theorem forgetRow173 : ForgetRow 173 :=
  (splice 16 forgetSlice173x0 forgetSlice173x16)

private def forgetSlice174x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,3,10,1,8,7,6,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,6,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,6,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8]]
private theorem forgetSlice174x0 : Span (ForgetGoal 174) 0 16 :=
  checked (ok:=forgetOK 174) (start:=0) forgetSound forgetSlice174x0Data (by decide +kernel)

private def forgetSlice174x16Data : List ForgetWitness := [.cycle [0,5,7,8],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,5,7,8],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,6,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8],.cycle [0,4,6,9],.cycle [0,1,8],.cycle [0,2,9],.cycle [0,1,8]]
private theorem forgetSlice174x16 : Span (ForgetGoal 174) 16 32 :=
  checked (ok:=forgetOK 174) (start:=16) forgetSound forgetSlice174x16Data (by decide +kernel)

private theorem forgetRow174 : ForgetRow 174 :=
  (splice 16 forgetSlice174x0 forgetSlice174x16)

private def forgetSlice175x0Data : List ForgetWitness := [.low,.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,3,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.iso 19 [4,2,0,3,5,8,1,6,7,10,9],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,3,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8]]
private theorem forgetSlice175x0 : Span (ForgetGoal 175) 0 16 :=
  checked (ok:=forgetOK 175) (start:=0) forgetSound forgetSlice175x0Data (by decide +kernel)

private def forgetSlice175x16Data : List ForgetWitness := [.cycle [1,5,7,8],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,3,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,5,7,8],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8],.cycle [1,3,10],.cycle [0,1,8],.cycle [1,2,10],.cycle [0,1,8]]
private theorem forgetSlice175x16 : Span (ForgetGoal 175) 16 32 :=
  checked (ok:=forgetOK 175) (start:=16) forgetSound forgetSlice175x16Data (by decide +kernel)

private theorem forgetRow175 : ForgetRow 175 :=
  (splice 16 forgetSlice175x0 forgetSlice175x16)

private def forgetSlice176x0Data : List ForgetWitness := [.low,.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,3,10],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,4,6,9],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,3,10],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9]]
private theorem forgetSlice176x0 : Span (ForgetGoal 176) 0 16 :=
  checked (ok:=forgetOK 176) (start:=0) forgetSound forgetSlice176x0Data (by decide +kernel)

private def forgetSlice176x16Data : List ForgetWitness := [.iso 19 [5,1,0,3,4,9,2,7,6,10,8],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,3,10],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,4,6,9],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9],.cycle [2,3,10],.cycle [0,2,9],.cycle [1,2,10],.cycle [0,2,9]]
private theorem forgetSlice176x16 : Span (ForgetGoal 176) 16 32 :=
  checked (ok:=forgetOK 176) (start:=16) forgetSound forgetSlice176x16Data (by decide +kernel)

private theorem forgetRow176 : ForgetRow 176 :=
  (splice 16 forgetSlice176x0 forgetSlice176x16)

private def forgetSlice177x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,3,10],.low,.cycle [2,3,10],.cycle [1,3,10],.cycle [1,3,10],.low,.cycle [0,3,10,1,8,7,6,9],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice177x0 : Span (ForgetGoal 177) 0 16 :=
  checked (ok:=forgetOK 177) (start:=0) forgetSound forgetSlice177x0Data (by decide +kernel)

private def forgetSlice177x16Data : List ForgetWitness := [.low,.cycle [0,3,10,1,8,7,6,9],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [1,3,10],.cycle [1,3,10],.cycle [0,8,1,10,3,4,6,9],.cycle [0,3,10,1,8,7,6,9],.cycle [1,3,10],.cycle [1,3,10],.cycle [2,3,10],.cycle [2,3,10],.cycle [1,3,10],.cycle [1,3,10]]
private theorem forgetSlice177x16 : Span (ForgetGoal 177) 16 32 :=
  checked (ok:=forgetOK 177) (start:=16) forgetSound forgetSlice177x16Data (by decide +kernel)

private theorem forgetRow177 : ForgetRow 177 :=
  (splice 16 forgetSlice177x0 forgetSlice177x16)

private def forgetSlice178x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,4,1,8],.low,.cycle [0,4,2,9],.cycle [1,4,2,10],.cycle [0,4,1,8],.low,.cycle [0,4,6,9],.cycle [1,4,3,10],.cycle [0,4,1,8],.cycle [2,4,3,10],.cycle [0,4,2,9],.cycle [1,4,2,10],.cycle [0,4,1,8]]
private theorem forgetSlice178x0 : Span (ForgetGoal 178) 0 16 :=
  checked (ok:=forgetOK 178) (start:=0) forgetSound forgetSlice178x0Data (by decide +kernel)

private def forgetSlice178x16Data : List ForgetWitness := [.low,.cycle [0,4,6,9],.cycle [4,5,7,6],.cycle [0,4,1,8],.cycle [2,4,6,9],.cycle [0,4,2,9],.cycle [1,4,2,10],.cycle [0,4,1,8],.cycle [4,5,7,6],.cycle [0,4,6,9],.cycle [1,4,3,10],.cycle [0,4,1,8],.cycle [2,4,3,10],.cycle [0,4,2,9],.cycle [1,4,2,10],.cycle [0,4,1,8]]
private theorem forgetSlice178x16 : Span (ForgetGoal 178) 16 32 :=
  checked (ok:=forgetOK 178) (start:=16) forgetSound forgetSlice178x16Data (by decide +kernel)

private theorem forgetRow178 : ForgetRow 178 :=
  (splice 16 forgetSlice178x0 forgetSlice178x16)

private def forgetSlice179x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,5,1,8],.low,.cycle [0,5,2,9],.cycle [1,5,2,10],.cycle [0,5,1,8],.low,.cycle [0,5,7,8],.cycle [1,5,3,10],.cycle [0,5,1,8],.cycle [2,5,3,10],.cycle [0,5,2,9],.cycle [1,5,2,10],.cycle [0,5,1,8]]
private theorem forgetSlice179x0 : Span (ForgetGoal 179) 0 16 :=
  checked (ok:=forgetOK 179) (start:=0) forgetSound forgetSlice179x0Data (by decide +kernel)

private def forgetSlice179x16Data : List ForgetWitness := [.low,.cycle [0,5,7,8],.cycle [1,5,7,8],.cycle [0,5,1,8],.cycle [4,5,7,6],.cycle [0,5,2,9],.cycle [1,5,2,10],.cycle [0,5,1,8],.cycle [4,5,7,6],.cycle [0,5,7,8],.cycle [1,5,3,10],.cycle [0,5,1,8],.cycle [2,5,3,10],.cycle [0,5,2,9],.cycle [1,5,2,10],.cycle [0,5,1,8]]
private theorem forgetSlice179x16 : Span (ForgetGoal 179) 16 32 :=
  checked (ok:=forgetOK 179) (start:=16) forgetSound forgetSlice179x16Data (by decide +kernel)

private theorem forgetRow179 : ForgetRow 179 :=
  (splice 16 forgetSlice179x0 forgetSlice179x16)

private def forgetSlice180x0Data : List ForgetWitness := [.low,.cycle [0,1,6,7],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,7],.cycle [0,1,6,7],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,4,9,6,7,8,5,10],.cycle [0,1,6,7],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,3,8,7],.cycle [0,1,6,7],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice180x0 : Span (ForgetGoal 180) 0 16 :=
  checked (ok:=forgetOK 180) (start:=0) forgetSound forgetSlice180x0Data (by decide +kernel)

private def forgetSlice180x16Data : List ForgetWitness := [.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10],.cycle [0,5,10],.cycle [0,5,10],.cycle [0,2,10],.cycle [0,2,10]]
private theorem forgetSlice180x16 : Span (ForgetGoal 180) 16 32 :=
  checked (ok:=forgetOK 180) (start:=16) forgetSound forgetSlice180x16Data (by decide +kernel)

private theorem forgetRow180 : ForgetRow 180 :=
  (splice 16 forgetSlice180x0 forgetSlice180x16)

private def forgetSlice181x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,1,2,10],.low,.cycle [0,1,6,7],.cycle [0,7,6,1,3,8,5,10],.cycle [0,1,2,10],.low,.cycle [0,1,6,7],.cycle [1,4,9,6],.cycle [0,1,2,10],.cycle [1,4,9,6],.cycle [0,1,6,7],.cycle [1,4,9,6],.cycle [0,1,2,10]]
private theorem forgetSlice181x0 : Span (ForgetGoal 181) 0 16 :=
  checked (ok:=forgetOK 181) (start:=0) forgetSound forgetSlice181x0Data (by decide +kernel)

private def forgetSlice181x16Data : List ForgetWitness := [.low,.cycle [0,1,5,10],.cycle [1,2,10,5],.cycle [0,1,2,10],.cycle [1,3,8,5],.cycle [0,1,5,10],.cycle [1,2,10,5],.cycle [0,1,2,10],.cycle [1,4,9,5],.cycle [0,1,5,10],.cycle [1,2,10,5],.cycle [0,1,2,10],.cycle [1,3,8,5],.cycle [0,1,5,10],.cycle [1,2,10,5],.cycle [0,1,2,10]]
private theorem forgetSlice181x16 : Span (ForgetGoal 181) 16 32 :=
  checked (ok:=forgetOK 181) (start:=16) forgetSound forgetSlice181x16Data (by decide +kernel)

private theorem forgetRow181 : ForgetRow 181 :=
  (splice 16 forgetSlice181x0 forgetSlice181x16)

private def forgetSlice182x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,10],.low,.cycle [0,2,10],.cycle [2,3,8,7,6,9,5,10],.cycle [0,2,10],.low,.cycle [0,2,10],.cycle [0,7,8,5,9,4,2,10],.cycle [0,2,10],.cycle [0,7,8,5,9,4,2,10],.cycle [0,2,10],.cycle [0,7,8,5,9,4,2,10],.cycle [0,2,10]]
private theorem forgetSlice182x0 : Span (ForgetGoal 182) 0 16 :=
  checked (ok:=forgetOK 182) (start:=0) forgetSound forgetSlice182x0Data (by decide +kernel)

private def forgetSlice182x16Data : List ForgetWitness := [.low,.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10],.cycle [2,5,10],.cycle [0,2,10]]
private theorem forgetSlice182x16 : Span (ForgetGoal 182) 16 32 :=
  checked (ok:=forgetOK 182) (start:=16) forgetSound forgetSlice182x16Data (by decide +kernel)

private theorem forgetRow182 : ForgetRow 182 :=
  (splice 16 forgetSlice182x0 forgetSlice182x16)

private def forgetSlice183x0Data : List ForgetWitness := [.low,.low,.low,.cycle [0,3,8,7],.low,.cycle [0,3,2,10],.cycle [0,7,6,1,3,8,5,10],.cycle [0,3,2,10],.low,.cycle [0,3,8,7],.cycle [0,7,6,1,3,8,5,10],.cycle [0,3,8,7],.cycle [0,7,6,9,4,3,2,10],.cycle [0,3,2,10],.cycle [0,7,6,1,3,8,5,10],.cycle [0,3,2,10]]
private theorem forgetSlice183x0 : Span (ForgetGoal 183) 0 16 :=
  checked (ok:=forgetOK 183) (start:=0) forgetSound forgetSlice183x0Data (by decide +kernel)

private def forgetSlice183x16Data : List ForgetWitness := [.low,.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8],.cycle [3,5,8]]
private theorem forgetSlice183x16 : Span (ForgetGoal 183) 16 32 :=
  checked (ok:=forgetOK 183) (start:=16) forgetSound forgetSlice183x16Data (by decide +kernel)

private theorem forgetRow183 : ForgetRow 183 :=
  (splice 16 forgetSlice183x0 forgetSlice183x16)

private def forgetSlice184x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,4,9,6],.low,.cycle [0,4,2,10],.cycle [1,4,9,6],.cycle [0,4,2,10],.low,.cycle [0,4,3,8,5,9,6,7],.cycle [1,4,9,6],.cycle [1,4,9,6],.cycle [0,7,8,3,4,9,5,10],.cycle [0,4,2,10],.cycle [1,4,9,6],.cycle [0,4,2,10]]
private theorem forgetSlice184x0 : Span (ForgetGoal 184) 0 16 :=
  checked (ok:=forgetOK 184) (start:=0) forgetSound forgetSlice184x0Data (by decide +kernel)

private def forgetSlice184x16Data : List ForgetWitness := [.low,.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9],.cycle [4,5,9]]
private theorem forgetSlice184x16 : Span (ForgetGoal 184) 16 32 :=
  checked (ok:=forgetOK 184) (start:=16) forgetSound forgetSlice184x16Data (by decide +kernel)

private theorem forgetRow184 : ForgetRow 184 :=
  (splice 16 forgetSlice184x0 forgetSlice184x16)

private def forgetSlice185x0Data : List ForgetWitness := [.iso 20 [0,2,1,3,4,7,8,9,6,10,5],.cycle [0,5,10],.cycle [1,5,9,6],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [3,5,8],.cycle [0,5,10],.cycle [3,5,8],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10]]
private theorem forgetSlice185x0 : Span (ForgetGoal 185) 0 16 :=
  checked (ok:=forgetOK 185) (start:=0) forgetSound forgetSlice185x0Data (by decide +kernel)

private def forgetSlice185x16Data : List ForgetWitness := [.cycle [4,5,9],.cycle [0,5,10],.cycle [4,5,9],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [3,5,8],.cycle [0,5,10],.cycle [3,5,8],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10],.cycle [2,5,10],.cycle [0,5,10]]
private theorem forgetSlice185x16 : Span (ForgetGoal 185) 16 32 :=
  checked (ok:=forgetOK 185) (start:=16) forgetSound forgetSlice185x16Data (by decide +kernel)

private theorem forgetRow185 : ForgetRow 185 :=
  (splice 16 forgetSlice185x0 forgetSlice185x16)

private def forgetSlice186x0Data : List ForgetWitness := [.low,.low,.low,.low,.low,.low,.low,.cycle [0,1,9,3],.low,.low,.low,.cycle [0,2,10,4],.low,.cycle [0,1,9,3],.cycle [0,2,10,4],.cycle [0,1,9,3]]
private theorem forgetSlice186x0 : Span (ForgetGoal 186) 0 16 :=
  checked (ok:=forgetOK 186) (start:=0) forgetSound forgetSlice186x0Data (by decide +kernel)

private def forgetSlice186x16Data : List ForgetWitness := [.low,.low,.low,.cycle [0,2,8,5],.low,.cycle [0,1,9,3],.cycle [0,2,8,5],.cycle [0,1,9,3],.low,.cycle [0,1,6,7,3,9,10,4],.cycle [0,2,8,5],.cycle [0,2,8,5],.cycle [0,3,7,4],.cycle [0,1,9,3],.cycle [0,2,8,5],.cycle [0,1,9,3]]
private theorem forgetSlice186x16 : Span (ForgetGoal 186) 16 32 :=
  checked (ok:=forgetOK 186) (start:=16) forgetSound forgetSlice186x16Data (by decide +kernel)

private theorem forgetRow186 : ForgetRow 186 :=
  (splice 16 forgetSlice186x0 forgetSlice186x16)

private def forgetSlice187x0Data : List ForgetWitness := [.low,.iso 17 [2,4,3,5,0,9,1,7,10,8,6],.cycle [1,2,8,6],.cycle [1,2,8,6],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,8,6],.cycle [1,2,8,6],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice187x0 : Span (ForgetGoal 187) 0 16 :=
  checked (ok:=forgetOK 187) (start:=0) forgetSound forgetSlice187x0Data (by decide +kernel)

private def forgetSlice187x16Data : List ForgetWitness := [.cycle [1,5,8,6],.cycle [1,5,8,6],.cycle [1,2,8,5],.cycle [1,2,8,5],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [1,2,8,5],.cycle [1,2,8,5],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice187x16 : Span (ForgetGoal 187) 16 32 :=
  checked (ok:=forgetOK 187) (start:=16) forgetSound forgetSlice187x16Data (by decide +kernel)

private theorem forgetRow187 : ForgetRow 187 :=
  (splice 16 forgetSlice187x0 forgetSlice187x16)

private def forgetSlice188x0Data : List ForgetWitness := [.low,.iso 21 [3,4,1,0,5,10,6,8,2,7,9],.cycle [1,2,8,6],.cycle [1,2,8,6],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [1,2,3,9],.cycle [1,2,3,9],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice188x0 : Span (ForgetGoal 188) 0 16 :=
  checked (ok:=forgetOK 188) (start:=0) forgetSound forgetSlice188x0Data (by decide +kernel)

private def forgetSlice188x16Data : List ForgetWitness := [.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice188x16 : Span (ForgetGoal 188) 16 32 :=
  checked (ok:=forgetOK 188) (start:=16) forgetSound forgetSlice188x16Data (by decide +kernel)

private theorem forgetRow188 : ForgetRow 188 :=
  (splice 16 forgetSlice188x0 forgetSlice188x16)

private def forgetSlice189x0Data : List ForgetWitness := [.low,.iso 19 [1,2,4,5,0,7,6,9,3,8,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,9,10],.cycle [2,3,9,10],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,7],.cycle [3,4,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,7],.cycle [3,4,7],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice189x0 : Span (ForgetGoal 189) 0 16 :=
  checked (ok:=forgetOK 189) (start:=0) forgetSound forgetSlice189x0Data (by decide +kernel)

private def forgetSlice189x16Data : List ForgetWitness := [.cycle [3,5,8,6,7,4,10,9],.cycle [3,5,8,6,7,4,10,9],.cycle [1,3,9],.cycle [1,3,9],.cycle [2,3,5,8],.cycle [2,3,5,8],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,7],.cycle [3,4,7],.cycle [1,3,9],.cycle [1,3,9],.cycle [3,4,7],.cycle [3,4,7],.cycle [1,3,9],.cycle [1,3,9]]
private theorem forgetSlice189x16 : Span (ForgetGoal 189) 16 32 :=
  checked (ok:=forgetOK 189) (start:=16) forgetSound forgetSlice189x16Data (by decide +kernel)

private theorem forgetRow189 : ForgetRow 189 :=
  (splice 16 forgetSlice189x0 forgetSlice189x16)

private def forgetSlice190x0Data : List ForgetWitness := [.low,.iso 18 [2,3,1,5,0,7,10,6,4,8,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice190x0 : Span (ForgetGoal 190) 0 16 :=
  checked (ok:=forgetOK 190) (start:=0) forgetSound forgetSlice190x0Data (by decide +kernel)

private def forgetSlice190x16Data : List ForgetWitness := [.cycle [1,6,8,5,4,7,3,9],.cycle [1,6,8,5,4,7,3,9],.cycle [1,4,7,6],.cycle [1,4,7,6],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [3,4,7],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10],.cycle [2,4,10]]
private theorem forgetSlice190x16 : Span (ForgetGoal 190) 16 32 :=
  checked (ok:=forgetOK 190) (start:=16) forgetSound forgetSlice190x16Data (by decide +kernel)

private theorem forgetRow190 : ForgetRow 190 :=
  (splice 16 forgetSlice190x0 forgetSlice190x16)

private def forgetSlice191x0Data : List ForgetWitness := [.low,.low,.low,.cycle [1,5,8,6],.low,.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.low,.cycle [3,5,8,6,7,4,10,9],.cycle [1,5,3,9],.cycle [1,5,3,9],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8]]
private theorem forgetSlice191x0 : Span (ForgetGoal 191) 0 16 :=
  checked (ok:=forgetOK 191) (start:=0) forgetSound forgetSlice191x0Data (by decide +kernel)

private def forgetSlice191x16Data : List ForgetWitness := [.low,.cycle [1,6,8,5,4,7,3,9],.cycle [1,5,8,6],.cycle [1,5,8,6],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [3,5,4,7],.cycle [3,5,4,7],.cycle [1,5,3,9],.cycle [1,5,3,9],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8],.cycle [2,5,8]]
private theorem forgetSlice191x16 : Span (ForgetGoal 191) 16 32 :=
  checked (ok:=forgetOK 191) (start:=16) forgetSound forgetSlice191x16Data (by decide +kernel)

private theorem forgetRow191 : ForgetRow 191 :=
  (splice 16 forgetSlice191x0 forgetSlice191x16)

theorem forgetGroup144 : Span ForgetRow 144 192 :=
  (splice 168 (splice 156 (splice 150 (splice 147 (splice 145 (rowUnit 144 forgetRow144) (splice 146 (rowUnit 145 forgetRow145) (rowUnit 146 forgetRow146))) (splice 148 (rowUnit 147 forgetRow147) (splice 149 (rowUnit 148 forgetRow148) (rowUnit 149 forgetRow149)))) (splice 153 (splice 151 (rowUnit 150 forgetRow150) (splice 152 (rowUnit 151 forgetRow151) (rowUnit 152 forgetRow152))) (splice 154 (rowUnit 153 forgetRow153) (splice 155 (rowUnit 154 forgetRow154) (rowUnit 155 forgetRow155))))) (splice 162 (splice 159 (splice 157 (rowUnit 156 forgetRow156) (splice 158 (rowUnit 157 forgetRow157) (rowUnit 158 forgetRow158))) (splice 160 (rowUnit 159 forgetRow159) (splice 161 (rowUnit 160 forgetRow160) (rowUnit 161 forgetRow161)))) (splice 165 (splice 163 (rowUnit 162 forgetRow162) (splice 164 (rowUnit 163 forgetRow163) (rowUnit 164 forgetRow164))) (splice 166 (rowUnit 165 forgetRow165) (splice 167 (rowUnit 166 forgetRow166) (rowUnit 167 forgetRow167)))))) (splice 180 (splice 174 (splice 171 (splice 169 (rowUnit 168 forgetRow168) (splice 170 (rowUnit 169 forgetRow169) (rowUnit 170 forgetRow170))) (splice 172 (rowUnit 171 forgetRow171) (splice 173 (rowUnit 172 forgetRow172) (rowUnit 173 forgetRow173)))) (splice 177 (splice 175 (rowUnit 174 forgetRow174) (splice 176 (rowUnit 175 forgetRow175) (rowUnit 176 forgetRow176))) (splice 178 (rowUnit 177 forgetRow177) (splice 179 (rowUnit 178 forgetRow178) (rowUnit 179 forgetRow179))))) (splice 186 (splice 183 (splice 181 (rowUnit 180 forgetRow180) (splice 182 (rowUnit 181 forgetRow181) (rowUnit 182 forgetRow182))) (splice 184 (rowUnit 183 forgetRow183) (splice 185 (rowUnit 184 forgetRow184) (rowUnit 185 forgetRow185)))) (splice 189 (splice 187 (rowUnit 186 forgetRow186) (splice 188 (rowUnit 187 forgetRow187) (rowUnit 188 forgetRow188))) (splice 190 (rowUnit 189 forgetRow189) (splice 191 (rowUnit 190 forgetRow190) (rowUnit 191 forgetRow191)))))))

end ErdosGyarfas.Round7Search.Transfer.EndRules
