import ErdosGyarfas.Round7SearchWitnessResidual00
import ErdosGyarfas.Round7SearchWitnessResidual01
import ErdosGyarfas.Round7SearchWitnessResidual02
import ErdosGyarfas.Round7SearchWitnessResidual03
import ErdosGyarfas.Round7SearchWitnessResidual04
import ErdosGyarfas.Round7SearchWitnessResidual05
import ErdosGyarfas.Round7SearchWitnessResidual06
import ErdosGyarfas.Round7SearchWitnessResidual07
import ErdosGyarfas.Round7SearchWitnessResidual08
import ErdosGyarfas.Round7SearchWitnessResidual09
import ErdosGyarfas.Round7SearchWitnessResidual10
import ErdosGyarfas.Round7SearchWitnessResidual11
import ErdosGyarfas.Round7SearchWitnessResidual12
import ErdosGyarfas.Round7SearchWitnessResidual13
import ErdosGyarfas.Round7SearchWitnessResidual14
import ErdosGyarfas.Round7SearchWitnessResidual15
import ErdosGyarfas.Round7SearchWitnessResidual16
import ErdosGyarfas.Round7SearchWitnessResidual17
import ErdosGyarfas.Round7SearchWitnessResidual18
import ErdosGyarfas.Round7SearchWitnessResidual19
import ErdosGyarfas.Round7SearchWitnessResidual20
import ErdosGyarfas.Round7SearchWitnessResidual21
import ErdosGyarfas.Round7SearchWitnessResidual22
import ErdosGyarfas.Round7SearchWitnessResidual23
import ErdosGyarfas.Round7SearchWitnessResidual24
import ErdosGyarfas.Round7SearchWitnessResidual25
import ErdosGyarfas.Round7SearchWitnessResidual26
import ErdosGyarfas.Round7SearchWitnessResidual27
import ErdosGyarfas.Round7SearchWitnessResidual28
import ErdosGyarfas.Round7SearchWitnessResidual29
import ErdosGyarfas.Round7SearchWitnessResidual30
import ErdosGyarfas.Round7SearchWitnessResidual31
import ErdosGyarfas.Round7SearchWitnessResidual32
import ErdosGyarfas.Round7SearchWitnessResidual33
import ErdosGyarfas.Round7SearchWitnessResidual34

set_option Elab.async false
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
namespace ErdosGyarfas.Round7Search.Transfer.Residual

private theorem allRaw : EndRules.Span Required 0 3104 := (EndRules.splice 197 (EndRules.splice 26 (EndRules.splice 6 (EndRules.splice 4 (EndRules.splice 1 part0 part1) (EndRules.splice 5 part2 part3)) (EndRules.splice 12 (EndRules.splice 7 part4 part5) (EndRules.splice 17 part6 part7))) (EndRules.splice 102 (EndRules.splice 36 (EndRules.splice 30 part8 part9) (EndRules.splice 96 part10 part11)) (EndRules.splice 192 (EndRules.splice 166 part12 part13) (EndRules.splice 193 part14 (EndRules.splice 196 part15 part16))))) (EndRules.splice 417 (EndRules.splice 229 (EndRules.splice 199 (EndRules.splice 198 part17 part18) (EndRules.splice 227 part19 part20)) (EndRules.splice 256 (EndRules.splice 230 part21 part22) (EndRules.splice 358 part23 (EndRules.splice 416 part24 part25)))) (EndRules.splice 800 (EndRules.splice 421 (EndRules.splice 420 part26 part27) (EndRules.splice 422 part28 part29)) (EndRules.splice 1728 (EndRules.splice 1280 part30 part31) (EndRules.splice 2208 part32 (EndRules.splice 2560 part33 part34))))))
end ErdosGyarfas.Round7Search.Transfer.Residual
namespace ErdosGyarfas.Round7Search.Transfer
open Residual
theorem residual_rules (j : Fin 98) (p : Fin 33) (r : Fin 720)
    (hj : j.val≠0) (hp : p.val≠0) (hit : Geometry.exceptional j.val p.val r.val=true) :
    ModelOutcome (mergeModel (Jshape j) (Pshape p) (lexPlacement r)) := by
  let i := 32*(j.val-1)+(p.val-1)
  have hi : i<3104 := by dsimp [i]; omega
  have ej : jAt i=j := by apply Fin.ext; dsimp [jAt,i]; omega
  have ep : pAt i=p := by apply Fin.ext; dsimp [pAt,i]; omega
  have h := Residual.allRaw i (Nat.zero_le _) hi r
  change (Geometry.exceptionMask (jAt i).val (pAt i).val).testBit r.val=true →
    ModelOutcome (mergeModel (Jshape (jAt i)) (Pshape (pAt i)) (lexPlacement r)) at h
  rw [ej,ep] at h
  exact h hit
private theorem ej0 : ModelOutcome (mergeModel (Jshape 0) (Pshape 0) (lexPlacement 0)) := valid_sound (w:=.iso 0 [0,1,2,3,4,5]) rfl
private theorem ej1 : ModelOutcome (mergeModel (Jshape 0) (Pshape 1) (lexPlacement 0)) := valid_sound (w:=.iso 1 [0,1,5,2,3,4,6]) rfl
private theorem ej2 : ModelOutcome (mergeModel (Jshape 0) (Pshape 2) (lexPlacement 0)) := valid_sound (w:=.iso 2 [0,5,1,2,3,4,6]) rfl
private theorem ej3 : ModelOutcome (mergeModel (Jshape 0) (Pshape 3) (lexPlacement 0)) := valid_sound (w:=.iso 3 [5,0,1,2,3,4,6]) rfl
private theorem ej4 : ModelOutcome (mergeModel (Jshape 0) (Pshape 4) (lexPlacement 0)) := valid_sound (w:=.iso 4 [5,0,3,4,1,2,6,7]) rfl
private theorem ej5 : ModelOutcome (mergeModel (Jshape 0) (Pshape 5) (lexPlacement 0)) := valid_sound (w:=.iso 7 [0,5,3,4,1,2,6,7]) rfl
private theorem ej6 : ModelOutcome (mergeModel (Jshape 0) (Pshape 6) (lexPlacement 0)) := valid_sound (w:=.iso 8 [5,3,4,0,1,2,6,7]) rfl
private theorem ej7 : ModelOutcome (mergeModel (Jshape 0) (Pshape 7) (lexPlacement 0)) := valid_sound (w:=.iso 14 [5,3,4,1,2,0,6,7,8]) rfl
private theorem ej8 : ModelOutcome (mergeModel (Jshape 0) (Pshape 8) (lexPlacement 0)) := valid_sound (w:=.iso 9 [5,0,1,3,4,2,7,6,8]) rfl
private theorem ej9 : ModelOutcome (mergeModel (Jshape 0) (Pshape 9) (lexPlacement 0)) := valid_sound (w:=.iso 26 [5,0,3,4,2,1,6,7,9,8]) rfl
private theorem ej10 : ModelOutcome (mergeModel (Jshape 0) (Pshape 10) (lexPlacement 0)) := valid_sound (w:=.iso 16 [5,0,1,2,4,3,6,7,8,9]) rfl
private theorem ej11 : ModelOutcome (mergeModel (Jshape 0) (Pshape 11) (lexPlacement 0)) := valid_sound (w:=.iso 21 [5,0,2,1,3,4,8,9,7,6]) rfl
private theorem ej12 : ModelOutcome (mergeModel (Jshape 0) (Pshape 12) (lexPlacement 0)) := valid_sound (w:=.iso 31 [5,3,2,0,1,4,6,8,7,9,10]) rfl
private theorem ej13 : ModelOutcome (mergeModel (Jshape 0) (Pshape 13) (lexPlacement 0)) := valid_sound (w:=.iso 39 [5,0,1,4,2,3,6,7,9,8,10]) rfl
private theorem ej14 : ModelOutcome (mergeModel (Jshape 0) (Pshape 14) (lexPlacement 0)) := valid_sound (w:=.iso 40 [5,1,0,4,3,2,7,6,8,10,9]) rfl
private theorem ej15 : ModelOutcome (mergeModel (Jshape 0) (Pshape 15) (lexPlacement 0)) := valid_sound (w:=.iso 41 [5,0,1,4,3,2,6,7,8,10,9]) rfl
private theorem ej16 : ModelOutcome (mergeModel (Jshape 0) (Pshape 16) (lexPlacement 0)) := valid_sound (w:=.iso 42 [5,0,3,4,2,1,6,7,8,10,9]) rfl
private theorem ej17 : ModelOutcome (mergeModel (Jshape 0) (Pshape 17) (lexPlacement 0)) := valid_sound (w:=.iso 52 [5,2,1,0,4,3,7,6,9,8,10,11]) rfl
private theorem ej18 : ModelOutcome (mergeModel (Jshape 0) (Pshape 18) (lexPlacement 0)) := valid_sound (w:=.iso 53 [5,0,1,2,4,3,8,7,6,9,11,10]) rfl
private theorem ej19 : ModelOutcome (mergeModel (Jshape 0) (Pshape 19) (lexPlacement 0)) := valid_sound (w:=.iso 54 [5,0,2,1,4,3,8,7,6,9,11,10]) rfl
private theorem ej20 : ModelOutcome (mergeModel (Jshape 0) (Pshape 20) (lexPlacement 0)) := valid_sound (w:=.iso 55 [5,0,3,4,2,1,7,8,6,9,10,11]) rfl
private theorem ej21 : ModelOutcome (mergeModel (Jshape 0) (Pshape 21) (lexPlacement 0)) := valid_sound (w:=.iso 56 [5,1,2,0,3,4,6,7,9,8,10,11]) rfl
private theorem ej22 : ModelOutcome (mergeModel (Jshape 0) (Pshape 22) (lexPlacement 0)) := valid_sound (w:=.iso 57 [5,0,2,1,4,3,6,7,10,11,9,8]) rfl
private theorem ej23 : ModelOutcome (mergeModel (Jshape 0) (Pshape 23) (lexPlacement 0)) := valid_sound (w:=.iso 65 [5,0,1,4,3,2,10,9,8,6,7,11,12]) rfl
private theorem ej24 : ModelOutcome (mergeModel (Jshape 0) (Pshape 24) (lexPlacement 0)) := valid_sound (w:=.iso 66 [5,1,0,4,3,2,8,7,6,9,10,12,11]) rfl
private theorem ej25 : ModelOutcome (mergeModel (Jshape 0) (Pshape 25) (lexPlacement 0)) := valid_sound (w:=.iso 67 [5,0,1,4,3,2,10,8,7,6,9,11,12]) rfl
private theorem ej26 : ModelOutcome (mergeModel (Jshape 0) (Pshape 26) (lexPlacement 0)) := valid_sound (w:=.iso 68 [5,0,1,3,2,4,8,9,6,7,10,11,12]) rfl
private theorem ej27 : ModelOutcome (mergeModel (Jshape 0) (Pshape 27) (lexPlacement 0)) := valid_sound (w:=.iso 69 [5,0,1,4,2,3,9,8,6,7,11,10,12]) rfl
private theorem ej28 : ModelOutcome (mergeModel (Jshape 0) (Pshape 28) (lexPlacement 0)) := valid_sound (w:=.iso 70 [5,4,0,1,3,2,8,9,6,7,10,11,12]) rfl
private theorem ej29 : ModelOutcome (mergeModel (Jshape 0) (Pshape 29) (lexPlacement 0)) := valid_sound (w:=.iso 79 [5,0,4,3,2,1,9,8,6,7,10,13,12,11]) rfl
private theorem ej30 : ModelOutcome (mergeModel (Jshape 0) (Pshape 30) (lexPlacement 0)) := valid_sound (w:=.iso 80 [5,0,1,4,3,2,9,8,6,7,11,10,12,13]) rfl
private theorem ej31 : ModelOutcome (mergeModel (Jshape 0) (Pshape 31) (lexPlacement 0)) := valid_sound (w:=.iso 81 [5,0,1,2,3,4,10,11,7,6,9,8,13,12]) rfl
private theorem ej32 : ModelOutcome (mergeModel (Jshape 0) (Pshape 32) (lexPlacement 0)) := valid_sound (w:=.iso 91 [5,4,3,2,0,1,7,6,8,10,9,11,12,14,13]) rfl
private theorem emptyRange0 : EndRules.Span (fun q => ModelOutcome (mergeModel (Jshape 0) (Pshape (EndRules.RIndex q)) (lexPlacement 0))) 0 16 := (EndRules.splice 8 (EndRules.splice 4 (EndRules.splice 2 (EndRules.splice 1 (EndRules.rowUnit 0 ej0) (EndRules.rowUnit 1 ej1)) (EndRules.splice 3 (EndRules.rowUnit 2 ej2) (EndRules.rowUnit 3 ej3))) (EndRules.splice 6 (EndRules.splice 5 (EndRules.rowUnit 4 ej4) (EndRules.rowUnit 5 ej5)) (EndRules.splice 7 (EndRules.rowUnit 6 ej6) (EndRules.rowUnit 7 ej7)))) (EndRules.splice 12 (EndRules.splice 10 (EndRules.splice 9 (EndRules.rowUnit 8 ej8) (EndRules.rowUnit 9 ej9)) (EndRules.splice 11 (EndRules.rowUnit 10 ej10) (EndRules.rowUnit 11 ej11))) (EndRules.splice 14 (EndRules.splice 13 (EndRules.rowUnit 12 ej12) (EndRules.rowUnit 13 ej13)) (EndRules.splice 15 (EndRules.rowUnit 14 ej14) (EndRules.rowUnit 15 ej15)))))
private theorem emptyRange16 : EndRules.Span (fun q => ModelOutcome (mergeModel (Jshape 0) (Pshape (EndRules.RIndex q)) (lexPlacement 0))) 16 33 := (EndRules.splice 24 (EndRules.splice 20 (EndRules.splice 18 (EndRules.splice 17 (EndRules.rowUnit 16 ej16) (EndRules.rowUnit 17 ej17)) (EndRules.splice 19 (EndRules.rowUnit 18 ej18) (EndRules.rowUnit 19 ej19))) (EndRules.splice 22 (EndRules.splice 21 (EndRules.rowUnit 20 ej20) (EndRules.rowUnit 21 ej21)) (EndRules.splice 23 (EndRules.rowUnit 22 ej22) (EndRules.rowUnit 23 ej23)))) (EndRules.splice 28 (EndRules.splice 26 (EndRules.splice 25 (EndRules.rowUnit 24 ej24) (EndRules.rowUnit 25 ej25)) (EndRules.splice 27 (EndRules.rowUnit 26 ej26) (EndRules.rowUnit 27 ej27))) (EndRules.splice 30 (EndRules.splice 29 (EndRules.rowUnit 28 ej28) (EndRules.rowUnit 29 ej29)) (EndRules.splice 31 (EndRules.rowUnit 30 ej30) (EndRules.splice 32 (EndRules.rowUnit 31 ej31) (EndRules.rowUnit 32 ej32))))))
theorem empty_join (p : Fin 33) : ModelOutcome (mergeModel (Jshape 0) (Pshape p) (lexPlacement 0)) := by
  have eq : EndRules.RIndex p.val=p := by apply Fin.ext; exact Nat.mod_eq_of_lt p.isLt
  have h := (EndRules.splice 16 emptyRange0 emptyRange16) p.val (Nat.zero_le _) p.isLt
  change ModelOutcome (mergeModel (Jshape 0) (Pshape (EndRules.RIndex p.val)) (lexPlacement 0)) at h
  rwa [eq] at h
end ErdosGyarfas.Round7Search.Transfer
