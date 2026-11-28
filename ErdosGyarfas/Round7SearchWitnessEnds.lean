import ErdosGyarfas.Round7SearchWitnessEndsRoot000
import ErdosGyarfas.Round7SearchWitnessEndsRoot003
import ErdosGyarfas.Round7SearchWitnessEndsRoot006
import ErdosGyarfas.Round7SearchWitnessEndsRoot009
import ErdosGyarfas.Round7SearchWitnessEndsRoot012
import ErdosGyarfas.Round7SearchWitnessEndsRoot015
import ErdosGyarfas.Round7SearchWitnessEndsRoot018
import ErdosGyarfas.Round7SearchWitnessEndsRoot021
import ErdosGyarfas.Round7SearchWitnessEndsRoot024
import ErdosGyarfas.Round7SearchWitnessEndsRoot027
import ErdosGyarfas.Round7SearchWitnessEndsRoot030
import ErdosGyarfas.Round7SearchWitnessEndsForget000
import ErdosGyarfas.Round7SearchWitnessEndsForget048
import ErdosGyarfas.Round7SearchWitnessEndsForget096
import ErdosGyarfas.Round7SearchWitnessEndsForget144
import ErdosGyarfas.Round7SearchWitnessEndsForget192
import ErdosGyarfas.Round7SearchWitnessEndsForget240
import ErdosGyarfas.Round7SearchWitnessEndsForget288
import ErdosGyarfas.Round7SearchWitnessEndsForget336
import ErdosGyarfas.Round7SearchWitnessEndsForget384
import ErdosGyarfas.Round7SearchWitnessEndsForget432
import ErdosGyarfas.Round7SearchWitnessEndsForget480
import ErdosGyarfas.Round7SearchWitnessEndsForget528
import ErdosGyarfas.Round7SearchWitnessEndsForget576

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer
open EndRules Round5Proof.Models

private theorem rootRange : Span RootRow 0 33 :=
  (splice 15 (splice 6 (splice 3 rootGroup0 rootGroup3) (splice 9 rootGroup6 (splice 12 rootGroup9 rootGroup12))) (splice 24 (splice 18 rootGroup15 (splice 21 rootGroup18 rootGroup21)) (splice 27 rootGroup24 (splice 30 rootGroup27 rootGroup30))))

private theorem forgetRange : Span ForgetRow 0 588 :=
  (splice 288 (splice 144 (splice 48 forgetGroup0 (splice 96 forgetGroup48 forgetGroup96)) (splice 192 forgetGroup144 (splice 240 forgetGroup192 forgetGroup240))) (splice 432 (splice 336 forgetGroup288 (splice 384 forgetGroup336 forgetGroup384)) (splice 528 (splice 480 forgetGroup432 forgetGroup480) (splice 576 forgetGroup528 forgetGroup576))))

theorem root_rules (p : Fin 33) (mask : Fin 1024) :
    (∃ v : Fin 5, degree (rootModel (Pshape p) mask) v.val < 3) ∨
      ∃ xs, goodCycle (rootModel (Pshape p) mask) xs = true := by
  have h := rootRange p.val (Nat.zero_le _) p.isLt mask.val (Nat.zero_le _) mask.isLt
  have ix : RIndex p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  simpa only [RootGoal,ix] using h

theorem forget_rules (j : Fin 98) (v : Fin 6) (mask : Fin 32) :
    let m := starModel (Jshape j) v.val mask.val
    degree m v.val < 3 ∨ (∃ xs, goodCycle m xs = true) ∨
      ∃ p : Fin 33, ∃ ren, goodIso 5 (keepExcept v.val) m (Pshape p) ren = true := by
  have hj := j.isLt
  have hv := v.isLt
  let row := j.val*6+v.val
  have small : row < 588 := by dsimp [row]; omega
  have vi : row%6=v.val := by dsimp [row]; omega
  have ji : JIndex row=j := by apply Fin.ext; change (row/6)%98=j.val; dsimp [row]; omega
  have h := forgetRange row (Nat.zero_le _) small mask.val (Nat.zero_le _) mask.isLt
  simpa only [ForgetGoal,ji,vi] using h

end ErdosGyarfas.Round7Search.Transfer
