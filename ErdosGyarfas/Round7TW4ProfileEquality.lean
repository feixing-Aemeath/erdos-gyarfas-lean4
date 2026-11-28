import ErdosGyarfas.Round7TW4Profiles

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

theorem of_features {t : Fin 8777} {h : Fin 111}
    (each : ∀ a, (featureColumn h a).testBit t.val=true →
      ((plain t).mask h).testBit (featureLength a).val=true) :
    (profile t).mask h=(plain t).mask h := by
  let add (a : Fin 8) (m : Nat) :=
    (if (featureColumn h a).testBit t.val then 2^(featureLength a).val else 0) ||| m
  have aux (xs : List (Fin 8)) (l : Nat) :
      (xs.foldr add 0).testBit l=true → ((plain t).mask h).testBit l=true := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      change ((if (featureColumn h a).testBit t.val then 2^(featureLength a).val else 0) |||
          xs.foldr add 0).testBit l=true → _
      rw [Nat.testBit_or,Bool.or_eq_true_iff]
      rintro (b|tail)
      · split at b
        next e =>
          rw [Nat.testBit_two_pow] at b
          exact (of_decide_eq_true b : (featureLength a).val=l) ▸ each a e
        next => simp at b
      · exact ih tail
  apply Nat.eq_of_testBit_eq
  intro l
  change (((plain t).mask h) ||| (List.finRange 8).foldr add 0).testBit l=_
  rw [Nat.testBit_or]
  cases e : ((plain t).mask h).testBit l with
  | false =>
    cases f : ((List.finRange 8).foldr add 0).testBit l with
    | false => rfl
    | true => exact Bool.noConfusion (e.symm.trans (aux _ l f))
  | true => rfl

end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
