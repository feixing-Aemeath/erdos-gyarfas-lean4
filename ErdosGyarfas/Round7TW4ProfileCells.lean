import ErdosGyarfas.Round7TW4ProfileColumns
import ErdosGyarfas.Round7TW4ProfilePack

set_option Elab.async false
set_option exponentiation.threshold 1024

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

/-- A page checks one 768-bit equality for 24 consecutive tuples. -/
def page (h : Fin 111) (g : Nat) : Bool :=
  let w := (column h >>> (768*g))%2^768
  supplied h 24 (24*g) w == w

abbrev Row (h : Fin 111) := Clash.Span (page h) 0 366
abbrev Rows (lo hi : Nat) := ∀ h : Fin 111, lo≤h.val → h.val<hi → Row h

theorem rowAt {h : Fin 111} (ok : Row h) : Rows h.val (h.val+1) := by
  intro i lo hi
  have eq : i=h := Fin.ext (by omega)
  exact eq.symm ▸ ok

theorem joinRows {lo hi : Nat} (mid : Nat) (left : Rows lo mid) (right : Rows mid hi) : Rows lo hi :=
  fun h a b => (Nat.lt_or_ge h.val mid).elim (fun c => left h a c) (fun c => right h c b)

theorem feature_in_plain {t h a} (row : Row h) (hit : (featureColumn h a).testBit t.val=true) :
    ((plain t).mask h).testBit (featureLength a).val=true := by
  have ht := t.isLt
  have hl := (featureLength a).isLt
  have raw := word_on (covers h a) t hit
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and,Nat.testBit_shiftRight] at raw
  have step := row (t.val/24) (Nat.zero_le _) (by omega)
  have localBit : ((column h >>> (768*(t.val/24)))%2^768).testBit
      (32*(t.val%24)+(featureLength a).val)=true := by
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    have small : 32*(t.val%24)+(featureLength a).val<768 := by omega
    simp only [decide_eq_true small,Bool.true_and]
    have offset : 768*(t.val/24)+(32*(t.val%24)+(featureLength a).val) =
        32*t.val+(featureLength a).val := by omega
    rw [offset]; exact raw
  have eq : 24*(t.val/24)+(t.val%24)=t.val := by omega
  have words := beq_iff_eq.mp step
  have avail := localBit
  rw [← words] at avail
  have rv := supplied_on avail (by omega)
  simpa only [eq] using rv

end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
