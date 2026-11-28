import ErdosGyarfas.Round7TW4Profiles

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

/-- Pack the supplied critical bits of consecutive tuples into one machine-independent word. -/
private def cell (h : Fin 111) (t z : Nat) : Nat :=
  if ht : t<8777 then
    let need := z%2^32
    if need=0 then 0 else need &&& (plain ⟨t,ht⟩).mask h
  else 0

private theorem small (h t z) : cell h t z<2^32 := by
  unfold cell
  split
  · dsimp only
    split
    · decide
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  · decide

def supplied (h : Fin 111) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,t,z => if z=0 then 0 else cell h t z ||| (supplied h k (t+1) (z >>> 32) <<< 32)

theorem supplied_on {h count t z i} {l : Fin 32}
    (hit : (supplied h count t z).testBit (32*i+l.val)=true)
    (ht : t+i<8777) : ((plain ⟨t+i,ht⟩).mask h).testBit l.val=true := by
  induction count generalizing t z i with
  | zero => simp [supplied] at hit
  | succ k ih =>
    have hl := l.isLt
    rw [supplied] at hit
    split at hit
    next => simp at hit
    next =>
      rw [Nat.testBit_or,Bool.or_eq_true_iff] at hit
      cases i with
      | zero =>
        simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_add] at ht hit ⊢
        rcases hit with first|later
        · simp only [cell,dite_eq_left ht] at first
          split at first
          next => simp at first
          next => exact (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..).symm.trans first)).2
        · simp [Nat.testBit_shiftLeft,Nat.not_le_of_gt hl] at later
      | succ j =>
        rcases hit with first|later
        · have bounds := small h t z
          have lt : cell h t z<2^(32*(j+1)+l.val) :=
            Nat.lt_of_lt_of_le bounds (Nat.pow_le_pow_right (by decide) (by omega))
          exact False.elim (Bool.noConfusion ((Nat.testBit_lt_two_pow lt).symm.trans first))
        · rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff] at later
          have e : 32*(j+1)+l.val-32=32*j+l.val := by omega
          rw [e] at later
          have tm : t+1+j=t+(j+1) := by omega
          have rv := ih later.2 (by omega)
          simpa only [tm] using rv

end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
