import ErdosGyarfas.Round7TW4AttachmentCover
import ErdosGyarfas.Round7TW4Part3Neg32873
import ErdosGyarfas.Round7TW4Part3Last

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open FullCatalogue Renaming Decomposition

private def windows : Array Nat := #[0x102a082600000000000024140c0e00000000000018020400000000000000,0x0,0x0,0x243506320000000000000000000000000000000000000000,0x104b08470000000000000000,0x0,0x0,0x860045e000000000000105606530000,0x0,0x0,0x86604640000000000000000000000000000000000000000000000000000,0x0,0x0,0x475000000000000106d066a0000000000000000000000000000000000000000,0x877,0x0,0x0,0x87d047b000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x28304810000000000000000,0xc86048400000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4920c8c00000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x49a0c940000000000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x52e706e400000000000026d108cd00000000000052a4109c000000000000,0x271103100000000000000000000000000000,0x0,0x1524000000000000000000000000000000000000000000000000000000000000,0x94803470000000000000d41073e000000000000073b0d350000000000000f2e,0x27510b4c000000000000,0x0,0x0,0x7772764,0x0,0xd800d7a0000000000000000000000000000000000000000000000000000,0x98e078b000000000000000000000000000000000589078600000000,0x597059500000000000003940393000000000000039200000000,0x39c0000000000000000039b0599,0x0,0x0,0x0,0x3a6139d000000000000000000000000,0x13aa07a7,0x0,0x0]

private def window (t f : Nat) :=
  let i := 5*(t-8519)+f
  ((windows[i/16]?.getD 0) >>> (16*(i%16))) % 65536

private def negativeToken (i t f : Nat) : Nat :=
  if 32873 ≤ i ∧ i < 33308 ∧ (negativeParent i).val=t ∧ (negativeFace i).val=f then
    2^(negativeChild i).val else 0

private def tokens (t f start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => negativeToken (start+k) t f ||| tokens t f start k

private theorem fromTokens {t f start k o : Nat} (has : (tokens t f start k).testBit o=true) :
    ∃ i, 32873 ≤ i ∧ i < 33308 ∧ (negativeParent i).val=t ∧
      (negativeFace i).val=f ∧ (negativeChild i).val=o := by
  induction k with
  | zero => simp [tokens] at has
  | succ k ih =>
    rw [tokens,Nat.testBit_or,Bool.or_eq_true_iff] at has
    rcases has with hit|remaining
    · unfold negativeToken at hit
      split at hit
      · next ok =>
        obtain ⟨lo,hi,p,q⟩ := ok
        exact ⟨_,lo,hi,p,q,by simpa [Nat.testBit_two_pow] using hit⟩
      · simp at hit
    · exact ih remaining

private def positiveTag (t f : Nat) :=
  if f=3 ∧ t=8519 then 2^129 else if f=3 ∧ t=8520 then 2^128 else 0

private def dispatchCheck (i : Nat) : Bool :=
  let t := i/5
  let f := i%5
  let w := window t f
  decide (ledgerChildren t f = (positiveTag t f ||| tokens t f (32873+w%512) (w/512)))


private theorem ds42595 : Clash.Span dispatchCheck 42595 42611 := Clash.byPage _ 42595 16 (by decide +kernel)

private theorem ds42611 : Clash.Span dispatchCheck 42611 42627 := Clash.byPage _ 42611 16 (by decide +kernel)

private theorem ds42627 : Clash.Span dispatchCheck 42627 42643 := Clash.byPage _ 42627 16 (by decide +kernel)

private theorem ds42643 : Clash.Span dispatchCheck 42643 42659 := Clash.byPage _ 42643 16 (by decide +kernel)

private theorem ds42659 : Clash.Span dispatchCheck 42659 42675 := Clash.byPage _ 42659 16 (by decide +kernel)

private theorem ds42675 : Clash.Span dispatchCheck 42675 42691 := Clash.byPage _ 42675 16 (by decide +kernel)

private theorem ds42691 : Clash.Span dispatchCheck 42691 42707 := Clash.byPage _ 42691 16 (by decide +kernel)

private theorem ds42707 : Clash.Span dispatchCheck 42707 42723 := Clash.byPage _ 42707 16 (by decide +kernel)

private theorem ds42723 : Clash.Span dispatchCheck 42723 42739 := Clash.byPage _ 42723 16 (by decide +kernel)

private theorem ds42739 : Clash.Span dispatchCheck 42739 42755 := Clash.byPage _ 42739 16 (by decide +kernel)

private theorem ds42755 : Clash.Span dispatchCheck 42755 42771 := Clash.byPage _ 42755 16 (by decide +kernel)

private theorem ds42771 : Clash.Span dispatchCheck 42771 42787 := Clash.byPage _ 42771 16 (by decide +kernel)

private theorem ds42787 : Clash.Span dispatchCheck 42787 42803 := Clash.byPage _ 42787 16 (by decide +kernel)

private theorem ds42803 : Clash.Span dispatchCheck 42803 42819 := Clash.byPage _ 42803 16 (by decide +kernel)

private theorem ds42819 : Clash.Span dispatchCheck 42819 42835 := Clash.byPage _ 42819 16 (by decide +kernel)

private theorem ds42835 : Clash.Span dispatchCheck 42835 42851 := Clash.byPage _ 42835 16 (by decide +kernel)

private theorem ds42851 : Clash.Span dispatchCheck 42851 42867 := Clash.byPage _ 42851 16 (by decide +kernel)

private theorem ds42867 : Clash.Span dispatchCheck 42867 42883 := Clash.byPage _ 42867 16 (by decide +kernel)

private theorem ds42883 : Clash.Span dispatchCheck 42883 42899 := Clash.byPage _ 42883 16 (by decide +kernel)

private theorem ds42899 : Clash.Span dispatchCheck 42899 42915 := Clash.byPage _ 42899 16 (by decide +kernel)

private theorem ds42915 : Clash.Span dispatchCheck 42915 42931 := Clash.byPage _ 42915 16 (by decide +kernel)

private theorem ds42931 : Clash.Span dispatchCheck 42931 42947 := Clash.byPage _ 42931 16 (by decide +kernel)

private theorem ds42947 : Clash.Span dispatchCheck 42947 42963 := Clash.byPage _ 42947 16 (by decide +kernel)

private theorem ds42963 : Clash.Span dispatchCheck 42963 42979 := Clash.byPage _ 42963 16 (by decide +kernel)

private theorem ds42979 : Clash.Span dispatchCheck 42979 42995 := Clash.byPage _ 42979 16 (by decide +kernel)

private theorem ds42995 : Clash.Span dispatchCheck 42995 43011 := Clash.byPage _ 42995 16 (by decide +kernel)

private theorem ds43011 : Clash.Span dispatchCheck 43011 43027 := Clash.byPage _ 43011 16 (by decide +kernel)

private theorem ds43027 : Clash.Span dispatchCheck 43027 43043 := Clash.byPage _ 43027 16 (by decide +kernel)

private theorem ds43043 : Clash.Span dispatchCheck 43043 43059 := Clash.byPage _ 43043 16 (by decide +kernel)

private theorem ds43059 : Clash.Span dispatchCheck 43059 43075 := Clash.byPage _ 43059 16 (by decide +kernel)

private theorem ds43075 : Clash.Span dispatchCheck 43075 43091 := Clash.byPage _ 43075 16 (by decide +kernel)

private theorem ds43091 : Clash.Span dispatchCheck 43091 43107 := Clash.byPage _ 43091 16 (by decide +kernel)

private theorem ds43107 : Clash.Span dispatchCheck 43107 43123 := Clash.byPage _ 43107 16 (by decide +kernel)

private theorem ds43123 : Clash.Span dispatchCheck 43123 43139 := Clash.byPage _ 43123 16 (by decide +kernel)

private theorem ds43139 : Clash.Span dispatchCheck 43139 43155 := Clash.byPage _ 43139 16 (by decide +kernel)

private theorem ds43155 : Clash.Span dispatchCheck 43155 43171 := Clash.byPage _ 43155 16 (by decide +kernel)

private theorem ds43171 : Clash.Span dispatchCheck 43171 43187 := Clash.byPage _ 43171 16 (by decide +kernel)

private theorem ds43187 : Clash.Span dispatchCheck 43187 43203 := Clash.byPage _ 43187 16 (by decide +kernel)

private theorem ds43203 : Clash.Span dispatchCheck 43203 43219 := Clash.byPage _ 43203 16 (by decide +kernel)

private theorem ds43219 : Clash.Span dispatchCheck 43219 43235 := Clash.byPage _ 43219 16 (by decide +kernel)

private theorem ds43235 : Clash.Span dispatchCheck 43235 43251 := Clash.byPage _ 43235 16 (by decide +kernel)

private theorem ds43251 : Clash.Span dispatchCheck 43251 43267 := Clash.byPage _ 43251 16 (by decide +kernel)

private theorem ds43267 : Clash.Span dispatchCheck 43267 43283 := Clash.byPage _ 43267 16 (by decide +kernel)

private theorem ds43283 : Clash.Span dispatchCheck 43283 43299 := Clash.byPage _ 43283 16 (by decide +kernel)

private theorem ds43299 : Clash.Span dispatchCheck 43299 43315 := Clash.byPage _ 43299 16 (by decide +kernel)

private theorem ds43315 : Clash.Span dispatchCheck 43315 43331 := Clash.byPage _ 43315 16 (by decide +kernel)

private theorem ds43331 : Clash.Span dispatchCheck 43331 43347 := Clash.byPage _ 43331 16 (by decide +kernel)

private theorem ds43347 : Clash.Span dispatchCheck 43347 43363 := Clash.byPage _ 43347 16 (by decide +kernel)

private theorem ds43363 : Clash.Span dispatchCheck 43363 43379 := Clash.byPage _ 43363 16 (by decide +kernel)

private theorem ds43379 : Clash.Span dispatchCheck 43379 43395 := Clash.byPage _ 43379 16 (by decide +kernel)

private theorem ds43395 : Clash.Span dispatchCheck 43395 43411 := Clash.byPage _ 43395 16 (by decide +kernel)

private theorem ds43411 : Clash.Span dispatchCheck 43411 43427 := Clash.byPage _ 43411 16 (by decide +kernel)

private theorem ds43427 : Clash.Span dispatchCheck 43427 43443 := Clash.byPage _ 43427 16 (by decide +kernel)

private theorem ds43443 : Clash.Span dispatchCheck 43443 43459 := Clash.byPage _ 43443 16 (by decide +kernel)

private theorem ds43459 : Clash.Span dispatchCheck 43459 43475 := Clash.byPage _ 43459 16 (by decide +kernel)

private theorem ds43475 : Clash.Span dispatchCheck 43475 43491 := Clash.byPage _ 43475 16 (by decide +kernel)

private theorem ds43491 : Clash.Span dispatchCheck 43491 43507 := Clash.byPage _ 43491 16 (by decide +kernel)

private theorem ds43507 : Clash.Span dispatchCheck 43507 43523 := Clash.byPage _ 43507 16 (by decide +kernel)

private theorem ds43523 : Clash.Span dispatchCheck 43523 43539 := Clash.byPage _ 43523 16 (by decide +kernel)

private theorem ds43539 : Clash.Span dispatchCheck 43539 43555 := Clash.byPage _ 43539 16 (by decide +kernel)

private theorem ds43555 : Clash.Span dispatchCheck 43555 43571 := Clash.byPage _ 43555 16 (by decide +kernel)

private theorem ds43571 : Clash.Span dispatchCheck 43571 43587 := Clash.byPage _ 43571 16 (by decide +kernel)

private theorem ds43587 : Clash.Span dispatchCheck 43587 43603 := Clash.byPage _ 43587 16 (by decide +kernel)

private theorem ds43603 : Clash.Span dispatchCheck 43603 43619 := Clash.byPage _ 43603 16 (by decide +kernel)

private theorem ds43619 : Clash.Span dispatchCheck 43619 43635 := Clash.byPage _ 43619 16 (by decide +kernel)

private theorem ds43635 : Clash.Span dispatchCheck 43635 43651 := Clash.byPage _ 43635 16 (by decide +kernel)

private theorem ds43651 : Clash.Span dispatchCheck 43651 43667 := Clash.byPage _ 43651 16 (by decide +kernel)

private theorem ds43667 : Clash.Span dispatchCheck 43667 43683 := Clash.byPage _ 43667 16 (by decide +kernel)

private theorem ds43683 : Clash.Span dispatchCheck 43683 43699 := Clash.byPage _ 43683 16 (by decide +kernel)

private theorem ds43699 : Clash.Span dispatchCheck 43699 43715 := Clash.byPage _ 43699 16 (by decide +kernel)

private theorem ds43715 : Clash.Span dispatchCheck 43715 43731 := Clash.byPage _ 43715 16 (by decide +kernel)

private theorem ds43731 : Clash.Span dispatchCheck 43731 43747 := Clash.byPage _ 43731 16 (by decide +kernel)

private theorem ds43747 : Clash.Span dispatchCheck 43747 43763 := Clash.byPage _ 43747 16 (by decide +kernel)

private theorem ds43763 : Clash.Span dispatchCheck 43763 43779 := Clash.byPage _ 43763 16 (by decide +kernel)

private theorem ds43779 : Clash.Span dispatchCheck 43779 43795 := Clash.byPage _ 43779 16 (by decide +kernel)

private theorem ds43795 : Clash.Span dispatchCheck 43795 43811 := Clash.byPage _ 43795 16 (by decide +kernel)

private theorem ds43811 : Clash.Span dispatchCheck 43811 43827 := Clash.byPage _ 43811 16 (by decide +kernel)

private theorem ds43827 : Clash.Span dispatchCheck 43827 43843 := Clash.byPage _ 43827 16 (by decide +kernel)

private theorem ds43843 : Clash.Span dispatchCheck 43843 43859 := Clash.byPage _ 43843 16 (by decide +kernel)

private theorem ds43859 : Clash.Span dispatchCheck 43859 43875 := Clash.byPage _ 43859 16 (by decide +kernel)

private theorem ds43875 : Clash.Span dispatchCheck 43875 43880 := Clash.byPage _ 43875 5 (by decide +kernel)

private theorem allDispatch : Clash.Span dispatchCheck 42595 43880 :=
  (Clash.splitPage 43235 (Clash.splitPage 42915 (Clash.splitPage 42755 (Clash.splitPage 42675 (Clash.splitPage 42627 (Clash.splitPage 42611 ds42595 ds42611) (Clash.splitPage 42643 ds42627 (Clash.splitPage 42659 ds42643 ds42659))) (Clash.splitPage 42707 (Clash.splitPage 42691 ds42675 ds42691) (Clash.splitPage 42723 ds42707 (Clash.splitPage 42739 ds42723 ds42739)))) (Clash.splitPage 42835 (Clash.splitPage 42787 (Clash.splitPage 42771 ds42755 ds42771) (Clash.splitPage 42803 ds42787 (Clash.splitPage 42819 ds42803 ds42819))) (Clash.splitPage 42867 (Clash.splitPage 42851 ds42835 ds42851) (Clash.splitPage 42883 ds42867 (Clash.splitPage 42899 ds42883 ds42899))))) (Clash.splitPage 43075 (Clash.splitPage 42995 (Clash.splitPage 42947 (Clash.splitPage 42931 ds42915 ds42931) (Clash.splitPage 42963 ds42947 (Clash.splitPage 42979 ds42963 ds42979))) (Clash.splitPage 43027 (Clash.splitPage 43011 ds42995 ds43011) (Clash.splitPage 43043 ds43027 (Clash.splitPage 43059 ds43043 ds43059)))) (Clash.splitPage 43155 (Clash.splitPage 43107 (Clash.splitPage 43091 ds43075 ds43091) (Clash.splitPage 43123 ds43107 (Clash.splitPage 43139 ds43123 ds43139))) (Clash.splitPage 43187 (Clash.splitPage 43171 ds43155 ds43171) (Clash.splitPage 43203 ds43187 (Clash.splitPage 43219 ds43203 ds43219)))))) (Clash.splitPage 43555 (Clash.splitPage 43395 (Clash.splitPage 43315 (Clash.splitPage 43267 (Clash.splitPage 43251 ds43235 ds43251) (Clash.splitPage 43283 ds43267 (Clash.splitPage 43299 ds43283 ds43299))) (Clash.splitPage 43347 (Clash.splitPage 43331 ds43315 ds43331) (Clash.splitPage 43363 ds43347 (Clash.splitPage 43379 ds43363 ds43379)))) (Clash.splitPage 43475 (Clash.splitPage 43427 (Clash.splitPage 43411 ds43395 ds43411) (Clash.splitPage 43443 ds43427 (Clash.splitPage 43459 ds43443 ds43459))) (Clash.splitPage 43507 (Clash.splitPage 43491 ds43475 ds43491) (Clash.splitPage 43523 ds43507 (Clash.splitPage 43539 ds43523 ds43539))))) (Clash.splitPage 43715 (Clash.splitPage 43635 (Clash.splitPage 43587 (Clash.splitPage 43571 ds43555 ds43571) (Clash.splitPage 43603 ds43587 (Clash.splitPage 43619 ds43603 ds43619))) (Clash.splitPage 43667 (Clash.splitPage 43651 ds43635 ds43651) (Clash.splitPage 43683 ds43667 (Clash.splitPage 43699 ds43683 ds43699)))) (Clash.splitPage 43795 (Clash.splitPage 43747 (Clash.splitPage 43731 ds43715 ds43731) (Clash.splitPage 43763 ds43747 (Clash.splitPage 43779 ds43763 ds43779))) (Clash.splitPage 43843 (Clash.splitPage 43811 ds43795 (Clash.splitPage 43827 ds43811 ds43827)) (Clash.splitPage 43859 ds43843 (Clash.splitPage 43875 ds43859 ds43875)))))))

/-- Every compatible label appearing in the fourth-face ledger either
produces a genuine cycle or realizes the unique four-face profile after S5 transport. -/
theorem lastDispatch {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (t : Fin 8777) (f : Fin 5) (o : Fin 30638) (lo : 8519≤t.val) (hi : t.val<8776)
    (mem : (ledgerChildren t.val f.val).testBit o.val=true)
    (lhs : Realizes H C I shape5 (profile t))
    (rhs : Realizes K C J shape5 (faceLift f (oriented o)))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    (∃ l, Clash.goodLength l ∧ (union H K).HasCycleOfLen l) ∨
    ∃ p : Fin 120, Realizes (union H K) (C ∘ label (inv p)) (fun z => I z ∨ J z) shape5 (profile 8776) := by
  have dd : (5*t.val+f.val)/5=t.val := by omega
  have rr : (5*t.val+f.val)%5=f.val := by omega
  have ok := allDispatch (5*t.val+f.val) (by omega) (by omega)
  simp only [dispatchCheck,dd,rr,decide_eq_true_eq] at ok
  rw [ok,Nat.testBit_or,Bool.or_eq_true_iff] at mem
  rcases mem with pos|neg
  · unfold positiveTag at pos
    split at pos
    · next a =>
      obtain ⟨ff,tt⟩ := a
      have te : t=8519 := Fin.ext tt
      have fe : f=3 := Fin.ext ff
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at pos
      have oe : o=129 := Fin.ext pos.symm
      subst t; subst f; subst o
      have v := lastAttachment0 lhs rhs cl cr away
      have clean : ∀ i, ¬(I (C i) ∨ J (C i)) := fun i h =>
        h.elim (fun a => cl.separate _ a ⟨i,rfl⟩) (fun a => cr.separate _ a ⟨i,rfl⟩)
      exact .inr ⟨0,by simpa only [push_inv] using push_sound 0 v cl.injective clean⟩
    · split at pos
      · next a =>
        obtain ⟨ff,tt⟩ := a
        have te : t=8520 := Fin.ext tt
        have fe : f=3 := Fin.ext ff
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at pos
        have oe : o=128 := Fin.ext pos.symm
        subst t; subst f; subst o
        have v := lastAttachment1 lhs rhs cl cr away
        have clean : ∀ i, ¬(I (C i) ∨ J (C i)) := fun i h =>
          h.elim (fun a => cl.separate _ a ⟨i,rfl⟩) (fun a => cr.separate _ a ⟨i,rfl⟩)
        exact .inr ⟨2,by simpa only [push_inv] using push_sound 2 v cl.injective clean⟩
      · simp at pos
  · obtain ⟨i,a,b,tt,ff,oo⟩ := fromTokens neg
    have te : negativeParent i=t := Fin.ext tt
    have fe : negativeFace i=f := Fin.ext ff
    have oe : negativeChild i=o := Fin.ext oo
    subst t; subst f; subst o
    exact .inl (negative_sound i (negativeChecked32873 i a b) lhs rhs cl cr away)

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
