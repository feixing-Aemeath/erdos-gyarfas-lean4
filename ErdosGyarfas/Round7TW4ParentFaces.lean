import ErdosGyarfas.Round7TW4AttachmentCover
import ErdosGyarfas.Round7TW4Profiles

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash.ParentFaces

open FullCatalogue RootCatalogue Attachment
private def slotsDataPage0 : Array Nat := #[0x13a23adbaf4e7cb8f0dfbb6ecd7ab4e8cd97263c382fdeb9,0x11273adbaf4e7bb6ecd7cb8f0df97263c3ab4e8cd82f5fb9,0x139d44cb8f0dfdbaf4e7bb6ecd7ab469cd82fdeb997263c3,0x111d4ebb6ecd7dbaf4e7cb8f0df971e4c382f5fb9ab4e8cd,0xea744cb8f0dfbb6ecd7dbaf4e782fdeb9ab469cd971e4c3,0xea24ebb6ecd7cb8f0dfdbaf4e782f5fb9971e4c3ab469cd,0x11273adba75e7ab4e8cd97263c3cb8f0dfbb6ecd782fdeb9,0x13a23adba75e797263c3ab4e8cdbb6ecd7cb8f0df82f5fb9,0xea744cb871dfab469cd82fdeb9dbaf4e7bb6ecd797263c3,0xea24ebb66dd7971e4c382f5fb9dbaf4e7cb8f0dfab4e8cd,0x139d44cb871df82fdeb9ab469cdbb6ecd7dbaf4e7971e4c3,0x111d4ebb66dd782f5fb9971e4c3cb8f0dfdbaf4e7ab469cd,0x111d4eab4e8cddba75e797263c3cb871df82fdeb9bb6ecd7,0x139d4497263c3dba75e7ab4e8cdbb66dd782f5fb9cb8f0df,0xea24eab469cdcb871df82fdeb9dba75e797263c3bb6ecd7,0xea744971e4c3bb66dd782f5fb9dba75e7ab4e8cdcb8f0df,0x13a23a82fdeb9cb871dfab469cdbb66dd7971e4c3dbaf4e7,0x11273a82f5fb9bb66dd7971e4c3cb871dfab469cddbaf4e7,0xea24eab4e8cd97263c3dba75e782fdeb9cb871dfbb66dd7,0xea74497263c3ab4e8cddba75e782f5fb9bb66dd7cb871df,0x111d4eab469cd82fdeb9cb871df97263c3dba75e7bb66dd7,0x139d44971e4c382f5fb9bb66dd7ab4e8cddba75e7cb871df,0x11273a82fdeb9ab469cdcb871df971e4c3bb66dd7dba75e7,0x13a23a82f5fb9971e4c3bb66dd7ab469cdcb871dfdba75e7,0xb9012d9af467c98f05fb96ec576ed18ab529919d3660a8f,0x81712d9af467b96ec57c98f05f529919d6ed18ab3654c0f,0xb8920c98f05fd9af467b96ec576ec5a2b3660a8f529919d,0x8092eb96ec57d9af467c98f05f528d31d3654c0f6ed18ab,0x49720c98f05fb96ec57d9af4673660a8f6ec5a2b528d31d,0x4902eb96ec57c98f05fd9af4673654c0f528d31d6ec5a2b,0x81712d9a35e76ed18ab529919dc98f05fb96ec573660a8f,0xb9012d9a35e7529919d6ed18abb96ec57c98f05f3654c0f]
private def slotsDataPage1 : Array Nat := #[0x49720c9831df6ec5a2b3660a8fd9af467b96ec57529919d,0x4902eb962dd7528d31d3654c0fd9af467c98f05f6ed18ab,0xb8920c9831df3660a8f6ec5a2bb96ec57d9af467528d31d,0x8092eb962dd73654c0f528d31dc98f05fd9af4676ec5a2b,0x8092e6ed18abd9a35e7529919dc9831df3660a8fb96ec57,0xb8920529919dd9a35e76ed18abb962dd73654c0fc98f05f,0x4902e6ec5a2bc9831df3660a8fd9a35e7529919db96ec57,0x49720528d31db962dd73654c0fd9a35e76ed18abc98f05f,0xb90123660a8fc9831df6ec5a2bb962dd7528d31dd9af467,0x817123654c0fb962dd7528d31dc9831df6ec5a2bd9af467,0x4902e6ed18ab529919dd9a35e73660a8fc9831dfb962dd7,0x49720529919d6ed18abd9a35e73654c0fb962dd7c9831df,0x8092e6ec5a2b3660a8fc9831df529919dd9a35e7b962dd7,0xb8920528d31d3654c0fb962dd76ed18abd9a35e7c9831df,0x817123660a8f6ec5a2bc9831df528d31db962dd7d9a35e7,0xb90123654c0f528d31db962dd76ec5a2bc9831dfd9a35e7,0xb4f84d5a7467a94e7cd95262c36cd17ab509909d1a28381,0x7d684d5a746795262c3a94e7cd509909d6cd17ab1a1c501,0xb421fa94e7cdd5a746795262c36cbda2b1a28381509909d,0x7c22d95262c3d5a7467a94e7cd508531d1a1c5016cd17ab,0x1169fa94e7cd95262c3d5a74671a283816cbda2b508531d,0x10fad95262c3a94e7cdd5a74671a1c501508531d6cbda2b,0x7d684d5a34e76cd17ab509909da94e7cd95262c31a28381,0xb4f84d5a34e7509909d6cd17ab95262c3a94e7cd1a1c501,0x1169fa93e9cd6cbda2b1a28381d5a746795262c3509909d,0x10fad95164c3508531d1a1c501d5a7467a94e7cd6cd17ab,0xb421fa93e9cd1a283816cbda2b95262c3d5a7467508531d,0x7c22d95164c31a1c501508531da94e7cdd5a74676cbda2b,0x7c22d6cd17abd5a34e7509909da93e9cd1a2838195262c3,0xb421f509909dd5a34e76cd17ab95164c31a1c501a94e7cd,0x10fad6cbda2ba93e9cd1a28381d5a34e7509909d95262c3,0x1169f508531d95164c31a1c501d5a34e76cd17aba94e7cd]
private def slotsDataPage2 : Array Nat := #[0xb4f841a28381a93e9cd6cbda2b95164c3508531dd5a7467,0x7d6841a1c50195164c3508531da93e9cd6cbda2bd5a7467,0x10fad6cd17ab509909dd5a34e71a28381a93e9cd95164c3,0x1169f509909d6cd17abd5a34e71a1c50195164c3a93e9cd,0x7c22d6cbda2b1a28381a93e9cd509909dd5a34e795164c3,0xb421f508531d1a1c50195164c36cd17abd5a34e7a93e9cd,0x7d6841a283816cbda2ba93e9cd508531d95164c3d5a34e7,0xb4f841a1c501508531d95164c36cbda2ba93e9cdd5a34e7,0xb0883c58705fa5467cd80fddb966c57ab346098f1828281,0x45603c58705f80fddb9a5467cd346098f66c57ab1814501,0xb0191a5467cdc58705f80fddb966bd8ab1828281346098f,0x441ac80fddb9c58705fa5467cd344cc0f181450166c57ab,0xd611a5467cd80fddb9c58705f182828166bd8ab344cc0f,0xc8ac80fddb9a5467cdc58705f1814501344cc0f66bd8ab,0x45603c5830df66c57ab346098fa5467cd80fddb91828281,0xb0883c5830df346098f66c57ab80fddb9a5467cd1814501,0xd611a53e8cd66bd8ab1828281c58705f80fddb9346098f,0xc8ac80edfb9344cc0f1814501c58705fa5467cd66c57ab,0xb0191a53e8cd182828166bd8ab80fddb9c58705f344cc0f,0x441ac80edfb91814501344cc0fa5467cdc58705f66bd8ab,0x441ac66c57abc5830df346098fa53e8cd182828180fddb9,0xb0191346098fc5830df66c57ab80edfb91814501a5467cd,0xc8ac66bd8aba53e8cd1828281c5830df346098f80fddb9,0xd611344cc0f80edfb91814501c5830df66c57aba5467cd,0xb08831828281a53e8cd66bd8ab80edfb9344cc0fc58705f,0x45603181450180edfb9344cc0fa53e8cd66bd8abc58705f,0xc8ac66c57ab346098fc5830df1828281a53e8cd80edfb9,0xd611346098f66c57abc5830df181450180edfb9a53e8cd,0x441ac66bd8ab1828281a53e8cd346098fc5830df80edfb9,0xb0191344cc0f181450180edfb966c57abc5830dfa53e8cd,0x45603182828166bd8aba53e8cd344cc0f80edfb9c5830df,0xb08831814501344cc0f80edfb966bd8aba53e8cdc5830df]
private def slotsDataPage3 : Array Nat := #[0x78802b566c57911e2c37cf5db94a8d09d2e5498f121c281,0x40f02b566c577cf5db9911e2c32e5498f4a8d09d1214381,0x78110911e2c3b566c577cf5db94a8519d121c2812e5498f,0x4011e7cf5db9b566c57911e2c32e4ca8f12143814a8d09d,0x8f10911e2c37cf5db9b566c57121c2814a8519d2e4ca8f,0x881e7cf5db9911e2c3b566c5712143812e4ca8f4a8519d,0x40f02b562cd74a8d09d2e5498f911e2c37cf5db9121c281,0x78802b562cd72e5498f4a8d09d7cf5db9911e2c31214381,0x8f1091163c34a8519d121c281b566c577cf5db92e5498f,0x881e7cedeb92e4ca8f1214381b566c57911e2c34a8d09d,0x7811091163c3121c2814a8519d7cf5db9b566c572e4ca8f,0x4011e7cedeb912143812e4ca8f911e2c3b566c574a8519d,0x4011e4a8d09db562cd72e5498f91163c3121c2817cf5db9,0x781102e5498fb562cd74a8d09d7cedeb91214381911e2c3,0x881e4a8519d91163c3121c281b562cd72e5498f7cf5db9,0x8f102e4ca8f7cedeb91214381b562cd74a8d09d911e2c3,0x78802121c28191163c34a8519d7cedeb92e4ca8fb566c57,0x40f0212143817cedeb92e4ca8f91163c34a8519db566c57,0x881e4a8d09d2e5498fb562cd7121c28191163c37cedeb9,0x8f102e5498f4a8d09db562cd712143817cedeb991163c3,0x4011e4a8519d121c28191163c32e5498fb562cd77cedeb9,0x781102e4ca8f12143817cedeb94a8d09db562cd791163c3,0x40f02121c2814a8519d91163c32e4ca8f7cedeb9b562cd7,0x7880212143812e4ca8f7cedeb94a8519d91163c3b562cd7]
private def slotsDataPages : Array (Array Nat) := #[slotsDataPage0,slotsDataPage1,slotsDataPage2,slotsDataPage3]
private def slotsDataGet (i : Nat) : Nat := ((slotsDataPages[i/32]?.getD #[])[i%32]?).getD 0

def slots (f : Fin 5) (p : Fin 24) : Nat := slotsDataGet (24*f.val+p.val)

/-- Lay out the physically corresponding parent masks in the raw child's order. -/
private def gather (z : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, word => ((maskFrom z (word%128))%(2^32)) ||| ((gather z n (word >>> 7)) <<< 32)

private theorem gather_bit (z word count k l : Nat) (inRange : k<count) (small : l<32) :
    (gather z count word).testBit (32*k+l)=(maskFrom z ((word >>> (7*k))%128)).testBit l := by
  induction count generalizing word k with
  | zero => omega
  | succ count ih =>
    cases k with
    | zero =>
      simp only [gather,Nat.mul_zero,Nat.zero_add,Nat.testBit_or,Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft,Nat.shiftRight_zero,small,show ¬l≥32 by omega,decide_true,
        decide_false,Bool.true_and,Bool.false_and,Bool.or_false]
    | succ k =>
      have hi : ¬32*(k+1)+l<32 := by omega
      have lo : 32*(k+1)+l≥32 := by omega
      have sub : 32*(k+1)+l-32=32*k+l := by omega
      simp only [gather,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
         hi,lo,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_or,sub]
      rw [ih (word >>> 7) k (by omega),←Nat.shiftRight_add,show 7+7*k=7*(k+1) by omega]

/-- Rows below 8776 have a still-free face, including every potential attachment. -/
def activeCell (i : Nat) : Bool :=
  let t : Fin 8777 := ⟨(i/3)%8777,Nat.mod_lt _ (by decide)⟩
  let j : Fin 5 := ⟨i%3,by omega⟩
  if t.val=0 ∨ occupied t.val ≤ j.val then true else
  let o:=tupleChild t.val j.val
  let r:=rawMasks (baseIndex (baseOf o))
  r &&& gather (codes t) 27 (slots j (orientation o)) == r

theorem supplies {t : Fin 8777} {j : Fin 5} (nzero : t.val≠0) (j3 : j.val<3)
    (inside : j.val<occupied t.val) (cell : activeCell (3*t.val+j.val)=true)
    (h : Fin 27) (l : Nat) (small : l<32)
    (yes : ((oriented (tupleChild t.val j.val)).mask h).testBit l=true) :
    (maskFrom (codes t) ((slots j (orientation (tupleChild t.val j.val)) >>>
      (7*(index (orientation (tupleChild t.val j.val)) h).val))%128)).testBit l=true := by
  let o:=tupleChild t.val j.val
  let hk:=index (orientation o) h
  have a : (3*t.val+j.val)/3=t.val := by omega
  have b : (3*t.val+j.val)%3=j.val := by omega
  have free : ¬occupied t.val≤j.val := by omega
  simp only [activeCell,a,b,Nat.mod_eq_of_lt t.isLt,Fin.eta,nzero,free,or_self,ite_false,beq_iff_eq] at cell
  have lhit : (rawMasks (baseIndex (baseOf o))).testBit (32*hk.val+l)=true := by
    change (((base (baseOf o)).mask hk).testBit l)=true at yes
    rw [base,raw_mask_eq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight] at yes
    simpa only [small,decide_true,Bool.true_and] using yes
  have bit := congrArg (fun v : Nat => v.testBit (32*hk.val+l)) cell
  change ((rawMasks (baseIndex (baseOf o))) &&& gather (codes t) 27 (slots j (orientation o))).testBit (32*hk.val+l)=_ at bit
  rw [Nat.testBit_and,lhit,Bool.true_and] at bit
  exact (gather_bit (codes t) _ 27 _ _ hk.isLt small).symm.trans bit

end ErdosGyarfas.Round7Proof.WidthFour.Clash.ParentFaces
