import ErdosGyarfas.Round7TW4AttachmentCover

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open Clash

def blockMask (left block : Nat) := (classBitmap left >>> (16*block)) % (2^16)

def unionBlock (rightStart bits slot : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if bits.testBit k then carrier (rightStart+k) slot else 0) ||| unionBlock rightStart bits slot k

theorem memberBlock {rightStart bits slot k j o : Nat} (bound : j<k)
    (edge : bits.testBit j=true) (mem : (carrier (rightStart+j) slot).testBit o=true) :
    (unionBlock rightStart bits slot k).testBit o=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [unionBlock,Nat.testBit_or,Bool.or_eq_true_iff]
    by_cases eq : j=k
    · subst j
      exact .inl (by simpa [edge] using mem)
    · exact .inr (ih (by omega))

def neighborsCheck (i : Nat) : Bool :=
  let left := i/80
  let block := (i/4)%20
  let slot := i%4
  let bits := blockMask left block
  bits==0 || (let v := unionBlock (16*block) bits slot 16; v &&& allowed left slot == v)

theorem neighbors_sound {left right slot o : Nat} (hr : right<314) (hs : slot<4)
    (edge : (classBitmap left).testBit right=true) (mem : (carrier right slot).testBit o=true)
    (check : neighborsCheck (80*left+4*(right/16)+slot)=true) :
    (allowed left slot).testBit o=true := by
  let b := right/16
  have eq : 16*b+right%16=right := by dsimp [b]; omega
  have bit : (blockMask left b).testBit (right%16)=true := by
    unfold blockMask
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simpa only [Nat.mod_lt _ (by decide : 0<16),decide_true,Bool.true_and,eq] using edge
  have nz : blockMask left b≠0 := by
    intro emp
    simp [emp] at bit
  have a : (80*left+4*b+slot)/80=left := by dsimp [b]; omega
  have c : ((80*left+4*b+slot)/4)%20=b := by dsimp [b]; omega
  have d : (80*left+4*b+slot)%4=slot := by omega
  change neighborsCheck (80*left+4*b+slot)=true at check
  simp only [neighborsCheck,a,c,d,beq_iff_eq,Bool.or_eq_true_iff] at check
  rcases check with empty|sub
  · exact False.elim (nz empty)
  · have mh := memberBlock (k:=16) (j:=right%16) (Nat.mod_lt _ (by decide)) bit (eq.symm ▸ mem)
    have h := congrArg (fun x : Nat => x.testBit o) sub
    simpa only [Nat.testBit_and,mh,Bool.true_and] using h


end ErdosGyarfas.Round7Proof.WidthFour.Attachment
