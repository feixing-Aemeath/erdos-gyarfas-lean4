import ErdosGyarfas.Round7TW4Profiles
import ErdosGyarfas.Round7TW4Clash

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
open FullCatalogue

/-- Repeat a bit pattern at equally spaced intervals by repeated doubling. -/
def copies (w v : Nat) : Nat → Nat
  | 0 => v
  | n+1 => let z := copies w v n; z ||| (z <<< (w*2^n))

private theorem copies_on {w v b} (hit : v.testBit b=true)
    (n : Nat) {i : Nat} (hi : i<2^n) : (copies w v n).testBit (i*w+b)=true := by
  induction n generalizing i with
  | zero =>
    have iz : i=0 := by simpa using hi
    simpa [copies,iz] using hit
  | succ n ih =>
    rw [copies,Nat.testBit_or,Bool.or_eq_true_iff]
    by_cases lo : i<2^n
    · exact .inl (ih lo)
    · right
      let j := i-2^n
      have ij : i=2^n+j := by dsimp [j]; omega
      have hj : j<2^n := by dsimp [j]; rw [Nat.pow_succ] at hi; omega
      have eq : i*w+b=(w*2^n)+(j*w+b) := by rw [ij,Nat.add_mul,Nat.mul_comm w]; omega
      rw [eq,Nat.testBit_shiftLeft]
      simp [ih hj]

def spreadStep (w d n x : Nat) : Nat :=
  (x ||| (x <<< ((w-1)*d))) &&& (copies (w*d) (2^d-1) n)

private theorem step_on {w d n t x src out} (hd : 0<d)
    (hr : t/d<2^n) (dst : out=(t/d)*(w*d)+(t%d))
    (order : out=src ∨ out=(w-1)*d+src) (hit : x.testBit src=true) :
    (spreadStep w d n x).testBit out=true := by
  rw [spreadStep,Nat.testBit_and,Bool.and_eq_true_iff]
  constructor
  · rw [Nat.testBit_or,Bool.or_eq_true_iff]
    rcases order with e|e
    · exact .inl (e.symm ▸ hit)
    · right; rw [e,Nat.testBit_shiftLeft]; simp [hit]
  · rw [dst]
    apply copies_on _ n hr
    simp [Nat.mod_lt _ hd]

def spread (x : Nat) : Nat :=
  (spreadStep 32 1 14 (spreadStep 32 2 13 (spreadStep 32 4 12 (spreadStep 32 8 11 (spreadStep 32 16 10 (spreadStep 32 32 9 (spreadStep 32 64 8 (spreadStep 32 128 7 (spreadStep 32 256 6 (spreadStep 32 512 5 (spreadStep 32 1024 4 (spreadStep 32 2048 3 (spreadStep 32 4096 2 (spreadStep 32 8192 1 x))))))))))))))

private theorem spread_on (x : Nat) (t : Fin 8777) (hit : x.testBit t.val=true) :
    (spread x).testBit (32*t.val)=true := by
  have ht := t.isLt
  unfold spread
  apply step_on (t:=t.val) (src:=(t.val/2*64+t.val%2)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/4*128+t.val%4)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/8*256+t.val%8)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/16*512+t.val%16)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/32*1024+t.val%32)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/64*2048+t.val%64)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/128*4096+t.val%128)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/256*8192+t.val%256)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/512*16384+t.val%512)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/1024*32768+t.val%1024)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/2048*65536+t.val%2048)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/4096*131072+t.val%4096)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=(t.val/8192*262144+t.val%8192)) (by decide) (by omega) (by omega) (by omega)
  apply step_on (t:=t.val) (src:=t.val) (by decide) (by omega) (by omega) (by omega)
  exact hit

/-- The same critical length information, with one 32-bit cell per tuple. -/
def wordCovers (z : Nat) (h : Fin 111) (a : Fin 8) : Bool :=
  let w := spread (featureColumn h a) <<< (featureLength a).val
  w &&& z == w

theorem word_on {z h a} (ok : wordCovers z h a=true) (t : Fin 8777)
    (hit : (featureColumn h a).testBit t.val=true) :
    ((z >>> (32*t.val))%2^32).testBit (featureLength a).val=true := by
  have le := (featureLength a).isLt
  have bit := spread_on _ t hit
  have shifted : (spread (featureColumn h a) <<< (featureLength a).val).testBit
      (32*t.val+(featureLength a).val)=true := by rw [Nat.testBit_shiftLeft]; simp [bit]
  have eq := congrArg (fun (v : Nat) => v.testBit (32*t.val+(featureLength a).val)) (beq_iff_eq.mp ok)
  rw [Nat.testBit_and,shifted] at eq
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true le,Bool.true_and,Nat.testBit_shiftRight] using eq

end ErdosGyarfas.Round7Proof.WidthFour.ProfileBridge
