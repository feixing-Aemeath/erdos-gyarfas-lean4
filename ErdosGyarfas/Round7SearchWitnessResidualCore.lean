import ErdosGyarfas.Round7SearchWitnessLex
import ErdosGyarfas.Round7SearchWitnessGeometryData
import ErdosGyarfas.Round7SearchWitnessEndsCore

set_option Elab.async false

namespace ErdosGyarfas.Round7Search.Transfer.Residual
open Round5Proof.Models
open EndRules (Span splice rowUnit)

def jAt (i : Nat) : Fin 98 := ⟨(i/32+1)%98,Nat.mod_lt _ (by decide)⟩
def pAt (i : Nat) : Fin 33 := ⟨(i%32+1)%33,Nat.mod_lt _ (by decide)⟩
def merged (i : Nat) (r : Fin 720) :=
  mergeModel (Jshape (jAt i)) (Pshape (pAt i)) (lexPlacement r)

def Covered (i m : Nat) : Prop :=
  ∀ r : Fin 720, m.testBit r.val=true → ModelOutcome (merged i r)

def Required (i : Nat) : Prop := Covered i (Geometry.exceptionMask (jAt i).val (pAt i).val)

inductive Evidence where
  | cycle (xs : List Nat)
  | iso (target : Fin 98) (ren : List Nat)

def valid (g : Model) : Evidence → Bool
  | .cycle xs => goodCycle g xs
  | .iso t ren => goodIso 6 (keepFirst 6) g (Jshape t) ren

theorem valid_sound {g w} (ok : valid g w=true) : ModelOutcome g := by
  cases w with
  | cycle xs => exact Or.inl ⟨xs,ok⟩
  | iso t ren => exact Or.inr ⟨t,ren,ok⟩

abbrev Entry := Fin 720 × Evidence
def ranks : List Entry → Nat
  | [] => 0
  | e::es => 2^e.1.val ||| ranks es

theorem batch (i : Nat) (es : List Entry)
    (ok : es.all (fun e => valid (merged i e.1) e.2)=true) : Covered i (ranks es) := by
  intro r h
  induction es with
  | nil => simp [ranks] at h
  | cons e es ih =>
    have both := Bool.and_eq_true_iff.mp ok
    rw [ranks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with head|tail
    · have eq : e.1=r := by
        apply Fin.ext
        simpa [Nat.testBit_two_pow,eq_comm] using head
      exact eq ▸ valid_sound both.1
    · exact ih both.2 tail

theorem union {i a b} (l : Covered i a) (r : Covered i b) : Covered i (a ||| b) := by
  intro v h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (l v) (r v)

theorem emptySpan (start n : Nat)
    (ok : (List.range n).all (fun d => Geometry.exceptionMask (jAt (start+d)).val (pAt (start+d)).val == 0)=true) :
    Span Required start (start+n) := by
  intro i lo hi r h
  have hd : i-start<n := by omega
  have hz := beq_iff_eq.mp (List.all_eq_true.mp ok (i-start) (List.mem_range.mpr hd))
  have hi' : start+(i-start)=i := by omega
  rw [hi'] at hz
  change (Geometry.exceptionMask (jAt i).val (pAt i).val).testBit r.val=true at h
  simp [hz] at h

end ErdosGyarfas.Round7Search.Transfer.Residual
