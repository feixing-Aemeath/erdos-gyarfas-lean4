import ErdosGyarfas.Round7TW4Profiles
import ErdosGyarfas.Round7TW4Clash
import ErdosGyarfas.Round7TW4Operations

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open Decomposition FullCatalogue

/-- Packed scalar cycle witness. The two shape numbers use seven bits each,
and the two path-forest lengths use five bits each. -/
def decodeWitness (c : Nat) : Clash.Witness 111 :=
  ((⟨((c >>> 17) % 128)%111,Nat.mod_lt _ (by decide)⟩,
    ⟨(c >>> 5)%32,Nat.mod_lt _ (by decide)⟩),
   (⟨((c >>> 10)%128)%111,Nat.mod_lt _ (by decide)⟩,
    ⟨c%32,Nat.mod_lt _ (by decide)⟩))

/-- Use the certified five-terminal incidence table for the gluing check. -/
def checkCycle (s t : State 5 111) (c : Nat) : Bool :=
  let w := decodeWitness c
  (s.mask w.1.1).testBit w.1.2.val && (t.mask w.2.1).testBit w.2.2.val &&
    decide (Incidence.code w.1.1.val w.2.1.val=1) &&
    decide (Clash.goodLength (w.1.2.val+w.2.2.val))

theorem checkCycle_sound {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J s t}
    (lhs : Realizes H C I shape5 s) (rhs : Realizes K C J shape5 t)
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) (c : Nat)
    (ok : checkCycle s t c=true) : ∃ l, Clash.goodLength l ∧ (union H K).HasCycleOfLen l := by
  let w := decodeWitness c
  change (((s.mask w.1.1).testBit w.1.2.val && (t.mask w.2.1).testBit w.2.2.val &&
    decide (Incidence.code w.1.1.val w.2.1.val=1)) && _) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  apply Clash.witness_forces lhs rhs cl cr away w _ ok.1.1.2
  simp only [Clash.witnessOK,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨ok.1.1.1,?_⟩,ok.2⟩
  rw [Incidence.correct,ok.1.2]
  rfl

/-- Positive transition checks can request only the products needed for
the desired output, reusing every input mask for its own shape. -/
theorem checkJoin_sound {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J} {s t out : State 5 111}
    (lhs : Realizes H C I shape5 s) (rhs : Realizes K C J shape5 t)
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J)
    (take : Fin 111 → List (Fin 111 × Fin 111))
    (cap : ∀ i, min 3 ((s.deg i).val+(t.deg i).val) ≤ (out.deg i).val)
    (mask : ∀ h, Operations.subsetBits (out.mask h) (Operations.supplied Operations.lookup5 s t h (take h))=true) :
    Realizes (union H K) C (fun z => I z ∨ J z) shape5 out :=
  Operations.join_sound Operations.lookup5 lhs rhs cl cr away take cap mask

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
