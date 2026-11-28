import ErdosGyarfas.Round7TW4ForgetGeometry
import ErdosGyarfas.Round7TW4ForgetRows

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget.Fast

open Positive Operations FullCatalogue Renaming Decomposition

/-- Scalar inputs shared by the 27 shape checks for a single positive row. -/
structure Inputs where
  row : Nat
  sourceCodes : Nat
  targetMasks : Nat
  permutation : Nat
  projection : Nat
  spokes : Nat
deriving DecidableEq

def prepare (r : Nat) : Inputs :=
  let o := outputId r
  ⟨r,codes (tupleId r),RootCatalogue.rawMasks (Clash.baseIndex (baseOf o)),
    permWord (orientation o),projectionWord (hole r),starWord (hole r) (edgeMask r)⟩

private def gain (a b : Nat) := if b=2 then a <<< 1 else if b=4 then a <<< 2 else if b=1 then a else 0

private theorem gain_bit {a b l} (bound : l<32) (hit : (gain a b).testBit l=true) :
    (convolution a b).testBit l=true := by
  apply convolution_spec.mpr
  unfold gain at hit
  split at hit
  · next hb =>
    obtain ⟨low,source⟩ := Bool.and_eq_true_iff.mp ((Nat.testBit_shiftLeft ..).symm.trans hit)
    have h : 1≤l := of_decide_eq_true low
    exact ⟨l-1,1,by omega,by decide,source,hb ▸ (by decide),by omega⟩
  · split at hit
    · next hb =>
      obtain ⟨low,source⟩ := Bool.and_eq_true_iff.mp ((Nat.testBit_shiftLeft ..).symm.trans hit)
      have h : 2≤l := of_decide_eq_true low
      exact ⟨l-2,2,by omega,by decide,source,hb ▸ (by decide),by omega⟩
    · split at hit
      · next hb => exact ⟨l,0,bound,by decide,hit,hb ▸ (by decide),by omega⟩
      · simp at hit

private def supply (c : Inputs) (h : Fin 111) : List (Fin 111 × Fin 111) → Nat
  | [] => maskFrom c.sourceCodes h.val ||| starField c.spokes h.val
  | (i,j)::xs =>
    let tail := supply c h xs
    if Incidence.code i.val j.val=h.val+2 then
      gain (maskFrom c.sourceCodes i.val) (starField c.spokes j.val) ||| tail else tail

private theorem supply_bit (r : Nat) (h : Fin 111) (xs : List (Fin 111 × Fin 111)) {l} (hl : l<32)
    (hit : (supply (prepare r) h xs).testBit l=true) :
    (supplied lookup5 (plain (tupleId r)) (starAt (hole r) (edgeMask r)) h xs).testBit l=true := by
  induction xs with
  | nil => simpa only [supply,prepare,star_eq,supplied,plain] using hit
  | cons pair xs ih =>
    obtain ⟨i,j⟩ := pair
    simp only [supply,prepare,star_eq] at hit
    rw [supplied,show lookup5.forest i j h = decide (Incidence.code i.val j.val=h.val+2) from rfl]
    by_cases ok : Incidence.code i.val j.val=h.val+2
    · simp only [ok,decide_true,ite_true,Nat.testBit_or,Bool.or_eq_true_iff] at hit ⊢
      exact hit.imp (gain_bit hl) ih
    · simp only [ok,ite_false] at hit
      simp only [ok,decide_false,Bool.false_eq_true,ite_false]
      exact ih hit

private def atSlot (c : Inputs) (h : Fin 27) (b : Bool) :=
  let i : Fin 111 := ⟨slot c.projection h.val b,Nat.mod_lt _ (by decide)⟩
  supply c i (take c.row i)

private def need (c : Inputs) (h : Fin 27) :=
  (c.targetMasks >>> (32*targetSlot c.permutation h.val)) % (2^32)

private theorem need_eq (r : Nat) (h : Fin 27) :
    need (prepare r) h=((oriented (outputId r)).mask h) := by
  simp only [need,prepare,targetSlot_eq]
  rfl

private theorem cooked_bit (r : Nat) (h : Fin 27) {l} (hl : l<32)
    (hit : (atSlot (prepare r) h false ||| atSlot (prepare r) h true).testBit l=true) :
    ((projectAt (hole r) (joined r)).mask h).testBit l=true := by
  have one (b : Bool) (e : (atSlot (prepare r) h b).testBit l=true) :
      ((joined r).mask (act (place (hole r)) (unproject h b))).testBit l=true := by
    have eq : (⟨slot (projectionWord (hole r)) h.val b,Nat.mod_lt _ (by decide)⟩ : Fin 111)=
        act (place (hole r)) (unproject h b) := Fin.ext (slot_eq _ _ _)
    change (supply (prepare r) _ (take r _)).testBit l=true at e
    have certified := supply_bit r _ _ hl e
    simpa only [prepare,eq,joined] using certified
  rw [projectAt,projectState,push,inv_inv,Nat.testBit_or,Bool.or_eq_true_iff]
  exact (Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans hit)).imp (one false) (one true)

/-- The fast checker uses at most a two-position shift for every product with a star. -/
def check (c : Inputs) (i : Nat) : Bool :=
  let h : Fin 27 := ⟨i%27,Nat.mod_lt _ (by decide)⟩
  let target := need c h
  target==0 || subsetBits target (atSlot c h false ||| atSlot c h true)

def PositiveSound (r : Nat) : Prop :=
  ∀ {n H K C I J}, @Realizes n 5 111 H C I shape5 (profile (tupleId r)) →
    Realizes K C J shape5 (starAt (hole r) (edgeMask r)) →
    Clean C I H → Clean C J K → Disjoint I J →
    Realizes (union H K) (C ∘ remain (hole r)) (fun z => z=C (hole r) ∨ I z ∨ J z)
      shape4 (oriented (outputId r))

theorem checked_sound (r : Nat) (c : Inputs) (same : prepare r=c)
    (degrees : Clash.Span (cell r) 0 4) (masks : Clash.Span (check c) 0 27) : PositiveSound r := by
  subst c
  intro n H K C I J lhs rhs cl cr apart
  have combined : Realizes (union H K) C (fun z => I z ∨ J z) shape5 (joined r) :=
    join_sound lookup5 (plain_of_profile lhs) rhs cl cr apart (take r)
      (fun _ => Nat.le_refl _) (fun _ => by simp [joined,subsetBits])
  have clean : Clean C (fun z => I z ∨ J z) (union H K) := by
    refine ⟨cl.injective,fun z e => e.elim (cl.separate z) (cr.separate z),?_⟩
    intro a b e
    rcases adj_union.mp e with a|b
    · exact (cl.supports _ _ a).imp (Or.imp_right Or.inl) (Or.imp_right Or.inl)
    · exact (cr.supports _ _ b).imp (Or.imp_right Or.inr) (Or.imp_right Or.inr)
  apply weaken_sound (projectAt_sound (hole r) combined clean)
  · intro i
    have yes := degrees i.val (by omega) i.isLt
    simp only [cell, i.isLt, dite_true, Fin.eta] at yes
    exact of_decide_eq_true yes
  · intro h l hl hit
    have yes := masks h.val (by omega) h.isLt
    simp only [check,Nat.mod_eq_of_lt h.isLt,Fin.eta,need_eq,Bool.or_eq_true_iff,beq_iff_eq] at yes
    rcases yes with zero|inc
    · simp [zero] at hit
    · exact cooked_bit r h hl (subsetBits_bit inc l hit)

theorem at_row {i} (q : PositiveSound (entry i)) : ∀ j, i≤j → j<i+1 → PositiveSound (entry j) := by
  intro j l u
  exact (show i=j by omega) ▸ q

theorem cut {a c} (b : Nat)
    (first : ∀ j, a≤j → j<b → PositiveSound (entry j))
    (rest : ∀ j, b≤j → j<c → PositiveSound (entry j)) :
    ∀ j, a≤j → j<c → PositiveSound (entry j) :=
  fun i lo hi => (Nat.lt_or_ge i b).elim (fun x => first i lo x) (fun x => rest i x hi)

end ErdosGyarfas.Round7Proof.WidthFour.Forget.Fast
