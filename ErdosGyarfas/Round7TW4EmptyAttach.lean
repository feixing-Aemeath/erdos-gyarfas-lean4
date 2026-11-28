import ErdosGyarfas.Round7TW4AssemblyBase

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.EmptyAttach

open Decomposition FullCatalogue Renaming AssemblyBase

private theorem cap {a b c d : Nat} (unionBound : c≤a+b) (zero : min 3 a≤0)
    (positive : min 3 b≤d) : min 3 c≤d := by omega

/-- A piece with isolated terminals can be added on the left of a realized bag. -/
theorem zero_left {n} {H K : SimpleGraphFin n} {B : Fin 5 → Fin n} {I J : Fin n → Prop} {s}
    (leftZero : ∀ i : Fin 5, min 3 (H.degree (B i))≤0)
    (right : @Realizes n 5 111 K B J shape5 s) :
    Realizes (union H K) B (fun z => I z ∨ J z) shape5 s := by
  refine ⟨fun i => cap (degree_union_le H K _) (leftZero i) (right.degree i),?_⟩
  intro h l hl bit
  exact ((right.paths h l hl bit).mapGraph (fun _ _ e => adj_union.mpr (.inr e))).interior_mono
    (fun _ => Or.inr)

private theorem lift0 : ∀ i, (faceLift 0 (oriented 0)).deg i=0 := by decide +kernel
private theorem lift1 : ∀ i, (faceLift 1 (oriented 0)).deg i=0 := by decide +kernel
private theorem lift2 : ∀ i, (faceLift 2 (oriented 0)).deg i=0 := by decide +kernel
private theorem lift3 : ∀ i, (faceLift 3 (oriented 0)).deg i=0 := by decide +kernel
private theorem lift4 : ∀ i, (faceLift 4 (oriented 0)).deg i=0 := by decide +kernel

private theorem zeroDegree (f i : Fin 5) : (faceLift f (oriented 0)).deg i=0 := by
  match f with
  | 0 => exact lift0 i
  | 1 => exact lift1 i
  | 2 => exact lift2 i
  | 3 => exact lift3 i
  | 4 => exact lift4 i

private theorem identityLabel : ∀ i, label 0 i=i := by decide +kernel

/-- The empty oriented incoming state preserves the parent's five-terminal profile
and its occupied slots, including when the incoming graph has interior vertices. -/
theorem attach {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (t : Fin 8777) (f : Fin 5) (left : Realizes H C I shape5 (profile t))
    (right : Realizes K C J shape5 (faceLift f (oriented 0))) :
    ∃ (u : Fin 8777) (q : Fin 120), Keeps t f u q ∧
      Realizes (union H K) (C ∘ label q) (fun z => I z ∨ J z) shape5 (profile u) := by
  refine ⟨t,0,fun j hj => Or.inl (by simpa only [identityLabel] using hj),?_⟩
  have same : C ∘ label 0=C := funext (fun j => congrArg C (identityLabel j))
  rw [same]
  refine ⟨fun i => ?_,?_⟩
  · have bound := right.degree i
    rw [zeroDegree] at bound
    exact cap (Nat.add_comm _ _ ▸ degree_union_le H K _) bound (left.degree i)
  · intro h l hl bit
    exact ((left.paths h l hl bit).mapGraph (fun _ _ e => adj_union.mpr (.inl e))).interior_mono
      (fun _ => Or.inl)

end ErdosGyarfas.Round7Proof.WidthFour.EmptyAttach
