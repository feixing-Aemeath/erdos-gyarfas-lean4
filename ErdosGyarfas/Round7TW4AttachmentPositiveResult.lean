import ErdosGyarfas.Round7TW4AttachmentPositiveSound

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

open FullCatalogue Renaming Decomposition AssemblyBase

/-- Every positive attachment yields its catalogue state in the certified labeling. -/
theorem checked_realizes
    (checked : Range 0 27008) (degreeTable : Clash.Span degreeOK 0 27008)
    (sourceTable : Clash.Span sourceCheck 0 (120*111))
    (baseTable : Clash.Span baseCheck 0 (1672*29))
    (permTable : Clash.Span permCheck 0 (120*111))
    (ruleTable : Clash.Span scalarOK 0 9890)
    (profileMask : ∀ (t : Fin 8777) (h : Fin 111), (profile t).mask h=(plain t).mask h) {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (i : Nat) (hi : i<27008) (lhs : Realizes H C I shape5 (profile (parent i)))
    (rhs : Realizes K C J shape5 (faceLift (face i) (oriented (child i))))
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) :
    Keeps (parent i) (face i) (dest i) (inv (twist i)) ∧
      Realizes (union H K) (C ∘ label (inv (twist i))) (fun z => I z ∨ J z) shape5 (profile (dest i)) := by
  obtain ⟨tags,cells⟩ := checked i (Nat.zero_le _) hi
  have degrees (j : Fin 5) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (degreeTable i (Nat.zero_le _) hi) j (List.mem_finRange _))
  refine ⟨fun j => of_decide_eq_true (degrees j).2,?_⟩
  have given := join_realizes (plain_of_profile lhs) rhs cl cr away (context i tags)
    (fun _ => rfl) (right_mask sourceTable baseTable i tags)
    (target_mask permTable i tags) (fun j => of_decide_eq_true (degrees j).1) ruleTable cells
  have separate (j) : ¬(I (C j) ∨ J (C j)) := fun h =>
    h.elim (fun a => cl.separate _ a ⟨j,rfl⟩) (fun a => cr.separate _ a ⟨j,rfl⟩)
  have real := push_sound (twist i) given cl.injective separate
  rw [push_inv] at real
  exact ⟨real.degree,fun h l hl bit => real.paths _ _ hl (profileMask _ _ ▸ bit)⟩

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
