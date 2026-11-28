import ErdosGyarfas.Round7TW4AttachmentCertified
import ErdosGyarfas.Round7TW4AttachmentCandidates
import ErdosGyarfas.Round7TW4ParentFaceBridge
import ErdosGyarfas.Round7TW4Part3Cycles
import ErdosGyarfas.Round7TW4Location
import ErdosGyarfas.Round7TW4FirstAttach
import ErdosGyarfas.Round7TW4EmptyAttach

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open AssemblyBase Decomposition FullCatalogue Renaming

/-- Attaching any oriented child at any free face either gives a forbidden cycle
or realizes a catalogue state with the required occupied faces. -/
theorem all : AssemblyBase.Attaches := by
  intro n H K C I J t f o stage free lhs rhs4 cr4 rhs cl cr away
  by_cases empty : o=0
  · subst o
    exact Or.inr (EmptyAttach.attach t f lhs rhs)
  by_cases zero : t=0
  · subst t
    exact FirstAttach.attach f o empty lhs rhs4 cr4 cr
  have tn : t.val≠0 := fun e => zero (Fin.ext e)
  have onz : o.val≠0 := fun e => empty (Fin.ext e)
  have cap : t.val<8776 := by
    by_cases h : t.val<8776
    · exact h
    · simp [layer,tn,show ¬t.val<1672 by omega,show ¬t.val<8519 by omega,h] at stage
  have fresh : occupied t.val≤f.val := by simpa only [layer,occupied,tn,ite_false,cap,ite_true] using free
  rcases Clash.ParentFaces.compatible_or_cycle t f o tn cap fresh lhs rhs cl cr away with agree|hit
  · have mem := ledger_member o onz tn cap fresh agree
    rcases Location.address tn cap mem with ⟨i,hi,te,fe,oe⟩|⟨i,hi,te,fe,oe⟩
    · subst t; subst f; subst o
      exact .inl (cycleOfListedAttachment i hi lhs rhs cl cr away)
    · subst t; subst f; subst o
      exact .inr ⟨_,_,Positive.realizes i hi lhs rhs cl cr away⟩
  · exact .inl hit

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
