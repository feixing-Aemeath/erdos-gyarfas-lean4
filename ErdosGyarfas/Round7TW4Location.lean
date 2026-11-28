import ErdosGyarfas.Round7TW4PartAddress0
import ErdosGyarfas.Round7TW4PartAddress150
import ErdosGyarfas.Round7TW4PartAddress17000

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Location

open Clash

private theorem allAddress (i : Nat) (bound : i<43880) : addressCell i=true := by
  by_cases cut0 : i<150
  · have ok := checked0 (i-0) (Nat.zero_le _) (by omega)
    change addressCell (0+(i-0))=true at ok
    exact (show 0+(i-0)=i by omega) ▸ ok
  by_cases cut150 : i<17000
  · have ok := checked150 (i-150) (Nat.zero_le _) (by omega)
    change addressCell (150+(i-150))=true at ok
    exact (show 150+(i-150)=i by omega) ▸ ok
  have ok := checked17000 (i-17000) (Nat.zero_le _) (by omega)
  change addressCell (17000+(i-17000))=true at ok
  exact (show 17000+(i-17000)=i by omega) ▸ ok

/-- Every member of a nonempty parent's ledger has a concrete checked row at exactly these coordinates. -/
theorem address {t : Fin 8777} {f : Fin 5} {o : Fin 30638} (nz : t.val≠0) (free : t.val<8776)
    (mem : (ledgerChildren t.val f.val).testBit o.val=true) :
    (∃ i, i<33308 ∧ negativeParent i=t ∧ negativeFace i=f ∧ negativeChild i=o) ∨
    ∃ i, i<27008 ∧ Positive.parent i=t ∧ Positive.face i=f ∧ Positive.child i=o :=
  resolve nz (allAddress _ (by omega)) mem

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Location
