import ErdosGyarfas.Round7TW4AttachmentTransfer
import ErdosGyarfas.Round7TW4AttachmentCarrierRanges
import ErdosGyarfas.Round7TW4AttachmentCoverRanges
import ErdosGyarfas.Round7TW4AttachmentNeighborsRanges

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

theorem ledger_member {t : Fin 8777} {f : Fin 5} (o : Fin 30638) (nz : o.val≠0)
    (start : t.val≠0) (cap : t.val<8776) (free : occupied t.val≤f.val)
    (agree : compatibleFaces t.val f.val o) : (ledgerChildren t.val f.val).testBit o.val=true := by
  apply compatible_member o nz start f.isLt free
  · exact rowCoverage_all _ (by omega) (by omega)
  · exact carrierCheck_all _ (Nat.zero_le _) o.isLt
  · intro j hj
    have jl : j<4 := by
      unfold occupied at hj
      split at hj <;> (first | omega | (split at hj <;> omega))
    have a : classAt (tupleChild t.val j) (f.val-1)<314 := Clash.traceClass_lt _
    have b : classAt o j<314 := Clash.traceClass_lt _
    exact neighborsCheck_all _ (Nat.zero_le _) (by omega)
  · exact fun j _ => Clash.traceClass_lt _
  · exact agree

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
