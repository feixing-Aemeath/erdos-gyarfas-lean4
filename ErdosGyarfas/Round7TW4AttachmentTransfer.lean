import ErdosGyarfas.Round7TW4AttachmentNeighbors

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment

open Clash

/-- All previously occupied faces agree with the proposed new face on a
three-terminal trace admitted by the compatibility catalogue. -/
def compatibleFaces (t f : Nat) (o : Fin 30638) : Prop :=
  ∀ j, j<occupied t →
    traceSurvives (orientedTrace (tupleChild t j) ⟨(f-1)%4,Nat.mod_lt _ (by decide)⟩)
      (orientedTrace o ⟨j%4,Nat.mod_lt _ (by decide)⟩)=true

private theorem range_mask_bit {n i : Nat} (pos : n≠0) (hi : i<n) (nz : i≠0) :
    (2^n-2).testBit i=true := by
  rw [Nat.testBit_two_pow_sub_succ (x:=1) (Nat.one_lt_two_pow pos)]
  have h : (1:Nat).testBit i=false :=
    Bool.eq_false_iff.mpr (fun yes => nz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp yes))
  simp [hi,h]

set_option exponentiation.threshold 30638 in
theorem nonemptyLabels_bit (o : Fin 30638) (nz : o.val≠0) :
    nonemptyLabels.testBit o.val=true := @range_mask_bit 30638 o.val (by decide) o.isLt nz

/-- This statement only needs a carrier certificate for the proposed child
and the neighborhood rows for the faces of the current tuple. -/
theorem compatible_member {t f : Nat} (o : Fin 30638) (nz : o.val≠0)
    (start : t≠0) (bound : f<5) (free : occupied t≤f)
    (row : rowCoverage (5*t+f)=true) (land : carrierCheck o.val=true)
    (neighbor : ∀ j, j<occupied t →
      neighborsCheck (80*classAt (tupleChild t j) (f-1)+4*(classAt o j/16)+j)=true)
    (clBound : ∀ j, j<occupied t → classAt o j < 314)
    (agree : compatibleFaces t f o) : (ledgerChildren t f).testBit o.val=true := by
  apply row_member start bound free row
  apply all_faces (nonemptyLabels_bit o nz)
  intro j hj
  have jl : j<4 := by unfold occupied at hj; split at hj <;> (first | omega | (split at hj <;> omega))
  have adj := agree j hj
  change (classBitmap (classAt (tupleChild t j) (f-1))).testBit (classAt o j)=true at adj
  have atj := List.all_eq_true.mp land j (List.mem_range.mpr jl)
  have h : (carrier (classAt o j) j).testBit o.val=true := by
    simpa only [Nat.mod_eq_of_lt o.isLt] using atj
  exact neighbors_sound (clBound j hj) jl adj h (neighbor j hj)

end ErdosGyarfas.Round7Proof.WidthFour.Attachment
