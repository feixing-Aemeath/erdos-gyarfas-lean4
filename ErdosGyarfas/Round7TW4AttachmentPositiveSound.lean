import ErdosGyarfas.Round7TW4AttachmentChecker

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive

open FullCatalogue Renaming Decomposition

private theorem source_eq (cert : Clash.Span sourceCheck 0 (120*111))
    (f : Fin 5) (r : Fin 24) (h : Fin 111) :
    seven (srcMap (24*f.val+r.val)) h.val=sourceIndex f r h := by
  let k := (24*f.val+r.val)*111+h.val
  have m : k%111=h.val := by dsimp [k]; omega
  have d : k/111=24*f.val+r.val := by dsimp [k]; omega
  have a : ((24*f.val+r.val)/24)%5=f.val := by omega
  have b : (24*f.val+r.val)%24=r.val := by omega
  have e := eq_of_beq (cert k (Nat.zero_le _) (by dsimp [k]; omega))
  simpa only [sourceCheck,m,d,a,b] using e

private theorem perm_eq (cert : Clash.Span permCheck 0 (120*111))
    (p : Fin 120) (h : Fin 111) : seven (dstMap p.val) h.val=(act p h).val := by
  let k := p.val*111+h.val
  have m : k%111=h.val := by dsimp [k]; omega
  have d : (k/111)%120=p.val := by dsimp [k]; omega
  have e := eq_of_beq (cert k (Nat.zero_le _) (by dsimp [k]; omega))
  simpa only [permCheck,m,d] using e

private theorem base_eq (cert : Clash.Span baseCheck 0 (1672*29))
    (b : Fin 1672) (j : Nat) (small : j<29) :
    pool (ten (baseWord b.val) j)=baseMask b j := by
  let k := b.val*29+j
  have m : k%29=j := by dsimp [k]; omega
  have d : (k/29)%1672=b.val := by dsimp [k]; omega
  exact eq_of_beq (by simpa only [baseCheck,m,d] using cert k (Nat.zero_le _) (by dsimp [k]; omega))

theorem right_mask (sc : Clash.Span sourceCheck 0 (120*111)) (bc : Clash.Span baseCheck 0 (1672*29))
    (i tags : Nat) (h : Fin 111) :
    pool (rightId (context i tags) h.val)=((faceLift (face i) (oriented (child i))).mask h) := by
  let f := face i
  let o := child i
  change pool (ten (baseWord (baseOf o).val) (seven (srcMap (24*f.val+(orientation o).val)) h.val))=_
  rw [source_eq sc]
  have small : sourceIndex f (orientation o) h<29 := by
    unfold sourceIndex
    dsimp only
    split
    · decide
    · split
      · exact Nat.lt_trans (Fin.isLt _) (by decide)
      · decide
  rw [base_eq bc _ _ small]
  change baseMask (baseOf o) (sourceIndex f (orientation o) h)=
    (Operations.liftState 0 (oriented o)).mask (act (inv (liftPerm f)) h)
  unfold sourceIndex Operations.liftState
  dsimp only
  split
  · simp [baseMask]
  · split
    · simp [baseMask,oriented]
    · rfl

theorem target_mask (pc : Clash.Span permCheck 0 (120*111)) (i tags : Nat) (h : Fin 111) :
    pool (targetId (context i tags) h.val)=((push (inv (twist i)) (plain (dest i))).mask h) := by
  change pool (ten (codes (dest i)) (seven (dstMap (twist i).val) h.val+1))=_
  rw [perm_eq pc]
  simp only [push, inv_inv]
  rfl

private theorem pair_sound {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    {s t : State 5 111} (lhs : Realizes H C I shape5 s) (rhs : Realizes K C J shape5 t)
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) (c : Context)
    (left : ∀ h : Fin 111, pool (leftId c h.val)=s.mask h)
    (right : ∀ h : Fin 111, pool (rightId c h.val)=t.mask h)
    (h : Fin 111) (p w j l : Nat) (e : pairOK c h.val p w j=true)
    (b : (pairMask w j).testBit l=true) :
    Forest (union H K) C (fun z => I z ∨ J z) (shape5 h) l := by
  have ne : ¬(ten w (3+2*j)=1 ∨ ten w (4+2*j)=1) := by
    intro bad
    simp [pairMask,bad] at b
  simp only [pairMask,ne,ite_false] at b
  unfold pairOK at e
  split at e
  · simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [e.1.1,e.1.2,left,right] at b
    exact forest_of_convolution lhs rhs (fun _ _ x => adj_union.mpr (.inl x))
      (fun _ _ x => adj_union.mpr (.inr x)) cl.injective away
      (fun z hz => cl.separate _ hz ⟨z,rfl⟩) (fun z hz => cr.separate _ hz ⟨z,rfl⟩)
      _ _ (Operations.lookup5.sound _ _ h (decide_eq_true e.2)) b
  · exact (ne (.inl (eq_of_beq e))).elim

theorem join_realizes {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    {s t u : State 5 111} (lhs : Realizes H C I shape5 s) (rhs : Realizes K C J shape5 t)
    (cl : Clean C I H) (cr : Clean C J K) (away : Disjoint I J) (c : Context)
    (left : ∀ h : Fin 111, pool (leftId c h.val)=s.mask h)
    (right : ∀ h : Fin 111, pool (rightId c h.val)=t.mask h)
    (target : ∀ h : Fin 111, pool (targetId c h.val)=u.mask h)
    (degrees : ∀ x, min 3 ((s.deg x).val+(t.deg x).val)≤(u.deg x).val)
    (scalar : Clash.Span scalarOK 0 9890) (cells : Clash.Span (cell c) 0 111) :
    Realizes (union H K) C (fun z => I z ∨ J z) shape5 u := by
  constructor
  · intro x
    have dl := lhs.degree x
    have dr := rhs.degree x
    have du := degree_union_le H K (C x)
    have cap := degrees x
    omega
  · intro h l hl b
    rw [← target h] at b
    have L (bit : (pool (leftId c h.val)).testBit l=true) :
        Forest (union H K) C (fun z => I z ∨ J z) (shape5 h) l :=
      ((lhs.paths h l hl ((left h) ▸ bit)).mapGraph (fun _ _ x => adj_union.mpr (.inl x))).interior_mono (fun _ => Or.inl)
    have R (bit : (pool (rightId c h.val)).testBit l=true) :
        Forest (union H K) C (fun z => I z ∨ J z) (shape5 h) l :=
      ((rhs.paths h l hl ((right h) ▸ bit)).mapGraph (fun _ _ x => adj_union.mpr (.inr x))).interior_mono (fun _ => Or.inr)
    have checked := cells h.val (Nat.zero_le _) h.isLt
    unfold cell at checked
    dsimp only at checked
    split at checked
    · next e =>
      simp only [Bool.or_eq_true_iff,beq_iff_eq] at e
      rcases e with (zero|a)|a
      · rw [zero,show pool 1=0 by decide +kernel] at b
        simp at b
      · exact L (a ▸ b)
      · exact R (a ▸ b)
    · simp only [Bool.and_eq_true,beq_iff_eq] at checked
      obtain ⟨⟨⟨⟨⟨eq0,eq1⟩,eq2⟩,e0⟩,e1⟩,e2⟩ := checked
      have supply := Operations.subsetBits_bit (scalar (tag c h.val) (Nat.zero_le _)
        (Nat.mod_lt _ (by decide))) l (eq0.symm ▸ b)
      simp only [Nat.testBit_or,Bool.or_eq_true_iff,eq1,eq2] at supply
      rcases supply with (((a|a)|a)|a)|a
      · exact L a
      · exact R a
      · exact pair_sound lhs rhs cl cr away c left right h _ _ 0 l e0 a
      · exact pair_sound lhs rhs cl cr away c left right h _ _ 1 l e1 a
      · exact pair_sound lhs rhs cl cr away c left right h _ _ 2 l e2 a

end ErdosGyarfas.Round7Proof.WidthFour.Attachment.Positive
