import ErdosGyarfas.Round7TW4Catalogue

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.RootCatalogue

private def inverseIndex (p : Fin 24) : Fin 24 :=
  (#[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23] : Array (Fin 24))[p.val]?.getD 0

def undo (p : Fin 24) := orient (inverseIndex p)

private theorem side0_0 : ∀ p, orient p (undo p 0)=0 := by decide +kernel
private theorem side0_1 : ∀ p, orient p (undo p 1)=1 := by decide +kernel
private theorem side0_2 : ∀ p, orient p (undo p 2)=2 := by decide +kernel
private theorem side0_3 : ∀ p, orient p (undo p 3)=3 := by decide +kernel
private theorem side0 (p) (i : Fin 4) : orient p (undo p i)=i := by
  match i with
  | 0 => exact side0_0 p
  | 1 => exact side0_1 p
  | 2 => exact side0_2 p
  | 3 => exact side0_3 p
private theorem side1_0 : ∀ p, undo p (orient p 0)=0 := by decide +kernel
private theorem side1_1 : ∀ p, undo p (orient p 1)=1 := by decide +kernel
private theorem side1_2 : ∀ p, undo p (orient p 2)=2 := by decide +kernel
private theorem side1_3 : ∀ p, undo p (orient p 3)=3 := by decide +kernel
private theorem side1 (p) (i : Fin 4) : undo p (orient p i)=i := by
  match i with
  | 0 => exact side1_0 p
  | 1 => exact side1_1 p
  | 2 => exact side1_2 p
  | 3 => exact side1_3 p

theorem orient_injective (p : Fin 24) : Function.Injective (orient p) := by
  intro a b h
  exact (side1 p a).symm.trans ((congrArg (undo p) h).trans (side1 p b))

theorem orient_surjective (p : Fin 24) (i : Fin 4) : ∃ j, orient p j=i :=
  ⟨undo p i,side0 p i⟩

private def unsorted (p : Fin 24) (k : Fin 27) : Shape 4 :=
  ⟨(shape4 (index p k)).arcs.map (fun (i,j) => (undo p i,undo p j)), (shape4 k).used⟩

private def checked (p : Fin 24) (k : Fin 27) : Bool :=
  decide (compose (unsorted p k) ⟨[],0⟩=some (.forest (shape4 k))) &&
  (List.finRange 4).all (fun i =>
    !(shape4 (index p k)).used.testBit i.val || (shape4 k).used.testBit (undo p i).val)

private theorem col0 : ∀ p, checked p 0=true := by decide +kernel
private theorem col1 : ∀ p, checked p 1=true := by decide +kernel
private theorem col2 : ∀ p, checked p 2=true := by decide +kernel
private theorem col3 : ∀ p, checked p 3=true := by decide +kernel
private theorem col4 : ∀ p, checked p 4=true := by decide +kernel
private theorem col5 : ∀ p, checked p 5=true := by decide +kernel
private theorem col6 : ∀ p, checked p 6=true := by decide +kernel
private theorem col7 : ∀ p, checked p 7=true := by decide +kernel
private theorem col8 : ∀ p, checked p 8=true := by decide +kernel
private theorem col9 : ∀ p, checked p 9=true := by decide +kernel
private theorem col10 : ∀ p, checked p 10=true := by decide +kernel
private theorem col11 : ∀ p, checked p 11=true := by decide +kernel
private theorem col12 : ∀ p, checked p 12=true := by decide +kernel
private theorem col13 : ∀ p, checked p 13=true := by decide +kernel
private theorem col14 : ∀ p, checked p 14=true := by decide +kernel
private theorem col15 : ∀ p, checked p 15=true := by decide +kernel
private theorem col16 : ∀ p, checked p 16=true := by decide +kernel
private theorem col17 : ∀ p, checked p 17=true := by decide +kernel
private theorem col18 : ∀ p, checked p 18=true := by decide +kernel
private theorem col19 : ∀ p, checked p 19=true := by decide +kernel
private theorem col20 : ∀ p, checked p 20=true := by decide +kernel
private theorem col21 : ∀ p, checked p 21=true := by decide +kernel
private theorem col22 : ∀ p, checked p 22=true := by decide +kernel
private theorem col23 : ∀ p, checked p 23=true := by decide +kernel
private theorem col24 : ∀ p, checked p 24=true := by decide +kernel
private theorem col25 : ∀ p, checked p 25=true := by decide +kernel
private theorem col26 : ∀ p, checked p 26=true := by decide +kernel

private theorem checkedAll (p : Fin 24) (k : Fin 27) : checked p k=true := by
  match k with
  | 0 => exact col0 p
  | 1 => exact col1 p
  | 2 => exact col2 p
  | 3 => exact col3 p
  | 4 => exact col4 p
  | 5 => exact col5 p
  | 6 => exact col6 p
  | 7 => exact col7 p
  | 8 => exact col8 p
  | 9 => exact col9 p
  | 10 => exact col10 p
  | 11 => exact col11 p
  | 12 => exact col12 p
  | 13 => exact col13 p
  | 14 => exact col14 p
  | 15 => exact col15 p
  | 16 => exact col16 p
  | 17 => exact col17 p
  | 18 => exact col18 p
  | 19 => exact col19 p
  | 20 => exact col20 p
  | 21 => exact col21 p
  | 22 => exact col22 p
  | 23 => exact col23 p
  | 24 => exact col24 p
  | 25 => exact col25 p
  | 26 => exact col26 p
  | ⟨j+27,h⟩ => omega

theorem permute_forest {n G B I l} (p : Fin 24) (k : Fin 27)
    (forest : @Forest n 4 G B I (shape4 (index p k)) l) (inj : Function.Injective B)
    (sep : ∀ i, ¬I (B i)) : Forest G (B ∘ orient p) I (shape4 k) l := by
  let C := B ∘ orient p
  have eq (i) : B i=C (undo p i) := congrArg B (side0 p i).symm
  have ci : Function.Injective C := inj.comp (orient_injective p)
  have sc (i) : ¬I (C i) := sep _
  have row := Bool.and_eq_true_iff.mp (checkedAll p k)
  have shifted : Forest G C I (unsorted p k) l := by
    apply forest.rebase (undo p) ci sc (fun i j _ => ⟨eq i,eq j⟩) rfl
    intro z h
    apply h.imp_right
    rintro ⟨i,yes,hi⟩
    have ok := List.all_eq_true.mp row.2 i (List.mem_finRange i)
    exact ⟨undo p i,by change (shape4 k).used.testBit (undo p i).val=true; simpa only [yes,Bool.not_true,Bool.false_or] using ok,(eq i).symm.trans hi⟩
  have done := compose_forest_sound shifted (Forest.empty G C (fun _ => False)) ci
    (fun _ _ h => h) sc (fun _ h => h) (of_decide_eq_true row.1)
  exact done.interior_mono (fun _ h => h.elim id False.elim)

theorem realize_template {n G B I} (r : Fin 2334)
    (strong : @Realizes n 4 27 G B I shape4 (raw r)) (inj : Function.Injective B)
    (sep : ∀ i, ¬I (B i)) :
    Realizes G (B ∘ orient (orientFor r)) I shape4 (template (groupFor r)) := by
  refine ⟨fun i => Nat.le_trans (strong.degree _) (degree_cover r i),?_⟩
  intro h l hl bit
  exact permute_forest _ _ (strong.paths _ _ hl (bit_cover r h l bit)) inj sep

end ErdosGyarfas.Round7Proof.WidthFour.RootCatalogue
