import ErdosGyarfas.Round7TW4ParallelPositive

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Units

open Operations Decomposition FullCatalogue RootCatalogue Clash

private def emptyMask (i : Nat) :=
  if h : i<111 then decide ((profile 0).mask ⟨i,h⟩=if i=0 then 1 else 0)
  else if h : i-111<27 then decide ((base 0).mask ⟨i-111,h⟩=0) else false

-- BEGIN UNIT CHECKS
def inv4 (p : Fin 24) : Fin 24 := (#[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23] : Array (Fin 24))[p.val]?.getD 0
private theorem orient_back_0 : ∀ p, orient p (orient (inv4 p) 0)=0 := by decide +kernel
private theorem orient_back_1 : ∀ p, orient p (orient (inv4 p) 1)=1 := by decide +kernel
private theorem orient_back_2 : ∀ p, orient p (orient (inv4 p) 2)=2 := by decide +kernel
private theorem orient_back_3 : ∀ p, orient p (orient (inv4 p) 3)=3 := by decide +kernel
theorem orient_back (p : Fin 24) (i : Fin 4) : orient p (orient (inv4 p) i)=i := by
  match i with
  | 0 => exact orient_back_0 p
  | 1 => exact orient_back_1 p
  | 2 => exact orient_back_2 p
  | 3 => exact orient_back_3 p
private theorem index_back_0 : ∀ p, index p (index (inv4 p) 0)=0 := by decide +kernel
private theorem index_back_1 : ∀ p, index p (index (inv4 p) 1)=1 := by decide +kernel
private theorem index_back_2 : ∀ p, index p (index (inv4 p) 2)=2 := by decide +kernel
private theorem index_back_3 : ∀ p, index p (index (inv4 p) 3)=3 := by decide +kernel
private theorem index_back_4 : ∀ p, index p (index (inv4 p) 4)=4 := by decide +kernel
private theorem index_back_5 : ∀ p, index p (index (inv4 p) 5)=5 := by decide +kernel
private theorem index_back_6 : ∀ p, index p (index (inv4 p) 6)=6 := by decide +kernel
private theorem index_back_7 : ∀ p, index p (index (inv4 p) 7)=7 := by decide +kernel
private theorem index_back_8 : ∀ p, index p (index (inv4 p) 8)=8 := by decide +kernel
private theorem index_back_9 : ∀ p, index p (index (inv4 p) 9)=9 := by decide +kernel
private theorem index_back_10 : ∀ p, index p (index (inv4 p) 10)=10 := by decide +kernel
private theorem index_back_11 : ∀ p, index p (index (inv4 p) 11)=11 := by decide +kernel
private theorem index_back_12 : ∀ p, index p (index (inv4 p) 12)=12 := by decide +kernel
private theorem index_back_13 : ∀ p, index p (index (inv4 p) 13)=13 := by decide +kernel
private theorem index_back_14 : ∀ p, index p (index (inv4 p) 14)=14 := by decide +kernel
private theorem index_back_15 : ∀ p, index p (index (inv4 p) 15)=15 := by decide +kernel
private theorem index_back_16 : ∀ p, index p (index (inv4 p) 16)=16 := by decide +kernel
private theorem index_back_17 : ∀ p, index p (index (inv4 p) 17)=17 := by decide +kernel
private theorem index_back_18 : ∀ p, index p (index (inv4 p) 18)=18 := by decide +kernel
private theorem index_back_19 : ∀ p, index p (index (inv4 p) 19)=19 := by decide +kernel
private theorem index_back_20 : ∀ p, index p (index (inv4 p) 20)=20 := by decide +kernel
private theorem index_back_21 : ∀ p, index p (index (inv4 p) 21)=21 := by decide +kernel
private theorem index_back_22 : ∀ p, index p (index (inv4 p) 22)=22 := by decide +kernel
private theorem index_back_23 : ∀ p, index p (index (inv4 p) 23)=23 := by decide +kernel
private theorem index_back_24 : ∀ p, index p (index (inv4 p) 24)=24 := by decide +kernel
private theorem index_back_25 : ∀ p, index p (index (inv4 p) 25)=25 := by decide +kernel
private theorem index_back_26 : ∀ p, index p (index (inv4 p) 26)=26 := by decide +kernel
theorem index_back (p : Fin 24) (i : Fin 27) : index p (index (inv4 p) i)=i := by
  match i with
  | 0 => exact index_back_0 p
  | 1 => exact index_back_1 p
  | 2 => exact index_back_2 p
  | 3 => exact index_back_3 p
  | 4 => exact index_back_4 p
  | 5 => exact index_back_5 p
  | 6 => exact index_back_6 p
  | 7 => exact index_back_7 p
  | 8 => exact index_back_8 p
  | 9 => exact index_back_9 p
  | 10 => exact index_back_10 p
  | 11 => exact index_back_11 p
  | 12 => exact index_back_12 p
  | 13 => exact index_back_13 p
  | 14 => exact index_back_14 p
  | 15 => exact index_back_15 p
  | 16 => exact index_back_16 p
  | 17 => exact index_back_17 p
  | 18 => exact index_back_18 p
  | 19 => exact index_back_19 p
  | 20 => exact index_back_20 p
  | 21 => exact index_back_21 p
  | 22 => exact index_back_22 p
  | 23 => exact index_back_23 p
  | 24 => exact index_back_24 p
  | 25 => exact index_back_25 p
  | 26 => exact index_back_26 p
  | ⟨j+27,h⟩ => omega
private theorem emptyPage0 : Span emptyMask 0 16 := byPage _ 0 16 (by decide +kernel)
private theorem emptyPage16 : Span emptyMask 16 32 := byPage _ 16 16 (by decide +kernel)
private theorem emptyPage32 : Span emptyMask 32 48 := byPage _ 32 16 (by decide +kernel)
private theorem emptyPage48 : Span emptyMask 48 64 := byPage _ 48 16 (by decide +kernel)
private theorem emptyPage64 : Span emptyMask 64 80 := byPage _ 64 16 (by decide +kernel)
private theorem emptyPage80 : Span emptyMask 80 96 := byPage _ 80 16 (by decide +kernel)
private theorem emptyPage96 : Span emptyMask 96 112 := byPage _ 96 16 (by decide +kernel)
private theorem emptyPage112 : Span emptyMask 112 128 := byPage _ 112 16 (by decide +kernel)
private theorem emptyPage128 : Span emptyMask 128 138 := byPage _ 128 10 (by decide +kernel)
private theorem unitsAll : Span emptyMask 0 138 := (splitPage 64 (splitPage 32 (splitPage 16 emptyPage0 emptyPage16) (splitPage 48 emptyPage32 emptyPage48)) (splitPage 96 (splitPage 80 emptyPage64 emptyPage80) (splitPage 112 emptyPage96 (splitPage 128 emptyPage112 emptyPage128))))
-- END UNIT CHECKS

private theorem cap0four : ∀ i, (base 0).deg i=0 := by decide +kernel

private theorem cap0five : ∀ i, (profile 0).deg i=0 := by decide +kernel

theorem empty4 {n} (B : Fin 4 → Fin n) :
    Realizes (zero n) B (fun _ => False) shape4 (base 0) := by
  refine ⟨fun i => ?_,fun h l _ bit => ?_⟩
  · simp [SimpleGraphFin.degree,zero,cap0four]
  · have hl := h.isLt
    have bl : ¬(111+h.val<111) := by omega
    have test := unitsAll (111+h.val) (Nat.zero_le _) (by omega)
    have e : (base 0).mask h=0 := by simpa [emptyMask,bl,hl] using test
    simp [e] at bit

theorem empty5 {n} (B : Fin 5 → Fin n) :
    Realizes (zero n) B (fun _ => False) shape5 (profile 0) := by
  refine ⟨fun i => ?_,fun h l _ bit => ?_⟩
  · simp [SimpleGraphFin.degree,zero,cap0five]
  · have test := unitsAll h.val (Nat.zero_le _) (by have := h.isLt; omega)
    have e : (profile 0).mask h=if h.val=0 then 1 else 0 := by simpa [emptyMask,h.isLt] using test
    rw [e] at bit
    by_cases z : h.val=0
    · have zh : h=0 := Fin.ext z
      subst h
      change (2^0 : Nat).testBit l=true at bit
      have len : 0=l := of_decide_eq_true (Nat.testBit_two_pow.symm.trans bit)
      exact len ▸ Forest.empty (zero n) B _
    · simp [z] at bit

private theorem cap_zero {a b c d : Nat} (bound : c≤a+b) (zero : min 3 a≤0) (pos : min 3 b≤d) :
    min 3 c≤d := by omega

theorem zero_left {n H K B I J s} (left : @Realizes n 4 27 H B I shape4 (base 0))
    (right : Realizes K B J shape4 s) : Realizes (union H K) B (fun z => I z ∨ J z) shape4 s := by
  refine ⟨fun i => ?_,fun h l hl bit => ?_⟩
  · have le : min 3 (H.degree (B i))≤0 := by simpa [cap0four] using left.degree i
    exact cap_zero (degree_union_le ..) le (right.degree i)
  · exact ((right.paths h l hl bit).mapGraph (fun _ _ e => adj_union.mpr (.inr e))).interior_mono (fun _ => Or.inr)

theorem zero_right {n H K B I J s} (left : @Realizes n 4 27 H B I shape4 s)
    (right : Realizes K B J shape4 (base 0)) : Realizes (union H K) B (fun z => I z ∨ J z) shape4 s := by
  refine ⟨fun i => ?_,fun h l hl bit => ?_⟩
  · have le : min 3 (K.degree (B i))≤0 := by simpa [cap0four] using right.degree i
    exact cap_zero (Nat.add_comm _ _ ▸ degree_union_le H K _) le (left.degree i)
  · exact ((left.paths h l hl bit).mapGraph (fun _ _ e => adj_union.mpr (.inl e))).interior_mono (fun _ => Or.inl)

def pull4 (p : Fin 24) (s : State 4 27) : State 4 27 :=
  ⟨fun i => s.deg (orient p i),fun h => s.mask (index p h)⟩

private theorem zeroMask (h : Fin 27) : (base 0).mask h=0 := by
  have hl := h.isLt
  have bl : ¬(111+h.val<111) := by omega
  have test := unitsAll (111+h.val) (Nat.zero_le _) (by omega)
  simpa [emptyMask,bl,hl] using test

theorem pull_zero (p : Fin 24) : pull4 p (base 0)=base 0 := by
  have extState {a b : State 4 27} (d : ∀ i, a.deg i=b.deg i) (m : ∀ h, a.mask h=b.mask h) : a=b := by
    cases a; cases b; congr <;> first | exact funext d | exact funext m
  apply extState (a:=pull4 p (base 0)) (b:=base 0)
  · intro i; exact (cap0four (orient p i)).trans (cap0four i).symm
  · intro h; exact (zeroMask (index p h)).trans (zeroMask h).symm

theorem pull4_sound {n G B I s} (p : Fin 24) (r : @Realizes n 4 27 G B I shape4 s)
    (inj : Function.Injective B) (sep : ∀ i, ¬I (B i)) :
    Realizes G (B ∘ orient p) I shape4 (pull4 p s) :=
  ⟨fun i => r.degree (orient p i),fun h l hl bit => permute_forest p h (r.paths _ l hl bit) inj sep⟩

theorem base_of_oriented {n G B I} (o : Fin 30638) (r : @Realizes n 4 27 G B I shape4 (oriented o))
    (inj : Function.Injective B) (sep : ∀ i, ¬I (B i)) :
    Realizes G (B ∘ orient (inv4 (orientation o))) I shape4 (base (baseOf o)) := by
  have shifted := pull4_sound (inv4 (orientation o)) r inj sep
  refine ⟨fun i => ?_,fun h l hl bit => ?_⟩
  · simpa only [pull4,oriented,orient_back] using shifted.degree i
  · apply shifted.paths h l hl
    simpa only [pull4,oriented,index_back] using bit

end ErdosGyarfas.Round7Proof.WidthFour.Units
