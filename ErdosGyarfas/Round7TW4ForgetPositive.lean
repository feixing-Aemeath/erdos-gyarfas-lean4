import ErdosGyarfas.Round7TW4Part1
import ErdosGyarfas.Round7TW4Clash

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Forget.Positive

open FullCatalogue Renaming Decomposition Operations

def tupleId (row : Nat) : Fin 8777 := ⟨(row%16384)%8777,Nat.mod_lt _ (by decide)⟩
def hole (row : Nat) : Fin 5 := ⟨((row >>> 14)%8)%5,Nat.mod_lt _ (by decide)⟩
def edgeMask (row : Nat) : Fin 16 := ⟨(row >>> 17)%16,Nat.mod_lt _ (by decide)⟩
def outputId (row : Nat) : Fin 30638 := ⟨((row >>> 21)%32768)%30638,Nat.mod_lt _ (by decide)⟩
private def shapeId (v : Nat) : Fin 111 := ⟨(v%128)%111,Nat.mod_lt _ (by decide)⟩

def terms : Nat → Nat → List (Fin 111 × Fin 111)
  | 0, _ => []
  | k+1, bits => (shapeId bits,shapeId (bits >>> 7))::terms k (bits >>> 14)

def take (r : Nat) (h : Fin 111) :=
  let start := if h.val=0 then 0 else (r >>> (36+5*(h.val-1)))%32
  let stop := (r >>> (36+5*h.val))%32
  terms (stop-start) (r >>> (591+14*start))

def joined (r : Nat) : State 5 111 where
  deg i := ⟨min 3 (((plain (tupleId r)).deg i).val+((starAt (hole r) (edgeMask r)).deg i).val),by omega⟩
  mask h := supplied lookup5 (plain (tupleId r)) (starAt (hole r) (edgeMask r)) h (take r h)

private def kept (r : Nat) := projectAt (hole r) (joined r)

/-- Index 0..3 checks degree caps; 4..30 checks projected path masks. -/
def cell (r : Nat) (j : Nat) : Bool :=
  if h : j<4 then decide (((kept r).deg ⟨j,h⟩).val ≤ ((oriented (outputId r)).deg ⟨j,h⟩).val) else
  let i : Fin 27 := ⟨(j-4)%27,Nat.mod_lt _ (by decide)⟩
  let need := (oriented (outputId r)).mask i
  need == 0 || subsetBits need ((kept r).mask i)

theorem realize {n H K C I J} (r : Nat)
    (lhs : @Realizes n 5 111 H C I shape5 (profile (tupleId r)))
    (rhs : Realizes K C J shape5 (starAt (hole r) (edgeMask r)))
    (cl : Clean C I H) (cr : Clean C J K) (apart : Disjoint I J)
    (ok : Clash.Span (cell r) 0 31) :
    Realizes (union H K) (C ∘ remain (hole r)) (fun z => z=C (hole r) ∨ I z ∨ J z)
      shape4 (oriented (outputId r)) := by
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
    have yes := ok i.val (by omega) (by omega)
    simp only [cell, i.isLt, dite_true, Fin.eta] at yes
    exact of_decide_eq_true yes
  · intro i l _ hit
    have yes := ok (i.val+4) (by omega) (by omega)
    have key : ¬i.val+4<4 := by omega
    simp only [cell,key,Nat.add_sub_cancel,Nat.mod_eq_of_lt i.isLt,Fin.eta] at yes
    rcases Bool.or_eq_true_iff.mp yes with zero|inc
    · simp [eq_of_beq zero] at hit
    · exact subsetBits_bit inc l hit

end ErdosGyarfas.Round7Proof.WidthFour.Forget.Positive
