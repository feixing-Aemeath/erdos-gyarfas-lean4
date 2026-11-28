import ErdosGyarfas.Round7TW4Base
import ErdosGyarfas.Round7TW4Decomposition

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.Clash

open Decomposition

def Span (P : Nat → Bool) (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → P i=true

theorem byPage (P : Nat → Bool) (lo count : Nat)
    (ok : (List.range count).all (fun k => P (lo+k))=true) : Span P lo (lo+count) := by
  intro i l h
  have e : lo+(i-lo)=i := by omega
  exact e ▸ (List.all_eq_true.mp ok (i-lo) (List.mem_range.mpr (by omega)))

theorem splitPage {P lo hi} (m : Nat) (a : Span P lo m) (b : Span P m hi) : Span P lo hi :=
  fun i l h => (Nat.lt_or_ge i m).elim (fun k => a i l k) (fun k => b i k h)

/-- A certified scalar column represents a path length in each marked right state. -/
def ColumnSound {k N} (masks : Fin N → Fin k → Nat) (col : Fin k → Nat)
    (h : Fin k) (j : Fin N) :=
  (col h >>> (32*j.val)) % (2^32)=masks j h

theorem column_bit {k N} {masks : Fin N → Fin k → Nat} {col : Fin k → Nat}
    {h : Fin k} {j : Fin N} (ok : ColumnSound masks col h j) (l : Fin 32)
    (yes : (col h >>> l.val).testBit (32*j.val)=true) :
    (masks j h).testBit l.val=true := by
  rw [←ok,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simpa [l.isLt,Nat.add_comm,Nat.testBit_shiftRight] using yes

/-- A row lists the right lengths blocked by certified choices on the left. -/
abbrev Witness (k : Nat) := (Fin k × Fin 32) × (Fin k × Fin 32)

def blocked {k} (col : Fin k → Nat) : List (Witness k) → Nat
  | [] => 0
  | w::ws => (col w.2.1 >>> w.2.2.val) ||| blocked col ws

theorem blocked_bit {k col} {ws : List (Witness k)} {j : Nat}
    (yes : (blocked col ws).testBit j=true) :
    ∃ v ∈ ws, (col v.2.1 >>> v.2.2.val).testBit j=true := by
  induction ws with
  | nil => simp [blocked] at yes
  | cons v ws ih =>
    rcases Bool.or_eq_true_iff.mp ((Nat.testBit_or ..).symm.trans yes) with p|p
    · exact ⟨v,List.mem_cons_self,p⟩
    · obtain ⟨u,m,e⟩ := ih p
      exact ⟨u,List.mem_cons_of_mem _ m,e⟩

abbrev goodLength (t : Nat) := t=4 ∨ t=8 ∨ t=16 ∨ t=32

def witnessOK {w k} (sh : Fin k → Shape w) (left : Fin k → Nat) (v : Witness k) : Bool :=
  (left v.1.1).testBit v.1.2.val &&
  decide (compose (sh v.1.1) (sh v.2.1)=some .cycle) &&
  decide (goodLength (v.1.2.val+v.2.2.val))

theorem witness_forces {n w k} {H K : SimpleGraphFin n} {B : Fin w → Fin n} {I J sh}
    {s t : State w k} (lhs : Realizes H B I sh s) (rhs : Realizes K B J sh t)
    (cl : Clean B I H) (cr : Clean B J K) (away : Disjoint I J) (v : Witness k)
    (ok : witnessOK sh s.mask v=true) (right : (t.mask v.2.1).testBit v.2.2.val=true) :
    ∃ l, goodLength l ∧ (union H K).HasCycleOfLen l := by
  simp only [witnessOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lang := ok.2
  have big : 3 ≤ v.1.2.val+v.2.2.val := by rcases lang with h|h|h|h <;> omega
  exact ⟨_,ok.2,compose_cycle_sound
    ((lhs.paths _ _ v.1.2.isLt ok.1.1).mapGraph (fun _ _ e => adj_union.mpr (.inl e)))
    ((rhs.paths _ _ v.2.2.isLt right).mapGraph (fun _ _ e => adj_union.mpr (.inr e)))
    cl.injective away (fun i hi => cl.separate _ hi ⟨i,rfl⟩)
    (fun i hi => cr.separate _ hi ⟨i,rfl⟩) ok.1.2 big⟩

/-- Each lane's low bit selects either a surviving right state or a blocked path feature. -/
theorem classify {k} {col : Fin k → Nat} {allLanes survivors : Nat}
    {ws : List (Witness k)} {j : Nat}
    (complete : allLanes &&& (survivors ||| blocked col ws)=allLanes)
    (mem : allLanes.testBit j=true) : survivors.testBit j=true ∨
      ∃ v ∈ ws, (col v.2.1 >>> v.2.2.val).testBit j=true := by
  have e := congrArg (fun x : Nat => x.testBit j) complete
  simp only [Nat.testBit_and,Nat.testBit_or,mem,Bool.true_and,Bool.or_eq_true_iff] at e
  exact e.imp_right blocked_bit

end ErdosGyarfas.Round7Proof.WidthFour.Clash
