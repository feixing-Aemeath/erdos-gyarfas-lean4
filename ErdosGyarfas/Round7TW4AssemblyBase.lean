import ErdosGyarfas.Round7TW4Part1
import ErdosGyarfas.Round7TW4Clash

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.AssemblyBase

open Decomposition FullCatalogue Renaming

/-- The nonempty constituent faces occupy precisely the initial slots of a canonical tuple. -/
def layer (t : Fin 8777) : Nat :=
  if t.val=0 then 0 else if t.val<1672 then 1 else if t.val<8519 then 2 else if t.val<8776 then 3 else 4

abbrev Hit {n} (G : SimpleGraphFin n) := ∃ l, Clash.goodLength l ∧ G.HasCycleOfLen l

/-- Returned labels map each new occupied slot into an old occupied slot or the
slot of the incoming child. The permutation maps new coordinates to old. -/
def Keeps (t : Fin 8777) (f : Fin 5) (u : Fin 8777) (q : Fin 120) : Prop :=
  ∀ j : Fin 5, j.val<layer u → (label q j).val<layer t ∨ label q j=f

/-- Exact local interface for the finite attachment ledger. -/
def Attaches : Prop :=
  ∀ {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (t : Fin 8777) (f : Fin 5) (o : Fin 30638), layer t<4 → layer t≤f.val →
    Realizes H C I shape5 (profile t) → Realizes K (C ∘ remain f) J shape4 (oriented o) →
    Clean (C ∘ remain f) J K → Realizes K C J shape5 (faceLift f (oriented o)) →
    Clean C I H → Clean C J K → Disjoint I J →
    Hit (union H K) ∨ ∃ (u : Fin 8777) (q : Fin 120), Keeps t f u q ∧
      Realizes (union H K) (C ∘ label q) (fun z => I z ∨ J z) shape5 (profile u)

/-- Exact local interface for the surviving entries of the forget ledger. -/
def Forgets : Prop :=
  ∀ {n} {H K : SimpleGraphFin n} {C : Fin 5 → Fin n} {I J}
    (x : Fin 5) (m : Fin 16) (t : Fin 8777), t.val<Forget.active x →
    (Forget.survivors x m).testBit t.val=true →
    Realizes H C I shape5 (profile t) → Realizes K C J shape5 (starAt x m) →
    Clean C I H → Clean C J K → Disjoint I J →
    3≤(union H K).degree (C x) →
    ∃ o : Fin 30638, Realizes (union H K) (C ∘ remain x)
      (fun z => z=C x ∨ I z ∨ J z) shape4 (oriented o)

def Parallel : Prop :=
  ∀ {n} {H K : SimpleGraphFin n} {B : Fin 4 → Fin n} {I J}
    (a b : Fin 30638), Realizes H B I shape4 (oriented a) → Realizes K B J shape4 (oriented b) →
    Clean B I H → Clean B J K → Disjoint I J →
    Hit (union H K) ∨ ∃ c : Fin 30638, Realizes (union H K) B (fun z => I z ∨ J z) shape4 (oriented c)

end ErdosGyarfas.Round7Proof.WidthFour.AssemblyBase
