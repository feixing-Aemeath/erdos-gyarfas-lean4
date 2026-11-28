import ErdosGyarfas.Round7TW4ClashJoin
import ErdosGyarfas.Round7TW4Profiles
import ErdosGyarfas.Round7TW4Root
import ErdosGyarfas.Round7TW4Units

set_option Elab.async false

namespace ErdosGyarfas.Round7Proof.WidthFour.BoundaryTree

open Decomposition FullCatalogue

abbrev Cycle {n} (H : SimpleGraphFin n) :=
  H.HasCycleOfLen 4 ∨ H.HasCycleOfLen 8 ∨ H.HasCycleOfLen 16 ∨ H.HasCycleOfLen 32

theorem cycle_mono {n} {G H : SimpleGraphFin n} (sub : ∀ a b, G.adj a b=true → H.adj a b=true)
    (hit : Cycle G) : Cycle H := by
  have lift {k} (c : G.HasCycleOfLen k) : H.HasCycleOfLen k := by
    obtain ⟨l,v,inj,e⟩ := c
    exact ⟨l,v,inj,fun i => sub _ _ (e i)⟩
  exact hit.imp lift (Or.imp lift (Or.imp lift lift))

/-- The leaves supply four-terminal path and degree certificates. An internal
node glues two pieces on the same four boundary vertices. -/
inductive Pieces {n} (B : Fin 4 → Fin n) : (Fin n → Prop) → SimpleGraphFin n → Prop where
  | leaf {I H} (cl : Clean B I H) (o : Fin 30638) (r : Realizes H B I shape4 (oriented o)) :
      Pieces B I H
  | join {I J H K} (l : Pieces B I H) (r : Pieces B J K) (away : Disjoint I J) :
      Pieces B (fun z => I z ∨ J z) (union H K)

theorem Pieces.clean {n B I H} (p : @Pieces n B I H) : Clean B I H := by
  induction p with
  | leaf cl _ _ => exact cl
  | join _ _ _ l r =>
    refine ⟨l.injective,fun z h => h.elim (l.separate z) (r.separate z),?_⟩
    intro u v e
    rcases adj_union.mp e with a|b
    · exact (l.supports _ _ a).imp (Or.imp_right Or.inl) (Or.imp_right Or.inl)
    · exact (r.supports _ _ b).imp (Or.imp_right Or.inr) (Or.imp_right Or.inr)

/-- A binary tree of parallel joins preserves the catalogue at arbitrary depth. -/
theorem Pieces.outcome {n B I H} (p : @Pieces n B I H) :
    Cycle H ∨ ∃ c, Realizes H B I shape4 (oriented c) := by
  induction p with
  | leaf _ o r => exact .inr ⟨o,r⟩
  | join lp rp away l r =>
    rcases l with hit|⟨a,l⟩
    · exact .inl (cycle_mono (fun _ _ e => adj_union.mpr (.inl e)) hit)
    rcases r with hit|⟨b,r⟩
    · exact .inl (cycle_mono (fun _ _ e => adj_union.mpr (.inr e)) hit)
    rcases Clash.parallel_join a b l r lp.clean rp.clean away with ⟨k,good,cy⟩|out
    · left
      rcases good with e|e|e|e
      · exact .inl (e ▸ cy)
      · exact .inr (.inl (e ▸ cy))
      · exact .inr (.inr (.inl (e ▸ cy)))
      · exact .inr (.inr (.inr (e ▸ cy)))
    · exact .inr out

end ErdosGyarfas.Round7Proof.WidthFour.BoundaryTree
