import ErdosGyarfas.Round7SearchWitnessAlignment
import ErdosGyarfas.Round7SearchWitnessBoundary
import ErdosGyarfas.Round7SearchWitnessPaths
import ErdosGyarfas.Round7SearchWitnessEnds
import ErdosGyarfas.Round7SearchWitnessRouteChecks
import ErdosGyarfas.Round7SearchWitnessGeometry
import ErdosGyarfas.Round7SearchWitnessResidual

set_option Elab.async false
namespace ErdosGyarfas.Round7Search.Transfer
open Round5Proof.Models
variable {n : Nat} {G : SimpleGraphFin n}

private def segments (G : SimpleGraphFin n) (b : Fin 5→Fin n) (I : Fin n→Prop) (E : Fin n→Fin n→Prop) :=
  ∃p, Nonempty (Real G b I E (keepFirst 5) (Pshape p))

private def bags (G : SimpleGraphFin n) (b : Fin 6→Fin n) (I : Fin n→Prop) (E : Fin n→Fin n→Prop) :=
  ∃j, Nonempty (Real G b I E (keepFirst 6) (Jshape j))

private theorem recognize {b I E m} (avoid : ¬ Wins G)
    (c : Real G b I E (keepFirst 6) m) (result : ModelOutcome m) : bags G b I E := by
  rcases result with ⟨_,cyc⟩|⟨j,ren,iso⟩
  · exact (avoid (c.wins cyc)).elim
  · exact ⟨j,⟨c.rename ren iso⟩⟩

private def language (minimum : ∀x,3≤G.degree x) (avoid : ¬Wins G) : Grammar G where
  P := segments G
  J := bags G
  weakenP := by
    rintro _ _ _ _ _ ⟨p,⟨c⟩⟩ hi he
    exact ⟨p,⟨c.weaken hi he⟩⟩
  weakenJ := by
    rintro _ _ _ _ _ ⟨j,⟨c⟩⟩ hi he
    exact ⟨j,⟨c.weaken hi he⟩⟩
  emptyP := fun b inj=>⟨0,⟨Real.vacantP b inj⟩⟩
  emptyJ := fun b inj=>⟨0,⟨Real.vacantJ b inj⟩⟩
  merge := by
    rintro _ _ _ _ _ _ _ _ subset fresh disjoint ⟨j,⟨left⟩⟩ ⟨p,⟨right⟩⟩
    by_cases pz : p.val=0
    · have pq : p=0 := Fin.ext pz
      subst p
      exact ⟨j,⟨left.mergeVacantP right⟩⟩
    obtain ⟨r,aligned⟩ := left.alignment right subset
    by_cases jz : j.val=0
    · have jq : j=0 := Fin.ext jz
      subst j
      have c := (left.permuteVacantJ (lexPlacement r)).merge right (lexPlacement 0) (capJ 0) (capP p)
        (left.alignedVacant right r aligned) fresh disjoint
      exact recognize avoid c (empty_join p)
    rcases Geometry.placement_cover j p r jz pz with ⟨u,v,hu,hv,len,arrange⟩|hit
    · exact (avoid (wins_of_routes (js:=Geometry.route 6 j.val u) (ps:=Geometry.route 5 p.val v)
        (r:=r) left right (capJ j) aligned fresh disjoint (j_routes j u hu) (p_routes p v hv) len arrange)).elim
    · exact recognize avoid (left.merge right (lexPlacement r) (capJ j) (capP p) aligned fresh disjoint)
        (residual_rules j p r jz pz hit)
  forget := by
    rintro _ _ x _ _ first last inj ⟨j,⟨c⟩⟩ total
    obtain ⟨v,mask,bound,⟨stage⟩⟩ := c.stageStar (capJ j) first last inj total
    rcases forget_rules j v mask with low|⟨_,cyc⟩|⟨p,ren,iso⟩
    · have := minimum x
      omega
    · exact (avoid (stage.wins cyc)).elim
    · exact ⟨p,⟨stage.rename ren iso⟩⟩
  finish := by
    rintro _ _ _ _ ⟨p,⟨c⟩⟩ total
    obtain ⟨mask,bound,⟨stage⟩⟩ := c.stageRoot (capP p) total
    rcases root_rules p mask with ⟨v,low⟩|⟨_,cyc⟩
    · have := minimum (c.name v.val)
      have := bound v
      omega
    · exact avoid (stage.wins cyc)

/-- Every fully supported graph in the five-terminal elimination grammar
contains a triangle or a cycle of length four, eight or sixteen. -/
theorem cycles_of_order (order : Round5Proof.Elimination.EliminationOrder G 5) (pos : 0<n)
    (minimum : ∀x,3≤G.degree x) : Wins G := by
  apply Classical.byContradiction
  intro avoid
  have noFour : ¬G.HasCycleOfLen 4 := fun h=>avoid (.inr (.inl h))
  let x : Fin n := ⟨0,pos⟩
  have := Structural.twice_degree_lt_order_of_no_four G x noFour minimum
  have := minimum x
  exact excludes_graph (language minimum avoid) (by omega) order

end ErdosGyarfas.Round7Search.Transfer
