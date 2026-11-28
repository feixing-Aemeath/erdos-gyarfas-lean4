import Lean
import ErdosGyarfas

/-!
# Strict Full-Repository Axiom & Signature Gate

Checks:
1. Exact raw signatures of all headline bounded-width theorems directly against
   `ErdosGyarfas.SimpleGraphFin` (ensuring no hidden preconditions or type aliases).
2. Official `Lean.collectAxioms` across EVERY declaration in EVERY `ErdosGyarfas.*`
   module, failing with a hard Lean error if any declaration uses any axiom outside
   `{propext, Classical.choice, Quot.sound}` or if any core module is missing.
-/

section HeadlineSignatures
open ErdosGyarfas

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round5Proof.Elimination.EliminationOrder G 3 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 :=
  @Round5Proof.WidthThree.four_eight_or_sixteen

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round5Proof.Elimination.EliminationOrder G 3 →
      ∃ k : Nat, G.HasCycleOfLen (2 ^ k) :=
  @Round5Proof.erdos_gyarfas_of_treewidth_le_three

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round6Proof.PathDecomposition G 3 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  @Round6Proof.pathwidth_le_three_four_or_eight

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round6Proof.PathDecomposition G 4 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 :=
  @Round6Proof.pathwidth_le_four_four_eight_or_sixteen

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round5Proof.Elimination.EliminationOrder G 4 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 :=
  @Round7Proof.WidthFour.four_eight_sixteen_or_thirtytwo

example :
    ∀ {n : Nat} (G : SimpleGraphFin n), 0 < n → (∀ v, 3 ≤ G.degree v) →
      Round5Proof.Elimination.EliminationOrder G 4 →
      ∃ k : Nat, G.HasCycleOfLen (2 ^ k) :=
  @Round7Proof.erdos_gyarfas_of_treewidth_le_four

example :
    ∀ {n : Nat} (G : SimpleGraphFin n) (v : Fin n), (∀ a, 3 ≤ G.degree a) →
      Round5Proof.Elimination.EliminationOrder (Structural.deletionGraph G v) 3 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 ∨ G.HasCycleOfLen 32 :=
  @Round7Proof.four_eight_sixteen_or_thirtytwo_of_apex_treewidth_three

example :
    ∀ {n : Nat} {G : SimpleGraphFin n},
      Round5Search.EliminationCertificate G 4 → 0 < n → (∀ v, 3 ≤ G.degree v) →
      ¬ G.HasCycleOfLen 3 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 :=
  @Round6Search.WidthFourGirth.four_or_eight_of_triangle_free_width_four

example :
    ∀ {n : Nat} {G : SimpleGraphFin n},
      Round5Search.EliminationCertificate G 5 → 0 < n → (∀ v, 3 ≤ G.degree v) →
      ∃ k, k ≤ 6 ∧ G.HasCycleOfLen k :=
  @Round7Search.WidthFiveGirth.girth_le_six_of_width_five

example :
    ∀ {n : Nat} {G : SimpleGraphFin n},
      Round5Search.EliminationCertificate G 5 → 0 < n → (∀ x, 3 ≤ G.degree x) →
      ¬ G.HasCycleOfLen 3 →
      G.HasCycleOfLen 4 ∨ G.HasCycleOfLen 8 ∨ G.HasCycleOfLen 16 :=
  @Round7Search.four_eight_or_sixteen_of_triangle_free_width_five

example :
    ∀ {n k : Nat} {G : SimpleGraphFin n},
      Nonempty (Round5Search.EliminationCertificate G k) ↔
      Round5Proof.Elimination.EliminationOrder G k :=
  @Round7Search.certificate_iff_eliminationOrder

end HeadlineSignatures

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let requiredModules : Array Name := #[
    `ErdosGyarfas.Problem,
    `ErdosGyarfas.Counterexample,
    `ErdosGyarfas.Structural,
    `ErdosGyarfas.Algebraic,
    `ErdosGyarfas.Round4Proof,
    `ErdosGyarfas.Round4Search,
    `ErdosGyarfas.Round5Proof,
    `ErdosGyarfas.Round5Search,
    `ErdosGyarfas.Round6Proof,
    `ErdosGyarfas.Round6Search,
    `ErdosGyarfas.Round7Proof,
    `ErdosGyarfas.Round7Search
  ]
  let mut seenModules : Std.HashSet Name := {}
  let mut totalDecls : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let origin := env.header.moduleNames[idx]!
      if origin.toString.startsWith "ErdosGyarfas." || origin == `ErdosGyarfas then
        let axioms ← collectAxioms name
        let bad := axioms.filter fun a => !allowed.contains a
        if !bad.isEmpty then
          throwError "UNEXPECTED AXIOM in {origin} for {name}: {bad}"
        seenModules := seenModules.insert origin
        totalDecls := totalDecls + 1
  for req in requiredModules do
    if !seenModules.contains req then
      throwError "MISSING REQUIRED MODULE in environment: {req}"
  liftIO <| IO.println s!"VERIFY_ALL_AXIOMS_OK: modules={seenModules.size} declarations={totalDecls} allowed=[propext, Classical.choice, Quot.sound]"
