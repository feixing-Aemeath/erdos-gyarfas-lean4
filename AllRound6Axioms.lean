import Lean
import ErdosGyarfas

open Lean Elab Command

set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut proofCount : Nat := 0
  let mut searchCount : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let origin := env.header.moduleNames[idx]!
      if origin == `ErdosGyarfas.Round6Proof || origin == `ErdosGyarfas.Round6Search then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter fun a => !allowed.contains a
        if !unexpected.isEmpty then
          throwError "Unexpected axioms for {name}: {unexpected}"
        total := total + 1
        if origin == `ErdosGyarfas.Round6Proof then
          proofCount := proofCount + 1
        else
          searchCount := searchCount + 1
        liftIO <| IO.println <| (Json.mkObj [
          ("kind", toJson "axiom"),
          ("module", toJson origin.toString),
          ("name", toJson name.toString),
          ("axioms", toJson (axioms.map Name.toString))]).compress
  unless decide (proofCount > 0 ∧ searchCount > 0) do
    throwError "Missing module declarations: proof={proofCount} search={searchCount}"
  liftIO <| IO.println <| (Json.mkObj [
    ("kind", toJson "summary"),
    ("declaration_count", toJson total),
    ("proof_count", toJson proofCount),
    ("search_count", toJson searchCount)]).compress
