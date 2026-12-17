import SectionThreeCircuit
import SectionThreeThreshold
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check all declarations introduced in this proof, including helpers.
Inspect the proof terms, since a module can import both constructions. -/
set_option maxRecDepth 9500
set_option maxHeartbeats 9000000
open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for (nm, ci) in env.constants do
    if let some idx := env.getModuleIdxFor? nm then
      let mod := env.header.moduleNames[idx.toNat]!
      if mod.toString.startsWith "SectionThree" then
        seen := seen.insert mod
        total := total+1
        if ci.isTheorem then proofs := proofs+1
        for ax in ← Lean.collectAxioms nm do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {nm} from {mod}"
  logInfo m!"{total} declarations including {proofs} theorems across {seen.size} modules passed the transitive axiom audit."
  let check (target : Name) (required forbidden : Array Name) : Elab.Command.CommandElabM Unit := do
    let mut todo := [target]
    let mut visited : NameSet := {}
    while !todo.isEmpty do
      let nm := todo.head!
      todo := todo.tail!
      if visited.contains nm then continue
      visited := visited.insert nm
      if let some idx := env.getModuleIdxFor? nm then
        let mod := env.header.moduleNames[idx.toNat]!
        unless mod.isAtomic || (`ThinMatmul).isPrefixOf mod do continue
        if let some v := env.find? nm then
          todo := v.type.getUsedConstants.toList ++ todo
          if let some e := v.value? (allowOpaque := true) then
            todo := e.getUsedConstants.toList ++ todo
    for nm in required do
      unless visited.contains nm do throwError "{target} no longer uses {nm}"
    for nm in forbidden do
      if visited.contains nm then throwError "{target} depends on {nm}"
    logInfo m!"Checked proof dependencies of {target}."
  let independent := #[`ThinMatmul.fixed_width, `ThinMatmul.Cascade.universal_thin,
    `ThinMatmul.Border.Grow.seed_panels, `ThinMatmul.BudgetTransfer.three_run_fixed,
    `ThinMatmul.BudgetTransfer.three_run_short, `ThinMatmul.OneGrid.finite_list]
  let panels := #[`ThinMatmul.Straight.panel, `ThinMatmul.Border.Tail.Toss.Root.exact_reward]
  check ``ThinMatmul.Border.uniform_border_seed_limit
    (panels ++ #[`ThinMatmul.Border.uniform_seed_degree]) (independent.push `ThinMatmul.Border.Grow.induct)
  check ``ThinMatmul.SectionThree.polynomial_fixed
    (panels ++ #[`ThinMatmul.SectionThree.polynomial_list, `ThinMatmul.SectionThree.bounded_bases,
      `ThinMatmul.SectionThree.rare_positions, `ThinMatmul.SectionThree.stopped,
      `ThinMatmul.SharedScan.attempt, `ThinMatmul.SectionThree.decode_bank,
      `ThinMatmul.SectionThree.encode, `ThinMatmul.SectionThree.Expansion.plan_correct,
      `ThinMatmul.SectionThree.Expansion.right_network, `ThinMatmul.SectionThree.Expansion.decode_network,
      `ThinMatmul.GroupedRect.Recipe.grouping, `ThinMatmul.Panel.thin_work])
    (independent.push `ThinMatmul.Border.Grow.induct)
  for target in #[``ThinMatmul.Border.Grow.narrow_border_threshold,
      ``ThinMatmul.Border.Grow.narrow_border_square] do
    check target (panels ++ #[`ThinMatmul.Border.Grow.induct, `ThinMatmul.Border.Grow.narrow_seed]) independent
  check ``ThinMatmul.SectionThree.fixed #[`ThinMatmul.OneGrid.finite_list,
    `ThinMatmul.GroupedRect.Recipe.grouping] #[`ThinMatmul.fixed_width,
    `ThinMatmul.BudgetTransfer.three_run_fixed]
