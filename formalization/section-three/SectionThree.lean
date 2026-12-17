import SectionThreeCircuit
import SectionThreeThreshold
import SectionThreePoissonColumns
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Check all declarations introduced in this proof, including helpers.
Inspect the proof terms, since a module can import both constructions. -/
set_option maxRecDepth 9500
set_option maxHeartbeats 21000000
open Lean in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  let names := env.header.moduleNames
  for idx in [:names.size] do
    let mod := names[idx]!
    unless mod.toString.startsWith "SectionThree" do continue
    for ci in env.header.moduleData[idx]!.constants do
      let nm := ci.name
      -- A generated simplification rule can already belong to a dependency.
      if (env.getModuleIdxFor? nm).map (·.toNat) != some idx then continue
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
        let mod := names[idx.toNat]!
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
  let seed := panels ++ #[`ThinMatmul.Border.paper_seed, `ThinMatmul.Border.uniform_seed_degree,
    `ThinMatmul.Border.SeedTerms.specialize]
  check ``ThinMatmul.Border.uniform_border_seed_limit
    seed (independent.push `ThinMatmul.Border.Grow.induct)
  check ``ThinMatmul.SectionThree.polynomial_fixed
    (seed ++ #[`ThinMatmul.SectionThree.polynomial_list, `ThinMatmul.SectionThree.bounded_bases,
      `ThinMatmul.SectionThree.rare_positions, `ThinMatmul.SectionThree.stopped,
      `ThinMatmul.SharedScan.attempt, `ThinMatmul.SectionThree.decode_bank,
      `ThinMatmul.SectionThree.encode, `ThinMatmul.SectionThree.Expansion.plan_correct,
      `ThinMatmul.SectionThree.Expansion.right_network, `ThinMatmul.SectionThree.Expansion.decode_network,
      `ThinMatmul.GroupedRect.Recipe.grouping, `ThinMatmul.Panel.thin_work])
    (independent.push `ThinMatmul.Border.Grow.induct)
  for target in #[``ThinMatmul.Border.Grow.narrow_border_threshold,
      ``ThinMatmul.Border.Grow.narrow_border_square] do
    check target (panels ++ #[`ThinMatmul.Border.Grow.narrow_seed, `ThinMatmul.Border.Grow.Half.half_pay,
      `ThinMatmul.Border.Grow.Steer.induct_large, `ThinMatmul.Border.Grow.Steer.suffix,
      `ThinMatmul.Border.Flex.choose, `ThinMatmul.Border.Grow.Steer.shift, `ThinMatmul.Border.Flex.steer_correct,
      `ThinMatmul.Border.Flex.steer_balance, `ThinMatmul.Border.Grow.Steer.step,
      `ThinMatmul.Border.Grow.Half.ceilRatio_eq, `ThinMatmul.Border.Grow.Steer.square_seed,
      `ThinMatmul.Border.Grow.Half.firstGroups, `ThinMatmul.Border.Grow.Half.later_parts,
      `ThinMatmul.Border.Grow.Half.all_halves, `ThinMatmul.Border.Grow.Half.Budget.prepare])
      (independent ++ #[`ThinMatmul.Border.Grow.induct, `ThinMatmul.Border.Flex.σ,
        `ThinMatmul.Border.Grow.advance, `ThinMatmul.Border.Grow.parts, `ThinMatmul.Border.Grow.setup])
  for target in #[``ThinMatmul.Border.Refresh.Poisson.border_gains,
      ``ThinMatmul.Border.Refresh.Poisson.all_shapes, ``ThinMatmul.Border.Refresh.Poisson.square_bound,
      ``ThinMatmul.Border.Refresh.Poisson.columns_large, ``ThinMatmul.Border.Refresh.Poisson.columns_ceil] do
    check target #[`ThinMatmul.Border.Refresh.Poisson.occupy, `ThinMatmul.Border.Refresh.Poisson.split_clock,
      `ThinMatmul.Border.Refresh.Poisson.match_mass, `ThinMatmul.Border.Refresh.Poisson.vol_perm,
      `ThinMatmul.Border.Refresh.Poisson.triangle_swap, `ThinMatmul.Border.Refresh.Poisson.ordered_lower,
      `ThinMatmul.Border.Refresh.Poisson.typical_mass, `ThinMatmul.Border.Refresh.Poisson.block,
      `ThinMatmul.Border.Refresh.Poisson.renewal, `ThinMatmul.Border.Refresh.Poisson.observed]
      #[`ThinMatmul.Border.Refresh.by_codes, `ThinMatmul.Border.Refresh.occupy, `ThinMatmul.Border.all_shapes]
  check ``ThinMatmul.SectionThree.fixed #[`ThinMatmul.OneGrid.finite_list,
    `ThinMatmul.GroupedRect.Recipe.grouping] #[`ThinMatmul.fixed_width,
    `ThinMatmul.BudgetTransfer.three_run_fixed]
