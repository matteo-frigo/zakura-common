import HinokiOpening.Profiles
import HinokiOpening.Packing
import HinokiOpening.Rows
import Lean.Util.CollectAxioms

/-! Reject unexpected transitive axioms in the public results. -/
open Lean HinokiOpening

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [``update_binary, ``honest_eval, ``folded_vertex, ``tensor_expansion,
    ``row_iff, ``row_honest, ``recover_lane, ``Witness.completeness,
    ``layer_error, ``batch_error, ``Game.acceptance_cover, ``Game.arithmetic_bound,
    ``opening_soundness, ``small_agreement, ``sampled_soundness, ``tensor_error,
    ``Explanation.reduce, ``reduction, ``payment2, ``payment5,
    ``Estimate.bound, ``Layout.soundness, ``Layout.of_estimates, ``paymentExpanded2, ``paymentExpanded5,
    ``cert2, ``cert5, ``certExpanded2, ``certExpanded5,
    ``mask_dot, ``pair_mul, ``pack_dot, ``packed_claim_iff, ``logical_bound]
  for decl in results do
    let deps ← collectAxioms decl
    for ax in deps do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
    logInfo m!"{decl}: {deps}"
