module

import Tate
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Verify that the named results have only the standard Lean axiom dependencies. -/

open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [
    ``OAI.NumberTheory.Transcendence.Groups.RSys.Comparison.finite_orbit_iff_hodge_span,
    ``Tate.singleEquiv_twisted,
    ``Tate.singleEquiv_geomEtLift,
    ``Tate.c1Q_pull,
    ``Tate.single_BETZ_c1,
    ``Tate.single_BET_c1,
    ``Tate.exists_norm_line,
    ``Tate.finite_projective_orbit,
    ``Tate.ground_iff,
    ``Tate.divisorSpan_le_potential,
    ``Tate.arithmetic_of_potential,
    ``Tate.cell_finite_orbit_iff_hodge_span,
    ``Tate.rational_lefschetz,
    ``Tate.bettiBase_rationalF1,
    ``Tate.geomEtLift_rationalF1,
    ``Tate.geometric_of_comparison,
    ``Tate.arithmetic_of_comparison,
    ``Tate.generated_twist,
    ``Tate.twist_et,
    ``Tate.FieldBase.c1Q_qbar,
    ``Tate.FieldBase.single_BET_c1,
    ``Tate.FieldBase.exists_twisted_basis,
    ``Tate.FieldBase.exists_norm_c1Z,
    ``Tate.FieldBase.ground_iff,
    ``Tate.FieldBase.divisorSpan_le_potential,
    ``Tate.lens_mem_hodge_span,
    ``Tate.FieldBase.finite_mem_hodge_span,
    ``Tate.FieldBase.exists_embedding,
    ``Tate.FieldBase.geometric_of_specialization,
    ``Tate.lift_finite_orbit,
    ``Tate.FieldBase.semisimple_rhoTw,
    ``Tate.FieldBase.pull_etLift,
    ``Tate.FieldBase.arithmetic_of_specialization,
    ``Tate.NoInvariants.of_exact,
    ``Tate.NoInvariants.of_scalar_mem_zSubgroupClosure_map,
    ``Tate.FieldBase.potential_le_range_sn,
    ``Tate.FieldBase.geometric_of_lowest,
    ``Tate.FieldBase.arithmetic_of_lowest,
    ``Tate.FieldBase.etGaugeHom,
    ``Tate.FieldBase.etGaugeAt_twist,
    ``Tate.FieldBase.etToBetti_finite_iff,
    ``Tate.FieldBase.potential_le_range_of_gauge,
    ``Tate.FieldBase.noInvariants_projective_of_specialization,
    ``Tate.FieldBase.noInvariants_cell,
    ``Tate.FieldBase.noInvariants_kernel_snc,
    ``Tate.FieldBase.vanish_on_kernel_snc,
    ``Tate.FieldBase.pdPair_snc,
    ``Tate.FieldBase.mem_range_pullB_iff_dualPairB,
    ``Tate.FieldBase.dualPairB_twist_fixed,
    ``Tate.FieldBase.liftsFixed_open,
    ``Tate.FieldBase.liftsFixed_snc,
    ``Tate.FieldBase.potential_le_range_of_specialization,
    ``Tate.FieldBase.geometric_open_of_specialization,
    ``Tate.FieldBase.arithmetic_open_of_specialization]
  for n in results do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do
        throwError "{n} depends on an unexpected axiom {a}"
    logInfo m!"{n} uses {axioms}"
