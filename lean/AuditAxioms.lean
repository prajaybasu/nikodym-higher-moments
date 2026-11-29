module

import all NikodymUniform
import all NikodymScale
import all NikodymOrigin
import all NikodymConditioning
import all NikodymBudget
import all NikodymLargeField
import all NikodymFinite
import all NikodymTheorem
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms NikodymUniform.onto_complement
#print axioms NikodymUniform.nonsquare_no_root
#print axioms NikodymUniform.surviving_tuples
#print axioms NikodymUniform.centered_expand
#print axioms NikodymUniform.indicator_power
#print axioms NikodymUniform.singleton_cancellation
#print axioms NikodymUniform.retained_power
#print axioms NikodymUniform.repeated_labels
#print axioms NikodymUniform.tuple_incidence
#print axioms NikodymUniform.avoid_union
#print axioms NikodymUniform.repair
#print axioms NikodymUniform.power_lipschitz
#print axioms NikodymUniform.power_taylor
#print axioms NikodymUniform.shift_character_product
#print axioms NikodymUniform.collision_count
#print axioms NikodymUniform.fraction_comparison
#print axioms NikodymUniform.sampling
#print axioms NikodymUniform.fibre_count
#print axioms NikodymUniform.avoiding_linear_form
#print axioms NikodymUniform.normalized_quadrics_surject
#print axioms NikodymUniform.averaged_factorial_moment
#print axioms NikodymUniform.tuple_average
#print axioms NikodymUniform.bernoulli_variance
#print axioms NikodymUniform.relative_power_error
#print axioms NikodymUniform.averaged_power_error
#print axioms NikodymUniform.punctured_disjoint
#print axioms NikodymUniform.affine_repair
#print axioms NikodymUniform.nonsquare_shift
#print axioms NikodymUniform.collision_fibre
#print axioms NikodymUniform.bad_quadric_count
#print axioms NikodymUniform.single_quadric
#print axioms NikodymUniform.projective_single_quadric
#print axioms NikodymUniform.pattern_error
#print axioms NikodymUniform.subset_density_moments
#print axioms NikodymUniform.nonsquare_density
#print axioms NikodymUniform.iid_hits
#print axioms NikodymUniform.averaged_joint_hits
#print axioms NikodymUniform.transported_hit
#print axioms NikodymUniform.projective_marginals
#print axioms NikodymUniform.projective_joint_hits
#print axioms NikodymUniform.two_moment_amplification
#print axioms NikodymUniform.projective_power_bound
#print axioms NikodymUniform.restoration_failure
#print axioms NikodymUniform.small_count_probability
#print axioms NikodymUniform.discriminant_uniform
#print axioms NikodymUniform.unique_punctured_root
#print axioms NikodymUniform.restriction_average
#print axioms NikodymUniform.actual_joint_correlation
#print axioms NikodymUniform.partition_moment
#print axioms NikodymUniform.partition_cost
#print axioms NikodymUniform.centered_moment_bound
#print axioms NikodymUniform.quadric_centered_moment
#print axioms NikodymUniform.error_uniform
#print axioms NikodymUniform.higher_central_moments
#print axioms NikodymUniform.translation_evaluation
#print axioms NikodymUniform.affine_pair_hits
#print axioms NikodymUniform.coefficient_threshold
#print axioms NikodymUniform.nikodym_from_good_realization
#print axioms NikodymUniform.rescue_probability
#print axioms NikodymUniform.joint_realization
#print axioms NikodymUniform.independent_factors
#print axioms NikodymUniform.zero_union_law
#print axioms NikodymUniform.hole_moments
#print axioms NikodymUniform.many_dead_lines
#print axioms NikodymUniform.one_zero_rescue
#print axioms NikodymUniform.discriminant_family
#print axioms NikodymUniform.zero_case_probability
#print axioms NikodymUniform.multiple_zero_probability

#print axioms NikodymUniform.direction_mean_lower
#print axioms NikodymUniform.constant_pattern_average
#print axioms NikodymUniform.one_zero_average
#print axioms NikodymUniform.construction_from_bad_budget
#print axioms NikodymUniform.bad_centres_from_origin

#print axioms NikodymUniform.origin_failure_iff
#print axioms NikodymUniform.no_punctured_hit_of_discriminant
#print axioms NikodymUniform.one_zero_failure_implies_rescue_failure
#print axioms NikodymUniform.masked_zero_case_probability
#print axioms NikodymUniform.masked_one_case_probability

#print axioms NikodymUniform.expect_split_coefficients
#print axioms NikodymUniform.expect_split_slot
#print axioms NikodymUniform.failsAtOrigin_reindex
#print axioms NikodymUniform.origin_probability_by_constants

#print axioms NikodymUniform.origin_failure_budget
#print axioms NikodymUniform.eventually_budget
#print axioms NikodymUniform.repair_from_origin_small
-- Check that the field universe is a parameter of the uniform bound.
universe u
#check NikodymUniform.nikodym_uniform.{u}
#print axioms NikodymUniform.nikodym_uniform

/-! Check transitive axiom dependencies for public and private project declarations. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    unless (`NikodymUniform).isPrefixOf modName || (`NikodymScale).isPrefixOf modName ||
        (`NikodymOrigin).isPrefixOf modName || (`NikodymConditioning).isPrefixOf modName ||
        (`NikodymBudget).isPrefixOf modName || (`NikodymLargeField).isPrefixOf modName ||
        (`NikodymFinite).isPrefixOf modName || (`NikodymTheorem).isPrefixOf modName do continue
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} in {modName} depends on unexpected axiom {ax}"
    count := count + 1
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Audited {count} project declarations."
