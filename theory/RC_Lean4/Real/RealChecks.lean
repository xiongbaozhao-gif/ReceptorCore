import Batch
import BatchPhysical
import BinaryIO
import Bridge
import Capacity
import Certificate
import Conclusion
import Convergence
import Coverage
import Direction
import Effective
import EndToEnd
import ErrorBounds
import Execution
import FarkasFull
import FiniteDomain
import Gaussian
import InvariantDomain
import InverseLink
import Iteration
import JointObjective
import KPlus
import Kernel
import LocalLink
import Locality
import Observation
import Optimization
import Prior
import Protocol
import RationalRC
import Reachable
import RealGaussian
import RepairLink
import ResponseDetail
import Restricted
import Risk
import SampleLink
import Scope
import ScoreDerivative
import Sensitivity
import Separation
import StableReadout
import SupRow
import TapeCode
import TapeLayers
import TargetValue
import Trajectory
import Universal
import Weighted

-- Batch.lean
#check RC.Batch.prefix_run
#check RC.Batch.prefix_fit
#check RC.Batch.minimum_table

-- BatchPhysical.lean
#check RC.BatchPhysical.boundary_step
#check RC.BatchPhysical.boundary_run
#check RC.BatchPhysical.covariance
#check RC.BatchPhysical.sharp_margin
#check RC.BatchPhysical.visible_decision
#check RC.BatchPhysical.theorem_4_7
#print axioms RC.BatchPhysical.theorem_4_7
#check RC.BatchPhysical.prefix_count
#check RC.BatchPhysical.corollary_4_1
#print axioms RC.BatchPhysical.corollary_4_1
#check RC.BatchPhysical.prediction_eq
#check RC.BatchPhysical.deploy_least
#check RC.BatchPhysical.certified_bipolar
#check RC.BatchPhysical.theorem_4_12
#print axioms RC.BatchPhysical.theorem_4_12
#check RC.BatchPhysical.prediction_risk
#check RC.BatchPhysical.iid_minimum_bipolar

-- BinaryIO.lean
#check RC.BinaryIO.nonempty_code
#check RC.BinaryIO.decoding
#check RC.BinaryIO.distinct
#check RC.BinaryIO.aligned
#check RC.BinaryIO.machine
#print axioms RC.BinaryIO.machine
#check RC.BinaryIO.binary_graph
#print axioms RC.BinaryIO.binary_graph
#check RC.BinaryIO.nonhalting
#print axioms RC.BinaryIO.nonhalting

-- Bridge.lean
#check RC.Bridge.clip_eq
#check RC.Bridge.nodes_univ
#check RC.Bridge.node_count
#check RC.Bridge.dot_eq
#check RC.Bridge.distance_eq
#check RC.Bridge.drive_eq
#check RC.Bridge.perturbed_eq
#check RC.Bridge.step_eq
#check RC.Bridge.step_encoded
#check RC.Bridge.run_encoded
#check RC.Bridge.perturbed_run
#check RC.Bridge.gaussian_realization

-- Capacity.lean
#check RC.Capacity.member_prefix
#check RC.Capacity.predecessor
#check RC.Capacity.state_exact
#check RC.Capacity.fit
#check RC.Capacity.assign
#check RC.Capacity.rename_pad
#check RC.Capacity.from_table
#check RC.Capacity.theorem_4_9
#print axioms RC.Capacity.theorem_4_9
#check RC.Capacity.observed_only
#check RC.Capacity.prefix_capacity
#check RC.Capacity.first_exists
#check RC.Capacity.first_minimal
#check RC.Capacity.first_to_all_lengths

-- Certificate.lean
#check RC.Certificate.transpose
#check RC.Certificate.weighted
#check RC.Certificate.supported_conflict
#check RC.Certificate.outer_infeasible
#print axioms RC.Certificate.outer_infeasible
#check RC.Certificate.repair_cut
#print axioms RC.Certificate.repair_cut
#check RC.Certificate.residual_conflict
#print axioms RC.Certificate.residual_conflict
#check RC.Certificate.bilinear_envelope

-- Conclusion.lean
#check RC.RealGaussian.trained_gaussian

-- Convergence.lean
#check RC.Convergence.violation_nonneg
#check RC.Convergence.violation_continuous
#check RC.Convergence.violation_zero
#check RC.Convergence.violation_le_norm
#check RC.Convergence.closed_admissible
#check RC.Convergence.convex_admissible
#check RC.Convergence.minimum_le
#check RC.Convergence.minimum_unique
#check RC.Convergence.minimum_exists
#check RC.Convergence.quadratic_remainder
#check RC.Convergence.one_step
#check RC.Convergence.convergence_of_minimum
#check RC.Convergence.minimum_iteration
#print axioms RC.Convergence.minimum_iteration

-- Coverage.lean
#check RC.Coverage.geometric_count
#check RC.Coverage.exact_window
#check RC.Coverage.exact_sample_count
#print axioms RC.Coverage.exact_sample_count
#check RC.Coverage.total_corrections
#print axioms RC.Coverage.total_corrections
#check RC.Coverage.per_stage_nodes
#check RC.Coverage.physical_growth
#print axioms RC.Coverage.physical_growth

-- Direction.lean
#check RC.Direction.coordinate
#check RC.Direction.scaled_step
#check RC.Direction.region_from_center
#print axioms RC.Direction.region_from_center

-- Effective.lean
#check RC.Effective.constant
#check RC.Effective.Represents.add
#check RC.Effective.Represents.mul
#check RC.Effective.Represents.le
#check RC.Effective.branch
#check RC.Effective.Represents.clipped
#check RC.Effective.sum
#check RC.Effective.full_step
#print axioms RC.Effective.full_step
#check RC.Effective.finite_steps
#print axioms RC.Effective.finite_steps
#check RC.Effective.rational_threshold

-- EndToEnd.lean
#check RC.EndToEnd.valid_exists
#check RC.EndToEnd.select_valid
#check RC.EndToEnd.accept
#check RC.EndToEnd.activation_eq
#check RC.EndToEnd.offset_pos
#check RC.EndToEnd.encoded_norm
#check RC.EndToEnd.quadratic_eq
#check RC.EndToEnd.uniform_readout
#print axioms RC.EndToEnd.uniform_readout
#check RC.EndToEnd.table_eval
#check RC.EndToEnd.table_size
#check RC.EndToEnd.state_exact
#check RC.EndToEnd.trained_ready
#check RC.EndToEnd.covered_eval
#check RC.EndToEnd.trained_acceptance
#print axioms RC.EndToEnd.trained_acceptance
#check RC.EndToEnd.trained_decision
#print axioms RC.EndToEnd.trained_decision
#check RC.EndToEnd.initial_decision
#print axioms RC.EndToEnd.initial_decision
#check RC.EndToEnd.earliest_merge

-- ErrorBounds.lean
#check RC.ErrorBounds.errorBound_zero
#check RC.ErrorBounds.errorBound_succ
#check RC.ErrorBounds.product_estimate
#check RC.ErrorBounds.geometric_succ
#check RC.ErrorBounds.geometric_estimate
#check RC.ErrorBounds.geometric_limit
#check RC.ErrorBounds.limsup_estimate
#check RC.ErrorBounds.theorem_4_15
#print axioms RC.ErrorBounds.theorem_4_15
#check RC.ErrorBounds.edited
#check RC.ErrorBounds.exact_edited

-- Execution.lean
#check RC.Execution.step_bound
#check RC.Execution.error_recurrence
#check RC.Execution.alignment_jump
#check RC.Execution.budget
#check RC.Execution.score_bound
#check RC.Execution.margin_transfer
#check RC.Execution.correct_symbol
#check RC.Execution.correct_silence

-- FarkasFull.lean
#check RC.FarkasFull.row_nonnegative
#check RC.FarkasFull.dot_unit
#check RC.FarkasFull.dot_zero_row
#check RC.FarkasFull.dot_pair
#check RC.FarkasFull.eliminated
#check RC.FarkasFull.back_substitute
#check RC.FarkasFull.residual
#check RC.FarkasFull.extend_point
#check RC.FarkasFull.pivot_step
#check RC.FarkasFull.lift_certificate
#check RC.FarkasFull.alternative
#check RC.FarkasFull.equation_4_2
#print axioms RC.FarkasFull.equation_4_2
#check RC.FarkasFull.gain_nonnegative
#check RC.FarkasFull.le_gain
#check RC.FarkasFull.gain_exact
#check RC.FarkasFull.binary_sum
#check RC.FarkasFull.gain_bound
#check RC.FarkasFull.edit_count
#print axioms RC.FarkasFull.edit_count
#check RC.FarkasFull.no_edit

-- FiniteDomain.lean
#check RC.FiniteDomain.exact_fit
#check RC.FiniteDomain.realize
#print axioms RC.FiniteDomain.realize

-- Gaussian.lean
#check RC.Gaussian.inverse_spd
#check RC.Gaussian.square_nonnegative
#check RC.Gaussian.square_zero
#check RC.Gaussian.maximum_at_center
#check RC.Gaussian.strictly_decreasing
#check RC.Gaussian.eligible
#check RC.Gaussian.along
#check RC.Gaussian.farther
#check RC.Gaussian.ellipsoid
#check RC.Gaussian.selection_matrix
#check RC.Gaussian.same_selected
#check RC.Gaussian.invisible
#check RC.Gaussian.area_rule
#check RC.Gaussian.one_group_convex
#check RC.Gaussian.target_iff
#check RC.Gaussian.target_decision
#check RC.Gaussian.silence
#check RC.Gaussian.target_invisible
#check RC.Gaussian.collapse
#check RC.Gaussian.no_negative_threshold
#check RC.Gaussian.tolerance
#check RC.Gaussian.score_decreases
#check RC.Gaussian.replace_unread

-- InvariantDomain.lean
#check RC.ErrorBounds.on_domain
#print axioms RC.ErrorBounds.on_domain

-- InverseLink.lean
#check RC.InverseLink.affine_mv
#check RC.InverseLink.lin_add
#check RC.InverseLink.receiver_exact
#check RC.InverseLink.physical_affine
#print axioms RC.InverseLink.physical_affine
#check RC.InverseLink.fixed_branch
#check RC.InverseLink.live_step
#check RC.InverseLink.live_context_step
#check RC.InverseLink.frozen_step
#check RC.InverseLink.context_agrees
#check RC.InverseLink.inputs_agree
#check RC.InverseLink.necessary_tests
#check RC.InverseLink.sufficient_tests
#check RC.InverseLink.closed_loop_iff
#print axioms RC.InverseLink.closed_loop_iff
#check RC.InverseLink.margin_strict
#check RC.InverseLink.margins_decode
#check RC.InverseLink.required_behavior
#check RC.InverseLink.margin_execution
#print axioms RC.InverseLink.margin_execution
#check RC.InverseLink.live_range
#check RC.InverseLink.partial_feedback_iff
#print axioms RC.InverseLink.partial_feedback_iff

-- Iteration.lean
#check RC.Effective.Represents.comp
#check RC.Effective.decoded
#check RC.Effective.assemble
#check RC.Effective.uniform_time
#print axioms RC.Effective.uniform_time
#check RC.Effective.uniform_threshold
#print axioms RC.Effective.uniform_threshold

-- JointObjective.lean
#check RC.JointObjective.run_follows
#check RC.JointObjective.window_unique
#check RC.JointObjective.explicit_iff
#check RC.JointObjective.fixed_candidate_iff
#check RC.JointObjective.joint_costs_eq
#check RC.JointObjective.optimum_iff
#check RC.JointObjective.minimizers_eq
#check RC.JointObjective.equation_2_4
#print axioms RC.JointObjective.equation_2_4

-- KPlus.lean
#check RC.KPlus.node_count
#check RC.KPlus.select_symbol
#check RC.KPlus.bit
#check RC.KPlus.phi_clip
#check RC.KPlus.block_product
#check RC.KPlus.aligned_step
#check RC.KPlus.one_step
#check RC.KPlus.run_exact
#check RC.KPlus.output_coordinate
#check RC.KPlus.correct_error
#check RC.KPlus.wrong_error
#check RC.KPlus.gaussian_strict
#check RC.KPlus.realization
#check RC.KPlus.transfer

-- Kernel.lean
#check RC.Kernel.hot_apply
#check RC.Kernel.hot_injective
#check RC.Kernel.lift_hot
#check RC.Kernel.suffix_hot
#check RC.Kernel.suffix_append
#check RC.Kernel.observe_hot
#check RC.Kernel.protected_iff
#check RC.Kernel.invisible_iff
#check RC.Kernel.kernel_local_inverse
#print axioms RC.Kernel.kernel_local_inverse
#check RC.Kernel.castMatrix_apply
#check RC.Kernel.cast_rank
#check RC.Kernel.physical_rank
#print axioms RC.Kernel.physical_rank

-- LocalLink.lean
#check RC.LocalLink.Window.path_step
#check RC.LocalLink.Window.realized_iff
#check RC.LocalLink.Window.continue_state
#check RC.LocalLink.Window.response_step
#check RC.LocalLink.Window.state_derivative
#check RC.LocalLink.Window.continue_response
#check RC.LocalLink.Window.continue_derivative
#check RC.LocalLink.Window.derivative
#check RC.LocalLink.Window.computed_jacobian
#print axioms RC.LocalLink.Window.computed_jacobian
#check RC.LocalLink.Window.localData
#check RC.LocalLink.Window.unique_step
#check RC.LocalLink.Window.rollout_convergence
#print axioms RC.LocalLink.Window.rollout_convergence
#check RC.LocalLink.Window.row_derivative
#check RC.LocalLink.Window.conservative_iff
#check RC.LocalLink.Window.conservative_rollout
#check RC.LocalLink.Window.row_remainder
#check RC.LocalLink.Window.smooth_conservative_rollout
#print axioms RC.LocalLink.Window.smooth_conservative_rollout
#check RC.LocalLink.Weights.joint_differentiable
#print axioms RC.LocalLink.Weights.joint_differentiable
#check RC.LocalLink.Weights.branch

-- Locality.lean
#check RC.Locality.support
#check RC.Locality.time_path
#print axioms RC.Locality.time_path
#check RC.Locality.saturation_cancels

-- Observation.lean
#check RC.Observation.separates_iff
#print axioms RC.Observation.separates_iff
#check RC.Observation.probes_agree
#print axioms RC.Observation.probes_agree
#check RC.Observation.complete_coverage
#print axioms RC.Observation.complete_coverage
#check RC.Observation.agreement_iff
#print axioms RC.Observation.agreement_iff
#check RC.Observation.certified_physical
#print axioms RC.Observation.certified_physical

-- Optimization.lean
#check RC.Optimization.positive_definite
#check RC.Optimization.projection_unique
#check RC.Optimization.projection_exists_unique
#check RC.Optimization.independent_iff
#check RC.Optimization.independent_projections
#check RC.Optimization.prune_iff
#check RC.Optimization.prune_minimizers
#check RC.Optimization.row_closed
#check RC.Optimization.lin_combination
#check RC.Optimization.row_convex
#check RC.Optimization.unique_trajectory_implementation
#print axioms RC.Optimization.unique_trajectory_implementation

-- Prior.lean
#check RC.Prior.count_bound
#check RC.Prior.log_capacity
#check RC.Prior.theorem_4_13
#print axioms RC.Prior.theorem_4_13
#check RC.Prior.saved_budget
#check RC.Prior.pool_risk
#check RC.Prior.old_evidence
#check RC.Prior.capacity_monotone

-- Protocol.lean
#check RC.Protocol.strict_decodes
#check RC.Protocol.positive_margin
#check RC.Protocol.feedback_branch
#check RC.Protocol.eliminate_trajectory
#check RC.Protocol.propagation

-- RationalRC.lean
#check RC.Rational.sat_id
#check RC.Rational.sat_bot
#check RC.Rational.sat_top
#check RC.Rational.sat_box
#check RC.Rational.conjugate
#check RC.Rational.physical
#check RC.Rational.with_input
#check RC.Rational.all_inputs
#check RC.Rational.fixed
#check RC.Rational.coord
#check RC.Rational.Aff.add
#check RC.Rational.Aff.scale
#check RC.Rational.Aff.sub
#check RC.Rational.Aff.total
#check RC.Rational.Aff.rewire
#check RC.Rational.Layer.matrix
#check RC.Rational.pipe_four

-- Reachable.lean
#check RC.Reachable.stack_entry
#check RC.Reachable.derivative
#check RC.Reachable.expansion
#check RC.Reachable.rollout_minimum
#print axioms RC.Reachable.rollout_minimum
#check RC.Reachable.lagrangian_expansion
#check RC.Reachable.lagrangian_derivative
#check RC.Reachable.stationary_iff
#check RC.Reachable.multiplier_equations
#check RC.Reachable.identity_metric
#check RC.Reachable.identity_solution
#check RC.Reachable.left_rectangular
#check RC.Reachable.rectangular_penrose
#check RC.Reachable.ordinary_minimum
#check RC.Reachable.target_minimum

-- RealGaussian.lean
#check RC.RealGaussian.cast_sumZ
#check RC.RealGaussian.cast_dot
#check RC.RealGaussian.radius_pos
#check RC.RealGaussian.unit_center
#check RC.RealGaussian.squared_distance
#check RC.RealGaussian.drive_exact
#check RC.RealGaussian.noisy_step
#check RC.RealGaussian.real_noise
#check RC.RealGaussian.gaussian_winner
#check RC.RealGaussian.real_gaussian_realization
#print axioms RC.RealGaussian.real_gaussian_realization
#check RC.RealGaussian.real_simplex

-- RepairLink.lean
#check RC.RepairLink.rational_to_real
#print axioms RC.RepairLink.rational_to_real
#check RC.RepairLink.lifted_rows
#check RC.RepairLink.necessary_edit
#print axioms RC.RepairLink.necessary_edit
#check RC.RepairLink.no_unedited_realization

-- ResponseDetail.lean
#check RC.ResponseDetail.matrix_apply
#check RC.ResponseDetail.drive_state
#check RC.ResponseDetail.state_block
#check RC.ResponseDetail.parameter_block
#check RC.ResponseDetail.physical_blocks
#check RC.ResponseDetail.zero
#check RC.ResponseDetail.step
#check RC.ResponseDetail.three_steps
#check RC.ResponseDetail.step_little_o
#check RC.ResponseDetail.third_derivative
#check RC.ResponseDetail.stack_derivative
#check RC.ResponseDetail.little_o
#check RC.ResponseDetail.tangent_iff

-- Restricted.lean
#check RC.Restricted.legal_iff
#check RC.Restricted.class_iff
#check RC.Restricted.equivalence
#check RC.Restricted.append_compatible
#check RC.Restricted.quotient_read
#check RC.Restricted.distinguish
#check RC.Restricted.no_direct_witness
#check RC.Restricted.merge_impossible
#print axioms RC.Restricted.merge_impossible
#check RC.Restricted.sample_realizable
#check RC.Restricted.five_possible
#check RC.Restricted.minimum_two
#check RC.Restricted.five_transitions
#check RC.Restricted.five_identify

-- Risk.lean
#check RC.Risk.table_card
#check RC.Risk.model_card
#check RC.Risk.modelCount_pos
#check RC.Risk.encode_eval
#check RC.Risk.numbered
#check RC.Risk.identified
#check RC.Risk.identify_minimal
#check RC.Risk.Law.empty
#check RC.Risk.Law.compl
#check RC.Risk.Law.mono
#check RC.Risk.Law.union_le
#check RC.Risk.Law.union_bound
#check RC.Risk.correct_mass
#check RC.Risk.fit_probability
#check RC.Risk.one_model
#check RC.Risk.finite_risk
#check RC.Risk.log_sample_bound
#check RC.Risk.model_risk_on
#check RC.Risk.equation_4_10
#print axioms RC.Risk.equation_4_10
#check RC.Risk.selected_risk
#check RC.Risk.Weights.iid
#check RC.Risk.finite_support_risk

-- SampleLink.lean
#check RC.SampleLink.attainable
#check RC.SampleLink.batch_only
#check RC.SampleLink.physical_eq
#check RC.SampleLink.threshold_semantics
#check RC.SampleLink.identify_physical
#print axioms RC.SampleLink.identify_physical
#check RC.SampleLink.iid_minimum_physical
#print axioms RC.SampleLink.iid_minimum_physical

-- Scope.lean
#check RC.Scope.same_clip
#check RC.Scope.diagonal_case
#check RC.Scope.definite
#check RC.Scope.independent_optimum
#print axioms RC.Scope.independent_optimum
#check RC.Scope.not_separable
#print axioms RC.Scope.not_separable
#check RC.Scope.transfer_invariant

-- ScoreDerivative.lean
#check RC.ScoreDerivative.gradient_apply
#check RC.ScoreDerivative.square_derivative
#check RC.ScoreDerivative.square_fderiv
#print axioms RC.ScoreDerivative.square_fderiv
#check RC.ScoreDerivative.group_derivative
#check RC.ScoreDerivative.along_trajectory
#check RC.ScoreDerivative.trajectory_formula
#check RC.ScoreDerivative.distance_margin
#check RC.ScoreDerivative.score_derivative
#check RC.ScoreDerivative.competition_margin
#check RC.ScoreDerivative.silent_margin
#check RC.ScoreDerivative.joint_apply
#check RC.ScoreDerivative.joint_square
#print axioms RC.ScoreDerivative.joint_square
#check RC.ScoreDerivative.joint_threshold
#check RC.ScoreDerivative.joint_score
#print axioms RC.ScoreDerivative.joint_score

-- Sensitivity.lean
#check RC.Sensitivity.scalar_derivative
#check RC.Sensitivity.kink
#check RC.Sensitivity.split_blocks
#check RC.Sensitivity.shared_chain
#check RC.Sensitivity.diagonal_apply
#check RC.Sensitivity.clipped_derivative
#check RC.Sensitivity.step_derivative
#check RC.Sensitivity.fixed_initial
#check RC.Sensitivity.sensitivity
#check RC.Sensitivity.full_jacobian

-- Separation.lean
#check RC.Separation.simplex_iff
#check RC.Separation.dual_coordinates
#check RC.Separation.ray_nonnegative
#check RC.Separation.normalized_multiplier
#check RC.Separation.pull_continuous
#check RC.Separation.support_attained
#check RC.Separation.gap_continuous
#check RC.Separation.maximum_attained
#check RC.Separation.strict_certificate
#check RC.Separation.all_gaps_iff
#check RC.Separation.maximum_iff
#check RC.Separation.equation_4_1
#check RC.Separation.feasible_of_remainder
#check RC.Separation.true_feasible
#check RC.Separation.trajectory_feasible
#check RC.Separation.pull_matrix
#check RC.Separation.matrix_equation_4_1
#print axioms RC.Separation.matrix_equation_4_1

-- StableReadout.lean
#check RC.StableReadout.decode
#check RC.StableReadout.closed_loop
#print axioms RC.StableReadout.closed_loop

-- SupRow.lean
#check RC.SupRow.upper_iff
#check RC.SupRow.real_iff
#check RC.SupRow.delete_iff
#check RC.SupRow.linear_row
#check RC.SupRow.simultaneous

-- TapeCode.lean
#check RC.TapeCode.radix_pos
#check RC.TapeCode.blank
#check RC.TapeCode.extends_blank
#check RC.TapeCode.box
#check RC.TapeCode.cons
#check RC.TapeCode.split
#check RC.TapeCode.pop
#check RC.TapeCode.spaced
#check RC.TapeCode.read_digit
#check RC.TapeCode.head_eq
#check RC.TapeCode.injective

-- TapeLayers.lean
#check RC.TapeLayers.bounded
#check RC.TapeLayers.actual
#check RC.TapeLayers.act_linear
#check RC.TapeLayers.retain
#check RC.TapeLayers.detect_top
#check RC.TapeLayers.exactly_one
#check RC.TapeLayers.mask
#check RC.TapeLayers.four

-- TargetValue.lean
#check RC.TargetValue.realization_iff
#check RC.TargetValue.value_le
#check RC.TargetValue.infinite_iff
#check RC.TargetValue.search_eq
#print axioms RC.TargetValue.search_eq
#check RC.TargetValue.optimal_iff
#print axioms RC.TargetValue.optimal_iff
#check RC.TargetValue.realize_best
#check RC.TransferProduct.expand
#check RC.TransferProduct.telescoping

-- Trajectory.lean
#check RC.Trajectory.clip_range
#check RC.Trajectory.clip_fixed
#check RC.Trajectory.clip_preimage
#print axioms RC.Trajectory.clip_preimage
#check RC.Trajectory.receiving_formula
#check RC.Trajectory.bilinear
#check RC.Trajectory.fixed_input_affine
#check RC.Trajectory.affine_piece
#check RC.Trajectory.exact_trajectory
#print axioms RC.Trajectory.exact_trajectory
#check RC.Trajectory.linear_halfspaces

-- Universal.lean
#check RC.Universal.read_enc
#check RC.Universal.correct_top
#check RC.Universal.rest_code
#check RC.Universal.read_nth
#check RC.Universal.output_finite
#check RC.Universal.initial_bound
#check RC.Universal.fires_iff
#check RC.Universal.out_exact
#check RC.Universal.terminal
#check RC.Universal.reach_iff
#check RC.Universal.compile
#check RC.Universal.theorem_4_8
#print axioms RC.Universal.theorem_4_8

-- Weighted.lean
#check RC.Weighted.SPD.nonneg
#check RC.Weighted.SPD.eq_zero
#check RC.Weighted.SPD.inj
#check RC.Weighted.transpose_pair
#check RC.Weighted.invert_spec
#check RC.Weighted.gram_apply
#check RC.Weighted.gram_into
#check RC.Weighted.gram_pos
#check RC.Weighted.onRange_inj
#check RC.Weighted.pinv_into
#check RC.Weighted.gram_pinv
#check RC.Weighted.project_reachable
#check RC.Weighted.gram_project
#check RC.Weighted.pinv_gram
#check RC.Weighted.penrose
#print axioms RC.Weighted.penrose
#check RC.Weighted.step_stationary
#check RC.Weighted.step_iff
#check RC.Weighted.step_pair
#check RC.Weighted.energy
#check RC.Weighted.gap
#check RC.Weighted.weighted_solution
#print axioms RC.Weighted.weighted_solution
#check RC.Weighted.reachable_positive
#check RC.Weighted.geometry_symmetric
#check RC.Weighted.orthogonal_not_reachable
#check RC.Weighted.equality_minimum
#check RC.Weighted.core_minimum
#check RC.Weighted.closed_convex
