import RC

-- Bounds.lean
#check RC.Online.cumulative_growth
#check RC.Online.ticket_invariant
#check RC.Online.error_bound
#check RC.Online.growth_and_errors
#print axioms RC.Online.growth_and_errors
#check RC.Online.all_lengths
#check RC.Online.permanent
#check RC.Online.final_size

-- Core.lean
#check RC.run_nil
#check RC.run_cons
#check RC.run_append

-- Counting.lean
#check RC.charge_bound

-- Decode.lean
#check RC.Alphabet.digit_surj
#check RC.Alphabet.digit_letterOfDigit
#check RC.Alphabet.code_decode
#check RC.Alphabet.decode_code

-- Deployment.lean
#check RC.Online.deployed_eval
#check RC.Online.taught
#check RC.Online.minimum
#print axioms RC.Online.minimum
#check RC.Online.deployed_correct
#check RC.Online.no_forgetting
#check RC.Online.certified
#print axioms RC.Online.certified

-- Difference.lean
#check RC.Difference.cuts_length
#check RC.Difference.mem_cuts
#check RC.Difference.telescoping
#check RC.Difference.redirect_hit
#check RC.Difference.redirect_miss
#check RC.Difference.edge_expansion
#check RC.Difference.edge_expansion_hot
#print axioms RC.Difference.edge_expansion_hot
#check RC.Difference.least_safe
#check RC.Difference.old_at_source
#check RC.Difference.new_at_source
#check RC.Difference.stable_suffix
#check RC.Difference.no_divergence
#check RC.Difference.multiple_tasks
#check RC.Difference.equal_length_tasks
#check RC.Difference.preserve_earlier
#check RC.Difference.first_divergence
#print axioms RC.Difference.first_divergence
#check RC.Difference.first_divergence_exists
#check RC.Difference.local_inverse
#check RC.Difference.local_inverse_hot
#print axioms RC.Difference.local_inverse_hot

-- Extension.lean
#check RC.Extension.states_length
#check RC.Extension.finRange_complete
#check RC.Extension.finRange_nodup
#check RC.Extension.states_complete
#check RC.Extension.states_nodup
#check RC.Extension.run_old
#check RC.Extension.old_response
#check RC.Extension.track_succ
#check RC.Extension.copy_response
#check RC.Extension.single_edit
#check RC.Extension.appendix_A
#check RC.Extension.preserve_taught

-- Generalization.lean
#check RC.length_of_embedding
#check RC.suffix_eq_of_state_eq
#check RC.separated_minimal
#check RC.behaviorClass_eq_iff
#check RC.future_step
#check RC.quotient_resp
#check RC.quotient_exact
#check RC.quotient_minimal
#print axioms RC.quotient_minimal
#check RC.depth_step
#check RC.distinguishing_bound
#check RC.joined_left
#check RC.joined_right
#check RC.machines_agree
#check RC.generalization
#print axioms RC.generalization
#check RC.generalization_uniform

-- Invariant.lean
#check RC.Online.Base.next
#check RC.Online.initial_ok
#check RC.Online.finish
#check RC.Online.at_edge
#check RC.Online.split_certificate
#check RC.Online.Pending.afterCopy
#check RC.Online.Pending.withDestination
#check RC.Online.Pending.terminal

-- Learner.lean
#check RC.Online.choose_some
#check RC.Online.choose_none
#check RC.Online.find_cut

-- Network.lean
#check RC.Online.Valid.run_mem
#check RC.Online.Valid.reach_mem
#check RC.Online.app_mono
#check RC.Online.down_run
#check RC.Online.Valid.reach_le
#check RC.Online.Valid.least
#check RC.Online.reach_app
#check RC.Online.answer_app
#check RC.Online.Valid.early
#check RC.Online.Valid.avoids
#check RC.Online.agree_on_path
#check RC.Online.Valid.redirect
#check RC.Online.shorter
#check RC.Online.Valid.copy
#check RC.Online.Valid.copy_eq
#check RC.Online.Valid.relabel
#check RC.Online.Valid.relabel_old
#check RC.Online.Valid.relabel_new

-- Order.lean
#check RC.Alphabet.bounds
#check RC.Alphabet.begin_mono
#check RC.Alphabet.length_bound
#check RC.Alphabet.short
#check RC.Alphabet.cons_lt
#check RC.Alphabet.len_le
#check RC.Alphabet.code_inj
#check RC.Alphabet.app
#check RC.Alphabet.left
#check RC.Alphabet.right

-- Physical.lean
#check RC.Physical.nodes_length
#check RC.Physical.nodes_complete
#check RC.Physical.nodes_nodup
#check RC.Physical.sumZ_sub
#check RC.Physical.sumZ_twice
#check RC.Physical.dot_sub
#check RC.Physical.dot_twice
#check RC.Physical.bipolar
#check RC.Physical.cancel_except
#check RC.Physical.row_phi
#check RC.Physical.drive_matrix
#check RC.Physical.sumZ_zero
#check RC.Physical.drive_phi
#check RC.Physical.step_phi
#check RC.Physical.run_phi
#check RC.Physical.rational_margin
#check RC.Physical.sumZ_same
#check RC.Physical.sumZ_diff_one
#check RC.Physical.delta_D
#check RC.Physical.physical_rank_one
#check RC.Physical.square_nonneg
#check RC.Physical.bits_nonneg
#check RC.Physical.bit_square
#check RC.Physical.readout_nonzero
#check RC.Physical.readout_phi
#check RC.Physical.unique_winner
#check RC.Physical.physical_realization
#print axioms RC.Physical.physical_realization
#check RC.Physical.Simplex.mass_cons
#check RC.Physical.Simplex.vanishes
#check RC.Physical.Simplex.basis_coordinate
#check RC.Physical.Simplex.exact_support
#check RC.Physical.Simplex.exact_hull
#check RC.Physical.Simplex.feasible_iff_legal
#check RC.Physical.Simplex.simplex_machine
#print axioms RC.Physical.Simplex.simplex_machine
#check RC.Physical.Simplex.failure_certificate
#check RC.Physical.no_input
#check RC.Physical.sumZ_scale
#check RC.Physical.move_scale
#check RC.Physical.dot_scale
#check RC.Physical.noisy_run

-- Repair.lean
#check RC.Online.repair_correct

-- Restriction.lean
#check RC.attach_nodup
#check RC.attach_cover
#check RC.restrict_run
#check RC.restrict_resp
#check RC.restrict_eval
#check RC.generalization_on
#check RC.generalization_uniform_on
#check RC.quotient_minimal_on
#check RC.separated_minimal_on

-- Search.lean
#check RC.PairSearch.mem_pairs
#check RC.PairSearch.test_spec
#check RC.PairSearch.advance_valid
#check RC.PairSearch.compute_valid
#check RC.earlierPairs_spec
#check RC.earlierEq_spec

-- Snapshot.lean
#check RC.Online.Valid.prefix_named
#check RC.Online.Valid.name_length_lt
#check RC.Online.unpack_pack
#check RC.Online.Exterior.redirect
#check RC.Online.Exterior.copy
#check RC.Online.Exterior.relabel
#check RC.Online.Exterior.repair_ok
#check RC.Online.exterior_train
#check RC.Online.unpack_pack_train
#check RC.Online.snapshot_step_train
#check RC.Online.snapshot_train_eq
#check RC.Online.snapshot_exact
#print axioms RC.Online.snapshot_exact
#check RC.Online.snapshot_next
#check RC.Online.TableShape.edgeCount
#check RC.Online.pack_shape
#check RC.Online.snapshot_shape
#check RC.Online.snapshot_size_bound

-- Stream.lean
#check RC.Online.Blocked.next
#check RC.Online.Correct.excludes
#check RC.Online.Correct.separated
#check RC.Online.Correct.minimal
#check RC.Online.Correct.le_classes
#check RC.Online.Pending.reject
#check RC.Online.update_error
#check RC.Online.update_ok
#check RC.Online.theorem_three
#print axioms RC.Online.theorem_three
#check RC.Online.train_inclusion
#check RC.Online.only_observed

-- Transfer.lean
#check RC.Online.Change.changed
#check RC.Online.Change.only_edge
#check RC.Online.Change.safe_reach
#check RC.Online.Change.shared_paths
#check RC.Online.Change.transfer
#check RC.Online.Change.shared_correction
#check RC.Online.choose_least
#check RC.Online.choose_iff_least
