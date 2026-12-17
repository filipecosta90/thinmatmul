import ThinMatmul
open ThinMatmul
#print axioms Narrow.rectangular
#print axioms Panel.thin_work
#print axioms Interpolate.batch
#print axioms MarkedRows.marked_rows
#print axioms FixedExponent.fixed_exponent
#print axioms Construction.fixed_exponent
#print axioms Boundary.optimize
#check Narrow.rectangular
#check FixedExponent.fixed_exponent
#check Construction.fixed_exponent
#print axioms FixedConstruction.fixed_exponent
#print axioms MultiState.all_fields
#print axioms MultiState.realize
#print axioms Panel.signed_panel
#print axioms BinarySplit.two_diagonal_blocks
#print axioms BinarySplit.batch
#print axioms Gains.binary_gains
#print axioms OuterBlocks.combining_copies
#print axioms ReaderSwap.first_move
#print axioms ReaderSwap.second_move
#print axioms Fourier.Algebra.run
#check FixedConstruction.fixed_exponent
#print axioms PackedRam.product_correct
#print axioms PackedRam.packed_universal
#print axioms PackedRam.packed_scalar
#print axioms PackedRam.tensor_bound
#print axioms IntegralCombine.combining_lists
#print axioms PackedRam.packed
#print axioms PackedRam.Integer.modulo
#print axioms PackedDigit.Sum.testing_packed_digits
#print axioms PackedHistory.bit_capacity
#print axioms PackedHistory.packed_histories
#print axioms PackedHistory.Active.binary_block
#print axioms PackedPool.pooled_block
#print axioms PackedPool.pooled_group
#print axioms ReaderResidue.input_entry
#print axioms ReaderResidue.output_entry
#print axioms ReaderResidue.readerMatrix
#print axioms ReaderResidue.Rounds.tail
#print axioms ReaderResidue.History.fibers
#print axioms Window.Split.padded
#print axioms Window.Split.run_block
#print axioms Window.Split.storage
#print axioms Window.Split.expansion
#print axioms Window.Chart.cancel
#print axioms Window.Sequence.run
#print axioms Window.Sequence.build
#print axioms WindowPower.block_expansion
#print axioms BlockVariance.Reader.Stage.run
#print axioms BlockVariance.Reader.Stage.laws
#print axioms BlockVariance.Reader.Stage.storage
#print axioms BlockVariance.Reader.Stage.short_list
#print axioms BlockVariance.padded_sum
#print axioms PackedRam.Integer.bits_bound
#print axioms PackedRam.Integer.packed
#check PackedDigit.Sum.testing_packed_digits
#check PackedHistory.packed_histories
#check PackedPool.pooled_block
#check Window.Sequence.build
#check BlockVariance.Reader.Stage.storage
#check BlockVariance.Reader.Stage.short_list
#check BlockVariance.padded_sum
#check PackedRam.Integer.packed
#print axioms PackedRestriction.group
#print axioms PackedBranch.Group.restriction
#print axioms PackedBranch.reserved
#print axioms PackedBranch.Parallel.ranked
#print axioms PackedBranch.Parallel.lower_spill
#print axioms PackedBranch.Parallel.upper_spill
#print axioms PackedBranch.Parallel.first_reader
#print axioms PackedBranch.Parallel.second_reader
#print axioms PackedBranch.Parallel.first_ordinary
#print axioms PackedBranch.Parallel.second_ordinary
#print axioms PackedBranch.Parallel.first_exchange
#print axioms PackedBranch.Parallel.second_exchange
#print axioms PackedLink.packed_window
#print axioms ReaderPolicy.DyadicBlock.Budget.read_group
#print axioms ReaderPolicy.DyadicBlock.Budget.entrance_wire
#print axioms ReaderPolicy.DyadicBlock.Dual.all_words
#print axioms ReaderPolicy.DyadicBlock.Dual.rounding
#print axioms ReaderPolicy.DyadicBlock.Dual.Slice.joint
#print axioms ReaderPolicy.Setup.simultaneous
#print axioms ReaderPolicy.WindowData.mask
#print axioms ReaderPolicy.WindowData.supported
#print axioms ReaderPolicy.WindowData.compose
#print axioms ReaderPolicy.Residues.productData
#print axioms BlockVariance.Reader.Control.stage
#print axioms BlockVariance.Reader.Control.exact_once
#print axioms BlockVariance.Reader.Control.tensor_on_trace
#print axioms Layer.Sparse.correct
#print axioms WindowPower.Table.read_eq
#print axioms WindowPower.Table.cost_bound
#print axioms ReaderPolicy.DyadicBlock.Budget.generated
#print axioms ReaderPolicy.DyadicBlock.Budget.Block.generated
#print axioms WindowPower.Reset.tensor
#print axioms WindowPath.dyadic_product
#print axioms Copies.Margins.finite
#print axioms ThreeSteps.base_case
#print axioms ThreeSteps.transfer
#print axioms ThreeSteps.compose
#check PackedBranch.Group.restriction
#check ReaderPolicy.DyadicBlock.Budget.read_group
#check ReaderPolicy.DyadicBlock.Dual.all_words
#check ReaderPolicy.DyadicBlock.Dual.Slice.joint
#check ReaderPolicy.WindowData.compose
#check ReaderPolicy.DyadicBlock.Budget.Block.generated
#check WindowPath.dyadic_product
#check Copies.Margins.finite
#check ThreeSteps.compose
#print axioms ReaderPolicy.DyadicBlock.Budget.physicalBlock
#print axioms PackedBranch.Parallel.canonical
#print axioms PackedBranch.Parallel.configurations
#print axioms ReaderPolicy.WindowData.legal_of_initial
#print axioms ReaderPolicy.WindowData.tensor
#print axioms ReaderPolicy.DyadicBlock.Budget.physical_read
#print axioms WindowPath.changing_product
#check PackedBranch.Parallel.configurations
#check ReaderPolicy.DyadicBlock.Budget.physicalBlock
#check ReaderPolicy.DyadicBlock.Budget.physical_read
#check WindowPath.changing_product
#print axioms PackedReserve.bar_floor
#print axioms PackedReserve.unused
#print axioms PackedReserve.scheduled
#print axioms PackedReserve.group
#print axioms IntegralLayers.FourierPower.clear
#print axioms IntegralLayers.prefix_execution
#print axioms IntegralLayers.same_choices
#print axioms IntegralLayers.grade
#print axioms IntegralLayers.polynomial
#print axioms IntegralLayers.synchronize_active
#print axioms IntegralLayers.descend
#print axioms IntegralList.ListForm.projection
#print axioms IntegralList.ListForm.shortcut
#print axioms IntegralList.result
#print axioms IntegralList.square_correct
#print axioms IntegralList.finite
#check PackedReserve.group
#check IntegralLayers.FourierPower.clear
#check IntegralLayers.descend
#check IntegralList.ListForm.projection
#check IntegralList.ListForm.shortcut
#check IntegralList.result
#check IntegralList.finite
#check ThinMatmul.GroupedCopies.apply_outer
#print axioms ThinMatmul.GroupedCopies.apply_outer
#check ThinMatmul.GroupedRect.Recipe.grouping
#print axioms ThinMatmul.GroupedRect.Recipe.grouping
#check ThinMatmul.GroupedRect.from_list
#print axioms ThinMatmul.GroupedRect.from_list
#check ThinMatmul.GroupedRect.Combine.selected
#print axioms ThinMatmul.GroupedRect.Combine.selected
#check ThinMatmul.GroupedRect.Combine.transfer
#print axioms ThinMatmul.GroupedRect.Combine.transfer
#check ThinMatmul.GroupedRect.Combine.vector_cost
#print axioms ThinMatmul.GroupedRect.Combine.vector_cost
#check ThinMatmul.GroupedRect.Combine.one_vector
#print axioms ThinMatmul.GroupedRect.Combine.one_vector
#check ThinMatmul.SingleRun.partition
#print axioms ThinMatmul.SingleRun.partition
#check ThinMatmul.SingleRun.intervals
#print axioms ThinMatmul.SingleRun.intervals
#check ThinMatmul.SingleRun.eventually_paid
#print axioms ThinMatmul.SingleRun.eventually_paid
#check ThinMatmul.SingleRun.restriction
#print axioms ThinMatmul.SingleRun.restriction
#check ThinMatmul.SingleRun.three_counts
#print axioms ThinMatmul.SingleRun.three_counts
#check ThinMatmul.SingleRun.price_bound
#print axioms ThinMatmul.SingleRun.price_bound
#check ThinMatmul.WindowPower.Unpadded.tensor_prefix
#print axioms ThinMatmul.WindowPower.Unpadded.tensor_prefix
#check ThinMatmul.WindowPower.Unpadded.same_table
#print axioms ThinMatmul.WindowPower.Unpadded.same_table
#check ThinMatmul.WindowPower.Unpadded.cost_bound
#print axioms ThinMatmul.WindowPower.Unpadded.cost_bound
#check ThinMatmul.ReaderPolicy.DyadicBlock.Budget.unique_history
#print axioms ThinMatmul.ReaderPolicy.DyadicBlock.Budget.unique_history
#check ThinMatmul.SingleRun.total_loss
#print axioms ThinMatmul.SingleRun.total_loss
#check ThinMatmul.SingleRun.initial_copies
#print axioms ThinMatmul.SingleRun.initial_copies
#check ThinMatmul.SingleRun.nonincrease
#print axioms ThinMatmul.SingleRun.nonincrease
#check ThinMatmul.SingleRun.all_prices
#print axioms ThinMatmul.SingleRun.all_prices
#check ThinMatmul.SingleRun.order_budget
#print axioms ThinMatmul.SingleRun.order_budget
#check ThinMatmul.RunClock.Config.timetable
#print axioms ThinMatmul.RunClock.Config.timetable
#check ThinMatmul.RunClock.Config.guard
#print axioms ThinMatmul.RunClock.Config.guard
#check ThinMatmul.RunClock.Config.actual_window
#print axioms ThinMatmul.RunClock.Config.actual_window
#check ThinMatmul.RunClock.Config.rounded
#print axioms ThinMatmul.RunClock.Config.rounded
#check ThinMatmul.RunClock.Config.run_eq
#print axioms ThinMatmul.RunClock.Config.run_eq
#check ThinMatmul.RunClock.Config.group_eq
#print axioms ThinMatmul.RunClock.Config.group_eq
#check ThinMatmul.RunClock.Config.restored
#print axioms ThinMatmul.RunClock.Config.restored
#check ThinMatmul.RunClock.Config.packed_law
#print axioms ThinMatmul.RunClock.Config.packed_law

#check ThinMatmul.SingleRun.transform_cap
#print axioms ThinMatmul.SingleRun.transform_cap

#check ThinMatmul.ShortGrid.exact_size
#print axioms ThinMatmul.ShortGrid.exact_size

#check ThinMatmul.ShortGrid.correct
#print axioms ThinMatmul.ShortGrid.correct

#check ThinMatmul.ShortGrid.maps
#print axioms ThinMatmul.ShortGrid.maps

#check ThinMatmul.ShortGrid.panels
#print axioms ThinMatmul.ShortGrid.panels

#check ThinMatmul.ShortGrid.square
#print axioms ThinMatmul.ShortGrid.square







#check ThinMatmul.Layer.Sparse.forward
#print axioms ThinMatmul.Layer.Sparse.forward

#check ThinMatmul.Layer.Sparse.reverse_leg
#print axioms ThinMatmul.Layer.Sparse.reverse_leg

#check ThinMatmul.PowerDigits.left_join
#print axioms ThinMatmul.PowerDigits.left_join

#check ThinMatmul.PowerDigits.network_allowed
#print axioms ThinMatmul.PowerDigits.network_allowed

#check ThinMatmul.PowerDigits.identity
#print axioms ThinMatmul.PowerDigits.identity

#check ThinMatmul.PathCount.actual
#print axioms ThinMatmul.PathCount.actual

#check ThinMatmul.StoppedList.Data.coefficient
#print axioms ThinMatmul.StoppedList.Data.coefficient

#check ThinMatmul.StoppedList.first
#print axioms ThinMatmul.StoppedList.first

#check ThinMatmul.BoundedBank.first
#print axioms ThinMatmul.BoundedBank.first

#check ThinMatmul.PlainPacket.sparse
#print axioms ThinMatmul.PlainPacket.sparse

#check ThinMatmul.PlainPacket.plain
#print axioms ThinMatmul.PlainPacket.plain

#check ThinMatmul.PathBatch.expand
#print axioms ThinMatmul.PathBatch.expand

#check ThinMatmul.CoordinateBatch.projection
#print axioms ThinMatmul.CoordinateBatch.projection

#check ThinMatmul.CoordinateBatchHeight.projection
#print axioms ThinMatmul.CoordinateBatchHeight.projection

#check ThinMatmul.MergeBatch.merge
#print axioms ThinMatmul.MergeBatch.merge

#check ThinMatmul.MergeBatchHeight.compile
#print axioms ThinMatmul.MergeBatchHeight.compile

#check ThinMatmul.IntegerGates.compile
#print axioms ThinMatmul.IntegerGates.compile

#check ThinMatmul.ClockPlan.Route.realize
#print axioms ThinMatmul.ClockPlan.Route.realize
#check ThinMatmul.ClockPlan.Route.initial_policy
#print axioms ThinMatmul.ClockPlan.Route.initial_policy
#check ThinMatmul.Layer.Split.basisDecode_encode
#print axioms ThinMatmul.Layer.Split.basisDecode_encode
#check ThinMatmul.Layer.Split.basisEncode_decode
#print axioms ThinMatmul.Layer.Split.basisEncode_decode
#check ThinMatmul.BinarySplit.Refinement.same
#print axioms ThinMatmul.BinarySplit.Refinement.same
#check ThinMatmul.SingleRun.Spare.three_runs
#print axioms ThinMatmul.SingleRun.Spare.three_runs
