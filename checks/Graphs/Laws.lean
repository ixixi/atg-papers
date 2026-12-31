module

import all ATG.Types.Entropy
import all ATG.Types.Selection
import all ATG.B.Optimizer
import all ATG.B.Golden
import all ATG.B.Cycle
import all ATG.Graphs.Rules
import all ATG.Graphs.Plane.Rules
import all ATG.Graphs.Alpha
import all ATG.Graphs.Blend
import all ATG.Graphs.BlockMass
import all ATG.Graphs.Bounds
import all ATG.Graphs.Capacity
import all ATG.Graphs.Channel
import all ATG.Graphs.Classes
import all ATG.Graphs.Classification
import all ATG.Graphs.Coarse
import all ATG.Graphs.Coloring
import all ATG.Graphs.Components
import all ATG.Graphs.Conditional
import all ATG.Graphs.Continuous
import all ATG.Graphs.Cover
import all ATG.Graphs.Diagonal
import all ATG.Graphs.Dilute
import all ATG.Graphs.Disclosure
import all ATG.Graphs.Dominance
import all ATG.Graphs.Draw
import all ATG.Graphs.DrawMean
import all ATG.Graphs.Edges
import all ATG.Graphs.Edit
import all ATG.Graphs.EmpiricalMatching
import all ATG.Graphs.EntropyGap
import all ATG.Graphs.Extract
import all ATG.Graphs.Fourier
import all ATG.Graphs.Harmonic
import all ATG.Graphs.Holes
import all ATG.Graphs.Independent
import all ATG.Graphs.Interpolation
import all ATG.Graphs.Invariance
import all ATG.Graphs.Join
import all ATG.Graphs.Kernel
import all ATG.Graphs.ListCopy
import all ATG.Graphs.Loss
import all ATG.Graphs.Matching
import all ATG.Graphs.Maximum
import all ATG.Graphs.Message
import all ATG.Graphs.Near
import all ATG.Graphs.Necessary
import all ATG.Graphs.Orbit
import all ATG.Graphs.OrbitBound
import all ATG.Graphs.Path
import all ATG.Graphs.Perspective
import all ATG.Graphs.Positive
import all ATG.Graphs.Premium
import all ATG.Graphs.Puncture
import all ATG.Graphs.Radix
import all ATG.Graphs.Rare
import all ATG.Graphs.RealMatching
import all ATG.Graphs.Rectangle
import all ATG.Graphs.Refinement
import all ATG.Graphs.Regular
import all ATG.Graphs.Regularization
import all ATG.Graphs.Relabel
import all ATG.Graphs.Relative
import all ATG.Graphs.ReverseBound
import all ATG.Graphs.Rotation
import all ATG.Graphs.RowExample
import all ATG.Graphs.Rows
import all ATG.Graphs.SameLaw
import all ATG.Graphs.Samples
import all ATG.Graphs.Sampling
import all ATG.Graphs.Sharp
import all ATG.Graphs.Single
import all ATG.Graphs.Split
import all ATG.Graphs.Symmetrize
import all ATG.Graphs.Tests
import all ATG.Graphs.Transitive
import all ATG.Graphs.Transport
import all ATG.Graphs.Triangle
import all ATG.Graphs.TypeCover
import all ATG.Graphs.TypeGap
import all ATG.Graphs.Variance
import all ATG.Graphs.Weighted
import all ATG.Graphs.WordEntropy
import all ATG.Graphs.Words
import all ATG.Graphs.Arc
import all ATG.Graphs.BinaryLimit
import all ATG.Graphs.BitMix
import all ATG.Graphs.Common
import all ATG.Graphs.Coprime
import all ATG.Graphs.CycleLimit
import all ATG.Graphs.CycleNumber
import all ATG.Graphs.Dual
import all ATG.Graphs.Effective
import all ATG.Graphs.Erase
import all ATG.Graphs.ErasureMatch
import all ATG.Graphs.Even
import all ATG.Graphs.Filters
import all ATG.Graphs.Gray
import all ATG.Graphs.Individual
import all ATG.Graphs.Limit
import all ATG.Graphs.Mass
import all ATG.Graphs.Minor
import all ATG.Graphs.Mixture
import all ATG.Graphs.Obstruction
import all ATG.Graphs.OneBit
import all ATG.Graphs.PairCount
import all ATG.Graphs.Parity
import all ATG.Graphs.PathNumber
import all ATG.Graphs.Powers
import all ATG.Graphs.ProductCycle
import all ATG.Graphs.RankOne
import all ATG.Graphs.Residual
import all ATG.Graphs.SliceEdges
import all ATG.Graphs.Slope
import all ATG.Graphs.Spread
import all ATG.Graphs.Endpoints
import all ATG.Graphs.ExactCounts
import all ATG.Graphs.FiniteLoss
import all ATG.Graphs.FiniteSteps
import all ATG.Graphs.GraphWitness
import all ATG.Graphs.ListInputs
import all ATG.Graphs.LocalBounds
import all ATG.Graphs.ManyCycles
import all ATG.Graphs.OptimalLaw
import all ATG.Graphs.PowerEquality
import all ATG.Graphs.ResidueFamily
import all ATG.Graphs.SupportLaw
import all ATG.Graphs.TrialCounts
import all ATG.Graphs.TupleChannel

#check ATG.Types.laws
#print ATG.Types.laws
#print axioms ATG.Types.laws

#check ATG.Types.law_le_one
#print ATG.Types.law_le_one
#print axioms ATG.Types.law_le_one

#check ATG.Types.compact_laws
#print ATG.Types.compact_laws
#print axioms ATG.Types.compact_laws

#check ATG.Types.nonempty_laws
#print ATG.Types.nonempty_laws
#print axioms ATG.Types.nonempty_laws

#check ATG.Types.entropy
#print ATG.Types.entropy
#print axioms ATG.Types.entropy

#check ATG.Types.marginal
#print ATG.Types.marginal
#print axioms ATG.Types.marginal

#check ATG.Types.score
#print ATG.Types.score
#print axioms ATG.Types.score

#check ATG.Types.marginal_mem
#print ATG.Types.marginal_mem
#print axioms ATG.Types.marginal_mem

#check ATG.Types.le_marginal
#print ATG.Types.le_marginal
#print axioms ATG.Types.le_marginal

#check ATG.Types.sum_marginal_mul
#print ATG.Types.sum_marginal_mul
#print axioms ATG.Types.sum_marginal_mul

#check ATG.Types.entropy_eq
#print ATG.Types.entropy_eq
#print axioms ATG.Types.entropy_eq

#check ATG.Types.negMulLog_le
#print ATG.Types.negMulLog_le
#print axioms ATG.Types.negMulLog_le

#check ATG.Types.negMulLog_lt
#print ATG.Types.negMulLog_lt
#print axioms ATG.Types.negMulLog_lt

#check ATG.Types.entropy_le_cross
#print ATG.Types.entropy_le_cross
#print axioms ATG.Types.entropy_le_cross

#check ATG.Types.entropy_lt_cross
#print ATG.Types.entropy_lt_cross
#print axioms ATG.Types.entropy_lt_cross

#check ATG.Types.marginal_support
#print ATG.Types.marginal_support
#print axioms ATG.Types.marginal_support

#check ATG.Types.continuous_entropy
#print ATG.Types.continuous_entropy
#print axioms ATG.Types.continuous_entropy

#check ATG.Types.continuous_marginal
#print ATG.Types.continuous_marginal
#print axioms ATG.Types.continuous_marginal

#check ATG.Types.continuous_score
#print ATG.Types.continuous_score
#print axioms ATG.Types.continuous_score

#check ATG.Types.exists_max_score
#print ATG.Types.exists_max_score
#print axioms ATG.Types.exists_max_score

#check ATG.Types.SameConditional
#print ATG.Types.SameConditional
#print axioms ATG.Types.SameConditional

#check ATG.Types.MarginalConcave
#print ATG.Types.MarginalConcave
#print axioms ATG.Types.MarginalConcave

#check ATG.Types.thin_mass
#print ATG.Types.thin_mass
#print axioms ATG.Types.thin_mass

#check ATG.Types.one_test
#print ATG.Types.one_test
#print axioms ATG.Types.one_test

#check ATG.Types.two_tests
#print ATG.Types.two_tests
#print axioms ATG.Types.two_tests

#check ATG.B.weight
#print ATG.B.weight
#print axioms ATG.B.weight

#check ATG.B.logSum
#print ATG.B.logSum
#print axioms ATG.B.logSum

#check ATG.B.sum_logSum
#print ATG.B.sum_logSum
#print axioms ATG.B.sum_logSum

#check ATG.B.sum_logSum_self
#print ATG.B.sum_logSum_self
#print axioms ATG.B.sum_logSum_self

#check ATG.B.log_weight
#print ATG.B.log_weight
#print axioms ATG.B.log_weight

#check ATG.B.score_lt_cross
#print ATG.B.score_lt_cross
#print axioms ATG.B.score_lt_cross

#check ATG.B.tilt
#print ATG.B.tilt
#print axioms ATG.B.tilt

#check ATG.B.tilt_mem
#print ATG.B.tilt_mem
#print axioms ATG.B.tilt_mem

#check ATG.B.marginal_tilt
#print ATG.B.marginal_tilt
#print axioms ATG.B.marginal_tilt

#check ATG.B.entropy_tilt
#print ATG.B.entropy_tilt
#print axioms ATG.B.entropy_tilt

#check ATG.B.tilt_bound
#print ATG.B.tilt_bound
#print axioms ATG.B.tilt_bound

#check ATG.B.weight_lower
#print ATG.B.weight_lower
#print axioms ATG.B.weight_lower

#check ATG.B.positive_of_weight
#print ATG.B.positive_of_weight
#print axioms ATG.B.positive_of_weight

#check ATG.B.optimizer_weights
#print ATG.B.optimizer_weights
#print axioms ATG.B.optimizer_weights

#check ATG.B.logSum_of_constant
#print ATG.B.logSum_of_constant
#print axioms ATG.B.logSum_of_constant

#check ATG.B.certify
#print ATG.B.certify
#print axioms ATG.B.certify

#check ATG.B.max_score_iff
#print ATG.B.max_score_iff
#print axioms ATG.B.max_score_iff

#check ATG.B.unique_max_score
#print ATG.B.unique_max_score
#print axioms ATG.B.unique_max_score

#check ATG.B.leftBit
#print ATG.B.leftBit
#print axioms ATG.B.leftBit

#check ATG.B.rightBit
#print ATG.B.rightBit
#print axioms ATG.B.rightBit

#check ATG.B.gold
#print ATG.B.gold
#print axioms ATG.B.gold

#check ATG.B.gold_pos
#print ATG.B.gold_pos
#print axioms ATG.B.gold_pos

#check ATG.B.inv_phi_sum
#print ATG.B.inv_phi_sum
#print axioms ATG.B.inv_phi_sum

#check ATG.B.centre_sum
#print ATG.B.centre_sum
#print axioms ATG.B.centre_sum

#check ATG.B.gold_mem
#print ATG.B.gold_mem
#print axioms ATG.B.gold_mem

#check ATG.B.gold_marginals
#print ATG.B.gold_marginals
#print axioms ATG.B.gold_marginals

#check ATG.B.gold_weight
#print ATG.B.gold_weight
#print axioms ATG.B.gold_weight

#check ATG.B.gold_optimal
#print ATG.B.gold_optimal
#print axioms ATG.B.gold_optimal

#check ATG.B.gold_threshold
#print ATG.B.gold_threshold
#print axioms ATG.B.gold_threshold

#check ATG.B.Cycle.cell
#print ATG.B.Cycle.cell
#print axioms ATG.B.Cycle.cell

#check ATG.B.Cycle.Word
#print ATG.B.Cycle.Word
#print axioms ATG.B.Cycle.Word

#check ATG.B.Cycle.iid
#print ATG.B.Cycle.iid
#print axioms ATG.B.Cycle.iid

#check ATG.B.Cycle.iid_mem
#print ATG.B.Cycle.iid_mem
#print axioms ATG.B.Cycle.iid_mem

#check ATG.B.Cycle.mark
#print ATG.B.Cycle.mark
#print axioms ATG.B.Cycle.mark

#check ATG.B.Cycle.holes
#print ATG.B.Cycle.holes
#print axioms ATG.B.Cycle.holes

#check ATG.B.Cycle.mark_injective
#print ATG.B.Cycle.mark_injective
#print axioms ATG.B.Cycle.mark_injective

#check ATG.B.Cycle.successor_ne
#print ATG.B.Cycle.successor_ne
#print axioms ATG.B.Cycle.successor_ne

#check ATG.B.Cycle.two_steps_ne
#print ATG.B.Cycle.two_steps_ne
#print axioms ATG.B.Cycle.two_steps_ne

#check ATG.B.Cycle.holes_injective
#print ATG.B.Cycle.holes_injective
#print axioms ATG.B.Cycle.holes_injective

#check ATG.B.Cycle.pair
#print ATG.B.Cycle.pair
#print axioms ATG.B.Cycle.pair

#check ATG.B.Cycle.pair_injective
#print ATG.B.Cycle.pair_injective
#print axioms ATG.B.Cycle.pair_injective

#check ATG.B.Cycle.off_cycle
#print ATG.B.Cycle.off_cycle
#print axioms ATG.B.Cycle.off_cycle

#check ATG.B.Cycle.pair_mass
#print ATG.B.Cycle.pair_mass
#print axioms ATG.B.Cycle.pair_mass

#check ATG.B.Cycle.uniform
#print ATG.B.Cycle.uniform
#print axioms ATG.B.Cycle.uniform

#check ATG.B.Cycle.uniform_pair
#print ATG.B.Cycle.uniform_pair
#print axioms ATG.B.Cycle.uniform_pair

#check ATG.B.Cycle.uniform_mem
#print ATG.B.Cycle.uniform_mem
#print axioms ATG.B.Cycle.uniform_mem

#check ATG.B.Cycle.leftTest
#print ATG.B.Cycle.leftTest
#print axioms ATG.B.Cycle.leftTest

#check ATG.B.Cycle.rightTest
#print ATG.B.Cycle.rightTest
#print axioms ATG.B.Cycle.rightTest

#check ATG.B.Cycle.success
#print ATG.B.Cycle.success
#print axioms ATG.B.Cycle.success

#check ATG.B.Cycle.filter_eq
#print ATG.B.Cycle.filter_eq
#print axioms ATG.B.Cycle.filter_eq

#check ATG.B.Cycle.total_success
#print ATG.B.Cycle.total_success
#print axioms ATG.B.Cycle.total_success

#check ATG.B.Cycle.success_pos
#print ATG.B.Cycle.success_pos
#print axioms ATG.B.Cycle.success_pos

#check ATG.B.Cycle.transfer
#print ATG.B.Cycle.transfer
#print axioms ATG.B.Cycle.transfer

#check ATG.B.Cycle.gold_cell
#print ATG.B.Cycle.gold_cell
#print axioms ATG.B.Cycle.gold_cell

#check ATG.B.Cycle.gold_success
#print ATG.B.Cycle.gold_success
#print axioms ATG.B.Cycle.gold_success

#check ATG.B.Cycle.gold_transfer
#print ATG.B.Cycle.gold_transfer
#print axioms ATG.B.Cycle.gold_transfer

#check ATG.B.Cycle.count_pairs
#print ATG.B.Cycle.count_pairs
#print axioms ATG.B.Cycle.count_pairs

#check ATG.B.Cycle.conditioned
#print ATG.B.Cycle.conditioned
#print axioms ATG.B.Cycle.conditioned

#check ATG.B.Cycle.gold_sixty_four
#print ATG.B.Cycle.gold_sixty_four
#print axioms ATG.B.Cycle.gold_sixty_four

#check ATG.Graphs.reverseSites
#print ATG.Graphs.reverseSites
#print axioms ATG.Graphs.reverseSites

#check ATG.Graphs.Both
#print ATG.Graphs.Both
#print axioms ATG.Graphs.Both

#check ATG.Graphs.middle
#print ATG.Graphs.middle
#print axioms ATG.Graphs.middle

#check ATG.Graphs.WalshRules
#print ATG.Graphs.WalshRules
#print axioms ATG.Graphs.WalshRules

#check ATG.Graphs.System
#print ATG.Graphs.System
#print axioms ATG.Graphs.System

#check ATG.Graphs.walshRules_of_planar
#print ATG.Graphs.walshRules_of_planar
#print axioms ATG.Graphs.walshRules_of_planar

#check ATG.Graphs.system_of_planar
#print ATG.Graphs.system_of_planar
#print axioms ATG.Graphs.system_of_planar

#check ATG.Graphs.walshRules_of_ordinary
#print ATG.Graphs.walshRules_of_ordinary
#print axioms ATG.Graphs.walshRules_of_ordinary

#check ATG.Graphs.middle_wire
#print ATG.Graphs.middle_wire
#print axioms ATG.Graphs.middle_wire

#check ATG.Graphs.reverse_middle_wire
#print ATG.Graphs.reverse_middle_wire
#print axioms ATG.Graphs.reverse_middle_wire

#check ATG.Graphs.both_of_wires
#print ATG.Graphs.both_of_wires
#print axioms ATG.Graphs.both_of_wires

#check ATG.Graphs.both_of_ordinary
#print ATG.Graphs.both_of_ordinary
#print axioms ATG.Graphs.both_of_ordinary

#check ATG.Graphs.system_of_ordinary
#print ATG.Graphs.system_of_ordinary
#print axioms ATG.Graphs.system_of_ordinary

#check ATG.Graphs.ratios
#print ATG.Graphs.ratios
#print axioms ATG.Graphs.ratios

#check ATG.Graphs.alpha
#print ATG.Graphs.alpha
#print axioms ATG.Graphs.alpha

#check ATG.Graphs.coefficient
#print ATG.Graphs.coefficient
#print axioms ATG.Graphs.coefficient

#check ATG.Graphs.ratios_nonempty
#print ATG.Graphs.ratios_nonempty
#print axioms ATG.Graphs.ratios_nonempty

#check ATG.Graphs.ratios_half
#print ATG.Graphs.ratios_half
#print axioms ATG.Graphs.ratios_half

#check ATG.Graphs.ratio_le
#print ATG.Graphs.ratio_le
#print axioms ATG.Graphs.ratio_le

#check ATG.Graphs.alpha_bounds
#print ATG.Graphs.alpha_bounds
#print axioms ATG.Graphs.alpha_bounds

#check ATG.Graphs.coefficient_bounds
#print ATG.Graphs.coefficient_bounds
#print axioms ATG.Graphs.coefficient_bounds

#check ATG.Graphs.alpha_reverse
#print ATG.Graphs.alpha_reverse
#print axioms ATG.Graphs.alpha_reverse

#check ATG.Graphs.ratio_limit_zero
#print ATG.Graphs.ratio_limit_zero
#print axioms ATG.Graphs.ratio_limit_zero

#check ATG.Graphs.ratio_normalized
#print ATG.Graphs.ratio_normalized
#print axioms ATG.Graphs.ratio_normalized

#check ATG.Graphs.three_upper
#print ATG.Graphs.three_upper
#print axioms ATG.Graphs.three_upper

#check ATG.Graphs.balanced_limit
#print ATG.Graphs.balanced_limit
#print axioms ATG.Graphs.balanced_limit

#check ATG.Graphs.balanced_information
#print ATG.Graphs.balanced_information
#print axioms ATG.Graphs.balanced_information

#check ATG.Graphs.balanced_sharp
#print ATG.Graphs.balanced_sharp
#print axioms ATG.Graphs.balanced_sharp

#check ATG.Graphs.best_lower
#print ATG.Graphs.best_lower
#print axioms ATG.Graphs.best_lower

#check ATG.Graphs.convex_laws
#print ATG.Graphs.convex_laws
#print axioms ATG.Graphs.convex_laws

#check ATG.Graphs.empirical_merge
#print ATG.Graphs.empirical_merge
#print axioms ATG.Graphs.empirical_merge

#check ATG.Graphs.Concatenates
#print ATG.Graphs.Concatenates
#print axioms ATG.Graphs.Concatenates

#check ATG.Graphs.blend_empirical
#print ATG.Graphs.blend_empirical
#print axioms ATG.Graphs.blend_empirical

#check ATG.Graphs.ratio_limit
#print ATG.Graphs.ratio_limit
#print axioms ATG.Graphs.ratio_limit

#check ATG.Graphs.concat_concave
#print ATG.Graphs.concat_concave
#print axioms ATG.Graphs.concat_concave

#check ATG.Graphs.batch_undivided
#print ATG.Graphs.batch_undivided
#print axioms ATG.Graphs.batch_undivided

#check ATG.Graphs.empirical_concat
#print ATG.Graphs.empirical_concat
#print axioms ATG.Graphs.empirical_concat

#check ATG.Graphs.corrected
#print ATG.Graphs.corrected
#print axioms ATG.Graphs.corrected

#check ATG.Graphs.corrected_empirical
#print ATG.Graphs.corrected_empirical
#print axioms ATG.Graphs.corrected_empirical

#check ATG.Graphs.comp_elim
#print ATG.Graphs.comp_elim
#print axioms ATG.Graphs.comp_elim

#check ATG.Graphs.typePrice_concave
#print ATG.Graphs.typePrice_concave
#print axioms ATG.Graphs.typePrice_concave

#check ATG.Graphs.corrected_concave
#print ATG.Graphs.corrected_concave
#print axioms ATG.Graphs.corrected_concave

#check ATG.Graphs.degree_product
#print ATG.Graphs.degree_product
#print axioms ATG.Graphs.degree_product

#check ATG.Graphs.blockMass
#print ATG.Graphs.blockMass
#print axioms ATG.Graphs.blockMass

#check ATG.Graphs.blockMass_pos
#print ATG.Graphs.blockMass_pos
#print axioms ATG.Graphs.blockMass_pos

#check ATG.Graphs.count_marginal
#print ATG.Graphs.count_marginal
#print axioms ATG.Graphs.count_marginal

#check ATG.Graphs.block_weight
#print ATG.Graphs.block_weight
#print axioms ATG.Graphs.block_weight

#check ATG.Graphs.tally_card
#print ATG.Graphs.tally_card
#print axioms ATG.Graphs.tally_card

#check ATG.Graphs.block_sum
#print ATG.Graphs.block_sum
#print axioms ATG.Graphs.block_sum

#check ATG.Graphs.block_bound
#print ATG.Graphs.block_bound
#print axioms ATG.Graphs.block_bound

#check ATG.Graphs.empirical_capacity
#print ATG.Graphs.empirical_capacity
#print axioms ATG.Graphs.empirical_capacity

#check ATG.Graphs.gain_formula
#print ATG.Graphs.gain_formula
#print axioms ATG.Graphs.gain_formula

#check ATG.Graphs.gain_empirical
#print ATG.Graphs.gain_empirical
#print axioms ATG.Graphs.gain_empirical

#check ATG.Graphs.gain_flat
#print ATG.Graphs.gain_flat
#print axioms ATG.Graphs.gain_flat

#check ATG.Graphs.deficit_nonneg
#print ATG.Graphs.deficit_nonneg
#print axioms ATG.Graphs.deficit_nonneg

#check ATG.Graphs.gain_nonneg
#print ATG.Graphs.gain_nonneg
#print axioms ATG.Graphs.gain_nonneg

#check ATG.Graphs.gain_le
#print ATG.Graphs.gain_le
#print axioms ATG.Graphs.gain_le

#check ATG.Graphs.gain_zero
#print ATG.Graphs.gain_zero
#print axioms ATG.Graphs.gain_zero

#check ATG.Graphs.complete_volume
#print ATG.Graphs.complete_volume
#print axioms ATG.Graphs.complete_volume

#check ATG.Graphs.capacity
#print ATG.Graphs.capacity
#print axioms ATG.Graphs.capacity

#check ATG.Graphs.complete_value_le
#print ATG.Graphs.complete_value_le
#print axioms ATG.Graphs.complete_value_le

#check ATG.Graphs.marginal_blend
#print ATG.Graphs.marginal_blend
#print axioms ATG.Graphs.marginal_blend

#check ATG.Graphs.channelLaws
#print ATG.Graphs.channelLaws
#print axioms ATG.Graphs.channelLaws

#check ATG.Graphs.convex_channel
#print ATG.Graphs.convex_channel
#print axioms ATG.Graphs.convex_channel

#check ATG.Graphs.entropy_observe
#print ATG.Graphs.entropy_observe
#print axioms ATG.Graphs.entropy_observe

#check ATG.Graphs.entropy_channel
#print ATG.Graphs.entropy_channel
#print axioms ATG.Graphs.entropy_channel

#check ATG.Graphs.gain_channel
#print ATG.Graphs.gain_channel
#print axioms ATG.Graphs.gain_channel

#check ATG.Graphs.channel_concave
#print ATG.Graphs.channel_concave
#print axioms ATG.Graphs.channel_concave

#check ATG.Graphs.disclosure
#print ATG.Graphs.disclosure
#print axioms ATG.Graphs.disclosure

#check ATG.Graphs.fee_le
#print ATG.Graphs.fee_le
#print axioms ATG.Graphs.fee_le

#check ATG.Graphs.fee_nonneg
#print ATG.Graphs.fee_nonneg
#print axioms ATG.Graphs.fee_nonneg

#check ATG.Graphs.fee_power
#print ATG.Graphs.fee_power
#print axioms ATG.Graphs.fee_power

#check ATG.Graphs.classFee
#print ATG.Graphs.classFee
#print axioms ATG.Graphs.classFee

#check ATG.Graphs.classFee_le
#print ATG.Graphs.classFee_le
#print axioms ATG.Graphs.classFee_le

#check ATG.Graphs.classFee_reindex_le
#print ATG.Graphs.classFee_reindex_le
#print axioms ATG.Graphs.classFee_reindex_le

#check ATG.Graphs.classFee_reindex
#print ATG.Graphs.classFee_reindex
#print axioms ATG.Graphs.classFee_reindex

#check ATG.Graphs.classFee_concat
#print ATG.Graphs.classFee_concat
#print axioms ATG.Graphs.classFee_concat

#check ATG.Graphs.marginal_div
#print ATG.Graphs.marginal_div
#print axioms ATG.Graphs.marginal_div

#check ATG.Graphs.biclique_exact
#print ATG.Graphs.biclique_exact
#print axioms ATG.Graphs.biclique_exact

#check ATG.Graphs.graph_classification
#print ATG.Graphs.graph_classification
#print axioms ATG.Graphs.graph_classification

#check ATG.Graphs.fibre_extent
#print ATG.Graphs.fibre_extent
#print axioms ATG.Graphs.fibre_extent

#check ATG.Graphs.fee_coarse
#print ATG.Graphs.fee_coarse
#print axioms ATG.Graphs.fee_coarse

#check ATG.Graphs.empirical_coarse
#print ATG.Graphs.empirical_coarse
#print axioms ATG.Graphs.empirical_coarse

#check ATG.Graphs.deficit_coarse
#print ATG.Graphs.deficit_coarse
#print axioms ATG.Graphs.deficit_coarse

#check ATG.Graphs.deficit_reverse
#print ATG.Graphs.deficit_reverse
#print axioms ATG.Graphs.deficit_reverse

#check ATG.Graphs.deficit_coarse_right
#print ATG.Graphs.deficit_coarse_right
#print axioms ATG.Graphs.deficit_coarse_right

#check ATG.Graphs.Paint
#print ATG.Graphs.Paint
#print axioms ATG.Graphs.Paint

#check ATG.Graphs.Isolates
#print ATG.Graphs.Isolates
#print axioms ATG.Graphs.Isolates

#check ATG.Graphs.collision_bound
#print ATG.Graphs.collision_bound
#print axioms ATG.Graphs.collision_bound

#check ATG.Graphs.separating_rounds
#print ATG.Graphs.separating_rounds
#print axioms ATG.Graphs.separating_rounds

#check ATG.Graphs.touch
#print ATG.Graphs.touch
#print axioms ATG.Graphs.touch

#check ATG.Graphs.Component
#print ATG.Graphs.Component
#print axioms ATG.Graphs.Component

#check ATG.Graphs.component
#print ATG.Graphs.component
#print axioms ATG.Graphs.component

#check ATG.Graphs.Complete
#print ATG.Graphs.Complete
#print axioms ATG.Graphs.Complete

#check ATG.Graphs.Bicliques
#print ATG.Graphs.Bicliques
#print axioms ATG.Graphs.Bicliques

#check ATG.Graphs.same_component
#print ATG.Graphs.same_component
#print axioms ATG.Graphs.same_component

#check ATG.Graphs.no_path_iff
#print ATG.Graphs.no_path_iff
#print axioms ATG.Graphs.no_path_iff

#check ATG.Graphs.component_complete
#print ATG.Graphs.component_complete
#print axioms ATG.Graphs.component_complete

#check ATG.Graphs.component_inhabited
#print ATG.Graphs.component_inhabited
#print axioms ATG.Graphs.component_inhabited

#check ATG.Graphs.entropy_channel_sum
#print ATG.Graphs.entropy_channel_sum
#print axioms ATG.Graphs.entropy_channel_sum

#check ATG.Graphs.gain_match
#print ATG.Graphs.gain_match
#print axioms ATG.Graphs.gain_match

#check ATG.Graphs.channel_match
#print ATG.Graphs.channel_match
#print axioms ATG.Graphs.channel_match

#check ATG.Graphs.marginal_id
#print ATG.Graphs.marginal_id
#print axioms ATG.Graphs.marginal_id

#check ATG.Graphs.jointLaw
#print ATG.Graphs.jointLaw
#print axioms ATG.Graphs.jointLaw

#check ATG.Graphs.joint_law
#print ATG.Graphs.joint_law
#print axioms ATG.Graphs.joint_law

#check ATG.Graphs.joint_fst
#print ATG.Graphs.joint_fst
#print axioms ATG.Graphs.joint_fst

#check ATG.Graphs.joint_channel
#print ATG.Graphs.joint_channel
#print axioms ATG.Graphs.joint_channel

#check ATG.Graphs.joint_coordinates
#print ATG.Graphs.joint_coordinates
#print axioms ATG.Graphs.joint_coordinates

#check ATG.Graphs.split_match
#print ATG.Graphs.split_match
#print axioms ATG.Graphs.split_match

#check ATG.Graphs.approxPrice
#print ATG.Graphs.approxPrice
#print axioms ATG.Graphs.approxPrice

#check ATG.Graphs.typePrice
#print ATG.Graphs.typePrice
#print axioms ATG.Graphs.typePrice

#check ATG.Graphs.laws_nonempty
#print ATG.Graphs.laws_nonempty
#print axioms ATG.Graphs.laws_nonempty

#check ATG.Graphs.limit_edit
#print ATG.Graphs.limit_edit
#print axioms ATG.Graphs.limit_edit

#check ATG.Graphs.approx_limit
#print ATG.Graphs.approx_limit
#print axioms ATG.Graphs.approx_limit

#check ATG.Graphs.typePrice_edit
#print ATG.Graphs.typePrice_edit
#print axioms ATG.Graphs.typePrice_edit

#check ATG.Graphs.typePrice_continuous
#print ATG.Graphs.typePrice_continuous
#print axioms ATG.Graphs.typePrice_continuous

#check ATG.Graphs.typePrice_empirical
#print ATG.Graphs.typePrice_empirical
#print axioms ATG.Graphs.typePrice_empirical

#check ATG.Graphs.typePrice_limit
#print ATG.Graphs.typePrice_limit
#print axioms ATG.Graphs.typePrice_limit

#check ATG.Graphs.empirical_push
#print ATG.Graphs.empirical_push
#print axioms ATG.Graphs.empirical_push

#check ATG.Graphs.typePrice_push
#print ATG.Graphs.typePrice_push
#print axioms ATG.Graphs.typePrice_push

#check ATG.Graphs.entropy_approx
#print ATG.Graphs.entropy_approx
#print axioms ATG.Graphs.entropy_approx

#check ATG.Graphs.few_misses
#print ATG.Graphs.few_misses
#print axioms ATG.Graphs.few_misses

#check ATG.Graphs.choose_rounds
#print ATG.Graphs.choose_rounds
#print axioms ATG.Graphs.choose_rounds

#check ATG.Graphs.translate_cover
#print ATG.Graphs.translate_cover
#print axioms ATG.Graphs.translate_cover

#check ATG.Graphs.group_fraction
#print ATG.Graphs.group_fraction
#print axioms ATG.Graphs.group_fraction

#check ATG.Graphs.fee_translate
#print ATG.Graphs.fee_translate
#print axioms ATG.Graphs.fee_translate

#check ATG.Graphs.Side
#print ATG.Graphs.Side
#print axioms ATG.Graphs.Side

#check ATG.Graphs.OffDiag
#print ATG.Graphs.OffDiag
#print axioms ATG.Graphs.OffDiag

#check ATG.Graphs.diagLeft
#print ATG.Graphs.diagLeft
#print axioms ATG.Graphs.diagLeft

#check ATG.Graphs.diagRight
#print ATG.Graphs.diagRight
#print axioms ATG.Graphs.diagRight

#check ATG.Graphs.orderSize
#print ATG.Graphs.orderSize
#print axioms ATG.Graphs.orderSize

#check ATG.Graphs.order_gt
#print ATG.Graphs.order_gt
#print axioms ATG.Graphs.order_gt

#check ATG.Graphs.order_card
#print ATG.Graphs.order_card
#print axioms ATG.Graphs.order_card

#check ATG.Graphs.order_grows
#print ATG.Graphs.order_grows
#print axioms ATG.Graphs.order_grows

#check ATG.Graphs.diag_nonempty
#print ATG.Graphs.diag_nonempty
#print axioms ATG.Graphs.diag_nonempty

#check ATG.Graphs.diag_simple
#print ATG.Graphs.diag_simple
#print axioms ATG.Graphs.diag_simple

#check ATG.Graphs.diag_miss
#print ATG.Graphs.diag_miss
#print axioms ATG.Graphs.diag_miss

#check ATG.Graphs.diag_rows
#print ATG.Graphs.diag_rows
#print axioms ATG.Graphs.diag_rows

#check ATG.Graphs.diag_cols
#print ATG.Graphs.diag_cols
#print axioms ATG.Graphs.diag_cols

#check ATG.Graphs.diag_holes
#print ATG.Graphs.diag_holes
#print axioms ATG.Graphs.diag_holes

#check ATG.Graphs.diag_scatter
#print ATG.Graphs.diag_scatter
#print axioms ATG.Graphs.diag_scatter

#check ATG.Graphs.diag_loss
#print ATG.Graphs.diag_loss
#print axioms ATG.Graphs.diag_loss

#check ATG.Graphs.log_loss_ratio
#print ATG.Graphs.log_loss_ratio
#print axioms ATG.Graphs.log_loss_ratio

#check ATG.Graphs.inverse_order
#print ATG.Graphs.inverse_order
#print axioms ATG.Graphs.inverse_order

#check ATG.Graphs.inverse_order_pos
#print ATG.Graphs.inverse_order_pos
#print axioms ATG.Graphs.inverse_order_pos

#check ATG.Graphs.inverse_order_lt
#print ATG.Graphs.inverse_order_lt
#print axioms ATG.Graphs.inverse_order_lt

#check ATG.Graphs.diag_identity
#print ATG.Graphs.diag_identity
#print axioms ATG.Graphs.diag_identity

#check ATG.Graphs.diagonal_limit
#print ATG.Graphs.diagonal_limit
#print axioms ATG.Graphs.diagonal_limit

#check ATG.Graphs.deficit_blend
#print ATG.Graphs.deficit_blend
#print axioms ATG.Graphs.deficit_blend

#check ATG.Graphs.constant_deficit
#print ATG.Graphs.constant_deficit
#print axioms ATG.Graphs.constant_deficit

#check ATG.Graphs.liftedLaw
#print ATG.Graphs.liftedLaw
#print axioms ATG.Graphs.liftedLaw

#check ATG.Graphs.erasedLaw
#print ATG.Graphs.erasedLaw
#print axioms ATG.Graphs.erasedLaw

#check ATG.Graphs.dilute
#print ATG.Graphs.dilute
#print axioms ATG.Graphs.dilute

#check ATG.Graphs.dilute_law
#print ATG.Graphs.dilute_law
#print axioms ATG.Graphs.dilute_law

#check ATG.Graphs.dilute_right
#print ATG.Graphs.dilute_right
#print axioms ATG.Graphs.dilute_right

#check ATG.Graphs.dilute_bound
#print ATG.Graphs.dilute_bound
#print axioms ATG.Graphs.dilute_bound

#check ATG.Graphs.eraseMass
#print ATG.Graphs.eraseMass
#print axioms ATG.Graphs.eraseMass

#check ATG.Graphs.dilute_left
#print ATG.Graphs.dilute_left
#print axioms ATG.Graphs.dilute_left

#check ATG.Graphs.isRow
#print ATG.Graphs.isRow
#print axioms ATG.Graphs.isRow

#check ATG.Graphs.rows_joint
#print ATG.Graphs.rows_joint
#print axioms ATG.Graphs.rows_joint

#check ATG.Graphs.bool_mass
#print ATG.Graphs.bool_mass
#print axioms ATG.Graphs.bool_mass

#check ATG.Graphs.dilute_row
#print ATG.Graphs.dilute_row
#print axioms ATG.Graphs.dilute_row

#check ATG.Graphs.row_joint_entropy
#print ATG.Graphs.row_joint_entropy
#print axioms ATG.Graphs.row_joint_entropy

#check ATG.Graphs.correlation_bound
#print ATG.Graphs.correlation_bound
#print axioms ATG.Graphs.correlation_bound

#check ATG.Graphs.dilute_match
#print ATG.Graphs.dilute_match
#print axioms ATG.Graphs.dilute_match

#check ATG.Graphs.adjustedClass
#print ATG.Graphs.adjustedClass
#print axioms ATG.Graphs.adjustedClass

#check ATG.Graphs.perm_split
#print ATG.Graphs.perm_split
#print axioms ATG.Graphs.perm_split

#check ATG.Graphs.adjusted_concat
#print ATG.Graphs.adjusted_concat
#print axioms ATG.Graphs.adjusted_concat

#check ATG.Graphs.adjusted
#print ATG.Graphs.adjusted
#print axioms ATG.Graphs.adjusted

#check ATG.Graphs.adjusted_limit
#print ATG.Graphs.adjusted_limit
#print axioms ATG.Graphs.adjusted_limit

#check ATG.Graphs.extent_precomp
#print ATG.Graphs.extent_precomp
#print axioms ATG.Graphs.extent_precomp

#check ATG.Graphs.extent_reindex
#print ATG.Graphs.extent_reindex
#print axioms ATG.Graphs.extent_reindex

#check ATG.Graphs.adjusted_disclosure
#print ATG.Graphs.adjusted_disclosure
#print axioms ATG.Graphs.adjusted_disclosure

#check ATG.Graphs.both_reverse
#print ATG.Graphs.both_reverse
#print axioms ATG.Graphs.both_reverse

#check ATG.Graphs.fee_reverse
#print ATG.Graphs.fee_reverse
#print axioms ATG.Graphs.fee_reverse

#check ATG.Graphs.star_price
#print ATG.Graphs.star_price
#print axioms ATG.Graphs.star_price

#check ATG.Graphs.fibreInc
#print ATG.Graphs.fibreInc
#print axioms ATG.Graphs.fibreInc

#check ATG.Graphs.fibre_bound
#print ATG.Graphs.fibre_bound
#print axioms ATG.Graphs.fibre_bound

#check ATG.Graphs.homogeneous_dominance
#print ATG.Graphs.homogeneous_dominance
#print axioms ATG.Graphs.homogeneous_dominance

#check ATG.Graphs.class_dominance
#print ATG.Graphs.class_dominance
#print axioms ATG.Graphs.class_dominance

#check ATG.Graphs.empirical_dominance
#print ATG.Graphs.empirical_dominance
#print axioms ATG.Graphs.empirical_dominance

#check ATG.Graphs.independent_two
#print ATG.Graphs.independent_two
#print axioms ATG.Graphs.independent_two

#check ATG.Graphs.tally_indicator
#print ATG.Graphs.tally_indicator
#print axioms ATG.Graphs.tally_indicator

#check ATG.Graphs.draw_tally
#print ATG.Graphs.draw_tally
#print axioms ATG.Graphs.draw_tally

#check ATG.Graphs.drawWeight
#print ATG.Graphs.drawWeight
#print axioms ATG.Graphs.drawWeight

#check ATG.Graphs.counting_gain
#print ATG.Graphs.counting_gain
#print axioms ATG.Graphs.counting_gain

#check ATG.Graphs.draw_bound
#print ATG.Graphs.draw_bound
#print axioms ATG.Graphs.draw_bound

#check ATG.Graphs.cellMiss_flip
#print ATG.Graphs.cellMiss_flip
#print axioms ATG.Graphs.cellMiss_flip

#check ATG.Graphs.cellMiss_binary
#print ATG.Graphs.cellMiss_binary
#print axioms ATG.Graphs.cellMiss_binary

#check ATG.Graphs.miss_mean
#print ATG.Graphs.miss_mean
#print axioms ATG.Graphs.miss_mean

#check ATG.Graphs.drawMean
#print ATG.Graphs.drawMean
#print axioms ATG.Graphs.drawMean

#check ATG.Graphs.drawMean_flip
#print ATG.Graphs.drawMean_flip
#print axioms ATG.Graphs.drawMean_flip

#check ATG.Graphs.drawMean_sum
#print ATG.Graphs.drawMean_sum
#print axioms ATG.Graphs.drawMean_sum

#check ATG.Graphs.drawMean_sub
#print ATG.Graphs.drawMean_sub
#print axioms ATG.Graphs.drawMean_sub

#check ATG.Graphs.drawMean_mul
#print ATG.Graphs.drawMean_mul
#print axioms ATG.Graphs.drawMean_mul

#check ATG.Graphs.drawMean_le
#print ATG.Graphs.drawMean_le
#print axioms ATG.Graphs.drawMean_le

#check ATG.Graphs.hit
#print ATG.Graphs.hit
#print axioms ATG.Graphs.hit

#check ATG.Graphs.hit_mean
#print ATG.Graphs.hit_mean
#print axioms ATG.Graphs.hit_mean

#check ATG.Graphs.hit_two_cols
#print ATG.Graphs.hit_two_cols
#print axioms ATG.Graphs.hit_two_cols

#check ATG.Graphs.hit_two
#print ATG.Graphs.hit_two
#print axioms ATG.Graphs.hit_two

#check ATG.Graphs.edges
#print ATG.Graphs.edges
#print axioms ATG.Graphs.edges

#check ATG.Graphs.edges_le
#print ATG.Graphs.edges_le
#print axioms ATG.Graphs.edges_le

#check ATG.Graphs.edges_mul
#print ATG.Graphs.edges_mul
#print axioms ATG.Graphs.edges_mul

#check ATG.Graphs.edges_wire
#print ATG.Graphs.edges_wire
#print axioms ATG.Graphs.edges_wire

#check ATG.Graphs.edges_blocks
#print ATG.Graphs.edges_blocks
#print axioms ATG.Graphs.edges_blocks

#check ATG.Graphs.edges_transfer
#print ATG.Graphs.edges_transfer
#print axioms ATG.Graphs.edges_transfer

#check ATG.Graphs.Rows
#print ATG.Graphs.Rows
#print axioms ATG.Graphs.Rows

#check ATG.Graphs.row_counts
#print ATG.Graphs.row_counts
#print axioms ATG.Graphs.row_counts

#check ATG.Graphs.row_size
#print ATG.Graphs.row_size
#print axioms ATG.Graphs.row_size

#check ATG.Graphs.editLaw
#print ATG.Graphs.editLaw
#print axioms ATG.Graphs.editLaw

#check ATG.Graphs.editCost
#print ATG.Graphs.editCost
#print axioms ATG.Graphs.editCost

#check ATG.Graphs.continuous_edit
#print ATG.Graphs.continuous_edit
#print axioms ATG.Graphs.continuous_edit

#check ATG.Graphs.edit_zero
#print ATG.Graphs.edit_zero
#print axioms ATG.Graphs.edit_zero

#check ATG.Graphs.message_count
#print ATG.Graphs.message_count
#print axioms ATG.Graphs.message_count

#check ATG.Graphs.message_common
#print ATG.Graphs.message_common
#print axioms ATG.Graphs.message_common

#check ATG.Graphs.edit_law_of_counts
#print ATG.Graphs.edit_law_of_counts
#print axioms ATG.Graphs.edit_law_of_counts

#check ATG.Graphs.recover_edit
#print ATG.Graphs.recover_edit
#print axioms ATG.Graphs.recover_edit

#check ATG.Graphs.empiricalFee_observations
#print ATG.Graphs.empiricalFee_observations
#print axioms ATG.Graphs.empiricalFee_observations

#check ATG.Graphs.empirical_of_tally
#print ATG.Graphs.empirical_of_tally
#print axioms ATG.Graphs.empirical_of_tally

#check ATG.Graphs.edit_equal_size
#print ATG.Graphs.edit_equal_size
#print axioms ATG.Graphs.edit_equal_size

#check ATG.Graphs.edit_bound
#print ATG.Graphs.edit_bound
#print axioms ATG.Graphs.edit_bound

#check ATG.Graphs.tally_copies
#print ATG.Graphs.tally_copies
#print axioms ATG.Graphs.tally_copies

#check ATG.Graphs.empirical_copies
#print ATG.Graphs.empirical_copies
#print axioms ATG.Graphs.empirical_copies

#check ATG.Graphs.extent_tendsto
#print ATG.Graphs.extent_tendsto
#print axioms ATG.Graphs.extent_tendsto

#check ATG.Graphs.batch_match
#print ATG.Graphs.batch_match
#print axioms ATG.Graphs.batch_match

#check ATG.Graphs.empirical_match
#print ATG.Graphs.empirical_match
#print axioms ATG.Graphs.empirical_match

#check ATG.Graphs.flat
#print ATG.Graphs.flat
#print axioms ATG.Graphs.flat

#check ATG.Graphs.flat_law
#print ATG.Graphs.flat_law
#print axioms ATG.Graphs.flat_law

#check ATG.Graphs.flat_entropy
#print ATG.Graphs.flat_entropy
#print axioms ATG.Graphs.flat_entropy

#check ATG.Graphs.flat_fst
#print ATG.Graphs.flat_fst
#print axioms ATG.Graphs.flat_fst

#check ATG.Graphs.flat_endpoint
#print ATG.Graphs.flat_endpoint
#print axioms ATG.Graphs.flat_endpoint

#check ATG.Graphs.flat_max
#print ATG.Graphs.flat_max
#print axioms ATG.Graphs.flat_max

#check ATG.Graphs.flat_score
#print ATG.Graphs.flat_score
#print axioms ATG.Graphs.flat_score

#check ATG.Graphs.charge
#print ATG.Graphs.charge
#print axioms ATG.Graphs.charge

#check ATG.Graphs.fixed_entropy_gap
#print ATG.Graphs.fixed_entropy_gap
#print axioms ATG.Graphs.fixed_entropy_gap

#check ATG.Graphs.Positions
#print ATG.Graphs.Positions
#print axioms ATG.Graphs.Positions

#check ATG.Graphs.Bits
#print ATG.Graphs.Bits
#print axioms ATG.Graphs.Bits

#check ATG.Graphs.marked
#print ATG.Graphs.marked
#print axioms ATG.Graphs.marked

#check ATG.Graphs.encoded
#print ATG.Graphs.encoded
#print axioms ATG.Graphs.encoded

#check ATG.Graphs.marked_injective
#print ATG.Graphs.marked_injective
#print axioms ATG.Graphs.marked_injective

#check ATG.Graphs.encoded_injective
#print ATG.Graphs.encoded_injective
#print axioms ATG.Graphs.encoded_injective

#check ATG.Graphs.supportOf
#print ATG.Graphs.supportOf
#print axioms ATG.Graphs.supportOf

#check ATG.Graphs.wordEdge
#print ATG.Graphs.wordEdge
#print axioms ATG.Graphs.wordEdge

#check ATG.Graphs.wordEdge_injective
#print ATG.Graphs.wordEdge_injective
#print axioms ATG.Graphs.wordEdge_injective

#check ATG.Graphs.wordLaw
#print ATG.Graphs.wordLaw
#print axioms ATG.Graphs.wordLaw

#check ATG.Graphs.wordLaw_mem
#print ATG.Graphs.wordLaw_mem
#print axioms ATG.Graphs.wordLaw_mem

#check ATG.Graphs.edgeMass
#print ATG.Graphs.edgeMass
#print axioms ATG.Graphs.edgeMass

#check ATG.Graphs.test_mass
#print ATG.Graphs.test_mass
#print axioms ATG.Graphs.test_mass

#check ATG.Graphs.test
#print ATG.Graphs.test
#print axioms ATG.Graphs.test

#check ATG.Graphs.test_mem
#print ATG.Graphs.test_mem
#print axioms ATG.Graphs.test_mem

#check ATG.Graphs.selection_identity
#print ATG.Graphs.selection_identity
#print axioms ATG.Graphs.selection_identity

#check ATG.Graphs.success_pos
#print ATG.Graphs.success_pos
#print axioms ATG.Graphs.success_pos

#check ATG.Graphs.extract_flat
#print ATG.Graphs.extract_flat
#print axioms ATG.Graphs.extract_flat

#check ATG.Graphs.transfer_flat
#print ATG.Graphs.transfer_flat
#print axioms ATG.Graphs.transfer_flat

#check ATG.Graphs.circulant
#print ATG.Graphs.circulant
#print axioms ATG.Graphs.circulant

#check ATG.Graphs.Index
#print ATG.Graphs.Index
#print axioms ATG.Graphs.Index

#check ATG.Graphs.band
#print ATG.Graphs.band
#print axioms ATG.Graphs.band

#check ATG.Graphs.local_circulant
#print ATG.Graphs.local_circulant
#print axioms ATG.Graphs.local_circulant

#check ATG.Graphs.phase_band
#print ATG.Graphs.phase_band
#print axioms ATG.Graphs.phase_band

#check ATG.Graphs.band_le
#print ATG.Graphs.band_le
#print axioms ATG.Graphs.band_le

#check ATG.Graphs.spectrum_le
#print ATG.Graphs.spectrum_le
#print axioms ATG.Graphs.spectrum_le

#check ATG.Graphs.circulant_bound
#print ATG.Graphs.circulant_bound
#print axioms ATG.Graphs.circulant_bound

#check ATG.Graphs.harmonic
#print ATG.Graphs.harmonic
#print axioms ATG.Graphs.harmonic

#check ATG.Graphs.wordList
#print ATG.Graphs.wordList
#print axioms ATG.Graphs.wordList

#check ATG.Graphs.wordList_tensor
#print ATG.Graphs.wordList_tensor
#print axioms ATG.Graphs.wordList_tensor

#check ATG.Graphs.multiplier
#print ATG.Graphs.multiplier
#print axioms ATG.Graphs.multiplier

#check ATG.Graphs.contract_bit
#print ATG.Graphs.contract_bit
#print axioms ATG.Graphs.contract_bit

#check ATG.Graphs.sign_product
#print ATG.Graphs.sign_product
#print axioms ATG.Graphs.sign_product

#check ATG.Graphs.assign
#print ATG.Graphs.assign
#print axioms ATG.Graphs.assign

#check ATG.Graphs.assign_injective
#print ATG.Graphs.assign_injective
#print axioms ATG.Graphs.assign_injective

#check ATG.Graphs.normalize
#print ATG.Graphs.normalize
#print axioms ATG.Graphs.normalize

#check ATG.Graphs.changeBasis
#print ATG.Graphs.changeBasis
#print axioms ATG.Graphs.changeBasis

#check ATG.Graphs.contract_word
#print ATG.Graphs.contract_word
#print axioms ATG.Graphs.contract_word

#check ATG.Graphs.harmonic_positive
#print ATG.Graphs.harmonic_positive
#print axioms ATG.Graphs.harmonic_positive

#check ATG.Graphs.harmonic_pairing
#print ATG.Graphs.harmonic_pairing
#print axioms ATG.Graphs.harmonic_pairing

#check ATG.Graphs.harmonic_gap
#print ATG.Graphs.harmonic_gap
#print axioms ATG.Graphs.harmonic_gap

#check ATG.Graphs.holes
#print ATG.Graphs.holes
#print axioms ATG.Graphs.holes

#check ATG.Graphs.rowMiss
#print ATG.Graphs.rowMiss
#print axioms ATG.Graphs.rowMiss

#check ATG.Graphs.meanSquare
#print ATG.Graphs.meanSquare
#print axioms ATG.Graphs.meanSquare

#check ATG.Graphs.scatter
#print ATG.Graphs.scatter
#print axioms ATG.Graphs.scatter

#check ATG.Graphs.holes_comm
#print ATG.Graphs.holes_comm
#print axioms ATG.Graphs.holes_comm

#check ATG.Graphs.holes_nonneg
#print ATG.Graphs.holes_nonneg
#print axioms ATG.Graphs.holes_nonneg

#check ATG.Graphs.holes_lt
#print ATG.Graphs.holes_lt
#print axioms ATG.Graphs.holes_lt

#check ATG.Graphs.rowMiss_nonneg
#print ATG.Graphs.rowMiss_nonneg
#print axioms ATG.Graphs.rowMiss_nonneg

#check ATG.Graphs.rowMiss_le
#print ATG.Graphs.rowMiss_le
#print axioms ATG.Graphs.rowMiss_le

#check ATG.Graphs.row_flat
#print ATG.Graphs.row_flat
#print axioms ATG.Graphs.row_flat

#check ATG.Graphs.row_average
#print ATG.Graphs.row_average
#print axioms ATG.Graphs.row_average

#check ATG.Graphs.variance_formula
#print ATG.Graphs.variance_formula
#print axioms ATG.Graphs.variance_formula

#check ATG.Graphs.variance_nonneg
#print ATG.Graphs.variance_nonneg
#print axioms ATG.Graphs.variance_nonneg

#check ATG.Graphs.scatter_identity
#print ATG.Graphs.scatter_identity
#print axioms ATG.Graphs.scatter_identity

#check ATG.Graphs.scatter_lower
#print ATG.Graphs.scatter_lower
#print axioms ATG.Graphs.scatter_lower

#check ATG.Graphs.independent
#print ATG.Graphs.independent
#print axioms ATG.Graphs.independent

#check ATG.Graphs.independent_law
#print ATG.Graphs.independent_law
#print axioms ATG.Graphs.independent_law

#check ATG.Graphs.observed
#print ATG.Graphs.observed
#print axioms ATG.Graphs.observed

#check ATG.Graphs.independent_push
#print ATG.Graphs.independent_push
#print axioms ATG.Graphs.independent_push

#check ATG.Graphs.independent_term
#print ATG.Graphs.independent_term
#print axioms ATG.Graphs.independent_term

#check ATG.Graphs.independent_entropy
#print ATG.Graphs.independent_entropy
#print axioms ATG.Graphs.independent_entropy

#check ATG.Graphs.independent_score
#print ATG.Graphs.independent_score
#print axioms ATG.Graphs.independent_score

#check ATG.Graphs.independent_simple
#print ATG.Graphs.independent_simple
#print axioms ATG.Graphs.independent_simple

#check ATG.Graphs.frequency
#print ATG.Graphs.frequency
#print axioms ATG.Graphs.frequency

#check ATG.Graphs.multiplicity
#print ATG.Graphs.multiplicity
#print axioms ATG.Graphs.multiplicity

#check ATG.Graphs.group_word
#print ATG.Graphs.group_word
#print axioms ATG.Graphs.group_word

#check ATG.Graphs.phase_mul_sum
#print ATG.Graphs.phase_mul_sum
#print axioms ATG.Graphs.phase_mul_sum

#check ATG.Graphs.interpolate_list
#print ATG.Graphs.interpolate_list
#print axioms ATG.Graphs.interpolate_list

#check ATG.Graphs.sample_bound
#print ATG.Graphs.sample_bound
#print axioms ATG.Graphs.sample_bound

#check ATG.Graphs.transmit
#print ATG.Graphs.transmit
#print axioms ATG.Graphs.transmit

#check ATG.Graphs.empirical_reindex
#print ATG.Graphs.empirical_reindex
#print axioms ATG.Graphs.empirical_reindex

#check ATG.Graphs.entropy_congr
#print ATG.Graphs.entropy_congr
#print axioms ATG.Graphs.entropy_congr

#check ATG.Graphs.empiricalFee_congr
#print ATG.Graphs.empiricalFee_congr
#print axioms ATG.Graphs.empiricalFee_congr

#check ATG.Graphs.premium_congr
#print ATG.Graphs.premium_congr
#print axioms ATG.Graphs.premium_congr

#check ATG.Graphs.premium_reverse
#print ATG.Graphs.premium_reverse
#print axioms ATG.Graphs.premium_reverse

#check ATG.Graphs.premium_reindex
#print ATG.Graphs.premium_reindex
#print axioms ATG.Graphs.premium_reindex

#check ATG.Graphs.empiricalFee_copies
#print ATG.Graphs.empiricalFee_copies
#print axioms ATG.Graphs.empiricalFee_copies

#check ATG.Graphs.premium_copies
#print ATG.Graphs.premium_copies
#print axioms ATG.Graphs.premium_copies

#check ATG.Graphs.join_fees
#print ATG.Graphs.join_fees
#print axioms ATG.Graphs.join_fees

#check ATG.Graphs.perm_pair_fibres
#print ATG.Graphs.perm_pair_fibres
#print axioms ATG.Graphs.perm_pair_fibres

#check ATG.Graphs.join_classes
#print ATG.Graphs.join_classes
#print axioms ATG.Graphs.join_classes

#check ATG.Graphs.join_empirical
#print ATG.Graphs.join_empirical
#print axioms ATG.Graphs.join_empirical

#check ATG.Graphs.join_prices
#print ATG.Graphs.join_prices
#print axioms ATG.Graphs.join_prices

#check ATG.Graphs.independent_prices
#print ATG.Graphs.independent_prices
#print axioms ATG.Graphs.independent_prices

#check ATG.Graphs.information_factor
#print ATG.Graphs.information_factor
#print axioms ATG.Graphs.information_factor

#check ATG.Graphs.productLaw
#print ATG.Graphs.productLaw
#print axioms ATG.Graphs.productLaw

#check ATG.Graphs.product_law
#print ATG.Graphs.product_law
#print axioms ATG.Graphs.product_law

#check ATG.Graphs.product_marginals
#print ATG.Graphs.product_marginals
#print axioms ATG.Graphs.product_marginals

#check ATG.Graphs.product_push
#print ATG.Graphs.product_push
#print axioms ATG.Graphs.product_push

#check ATG.Graphs.typePrice_product
#print ATG.Graphs.typePrice_product
#print axioms ATG.Graphs.typePrice_product

#check ATG.Graphs.joint_transform
#print ATG.Graphs.joint_transform
#print axioms ATG.Graphs.joint_transform

#check ATG.Graphs.channel_transform
#print ATG.Graphs.channel_transform
#print axioms ATG.Graphs.channel_transform

#check ATG.Graphs.channel_push
#print ATG.Graphs.channel_push
#print axioms ATG.Graphs.channel_push

#check ATG.Graphs.marginal_refine
#print ATG.Graphs.marginal_refine
#print axioms ATG.Graphs.marginal_refine

#check ATG.Graphs.marginal_select
#print ATG.Graphs.marginal_select
#print axioms ATG.Graphs.marginal_select

#check ATG.Graphs.reverse_kernel
#print ATG.Graphs.reverse_kernel
#print axioms ATG.Graphs.reverse_kernel

#check ATG.Graphs.decisionWeight
#print ATG.Graphs.decisionWeight
#print axioms ATG.Graphs.decisionWeight

#check ATG.Graphs.decision_law
#print ATG.Graphs.decision_law
#print axioms ATG.Graphs.decision_law

#check ATG.Graphs.decision_marginal
#print ATG.Graphs.decision_marginal
#print axioms ATG.Graphs.decision_marginal

#check ATG.Graphs.copy_rounds
#print ATG.Graphs.copy_rounds
#print axioms ATG.Graphs.copy_rounds

#check ATG.Graphs.copy_from_list
#print ATG.Graphs.copy_from_list
#print axioms ATG.Graphs.copy_from_list

#check ATG.Graphs.loss
#print ATG.Graphs.loss
#print axioms ATG.Graphs.loss

#check ATG.Graphs.penalty
#print ATG.Graphs.penalty
#print axioms ATG.Graphs.penalty

#check ATG.Graphs.relative_continuous
#print ATG.Graphs.relative_continuous
#print axioms ATG.Graphs.relative_continuous

#check ATG.Graphs.penalty_continuous
#print ATG.Graphs.penalty_continuous
#print axioms ATG.Graphs.penalty_continuous

#check ATG.Graphs.log_density
#print ATG.Graphs.log_density
#print axioms ATG.Graphs.log_density

#check ATG.Graphs.loss_at_max
#print ATG.Graphs.loss_at_max
#print axioms ATG.Graphs.loss_at_max

#check ATG.Graphs.loss_minimum
#print ATG.Graphs.loss_minimum
#print axioms ATG.Graphs.loss_minimum

#check ATG.Graphs.penalty_variance
#print ATG.Graphs.penalty_variance
#print axioms ATG.Graphs.penalty_variance

#check ATG.Graphs.loss_variance
#print ATG.Graphs.loss_variance
#print axioms ATG.Graphs.loss_variance

#check ATG.Graphs.loss_uniform
#print ATG.Graphs.loss_uniform
#print axioms ATG.Graphs.loss_uniform

#check ATG.Graphs.volume_map_prod
#print ATG.Graphs.volume_map_prod
#print axioms ATG.Graphs.volume_map_prod

#check ATG.Graphs.extent_prod
#print ATG.Graphs.extent_prod
#print axioms ATG.Graphs.extent_prod

#check ATG.Graphs.volume_mono
#print ATG.Graphs.volume_mono
#print axioms ATG.Graphs.volume_mono

#check ATG.Graphs.extent_congr
#print ATG.Graphs.extent_congr
#print axioms ATG.Graphs.extent_congr

#check ATG.Graphs.fee_congr
#print ATG.Graphs.fee_congr
#print axioms ATG.Graphs.fee_congr

#check ATG.Graphs.fee_mul
#print ATG.Graphs.fee_mul
#print axioms ATG.Graphs.fee_mul

#check ATG.Graphs.Homogeneous.prod
#print ATG.Graphs.Homogeneous.prod
#print axioms ATG.Graphs.Homogeneous.prod

#check ATG.Graphs.match_pair
#print ATG.Graphs.match_pair
#print axioms ATG.Graphs.match_pair

#check ATG.Graphs.match_family
#print ATG.Graphs.match_family
#print axioms ATG.Graphs.match_family

#check ATG.Graphs.match_all
#print ATG.Graphs.match_all
#print axioms ATG.Graphs.match_all

#check ATG.Graphs.classFee_to_limit
#print ATG.Graphs.classFee_to_limit
#print axioms ATG.Graphs.classFee_to_limit

#check ATG.Graphs.typePrice_le_fee
#print ATG.Graphs.typePrice_le_fee
#print axioms ATG.Graphs.typePrice_le_fee

#check ATG.Graphs.fee_le_of_types
#print ATG.Graphs.fee_le_of_types
#print axioms ATG.Graphs.fee_le_of_types

#check ATG.Graphs.price_maximum
#print ATG.Graphs.price_maximum
#print axioms ATG.Graphs.price_maximum

#check ATG.Graphs.fee_message
#print ATG.Graphs.fee_message
#print axioms ATG.Graphs.fee_message

#check ATG.Graphs.class_message
#print ATG.Graphs.class_message
#print axioms ATG.Graphs.class_message

#check ATG.Graphs.empirical_message
#print ATG.Graphs.empirical_message
#print axioms ATG.Graphs.empirical_message

#check ATG.Graphs.sample_upper
#print ATG.Graphs.sample_upper
#print axioms ATG.Graphs.sample_upper

#check ATG.Graphs.first_order
#print ATG.Graphs.first_order
#print axioms ATG.Graphs.first_order

#check ATG.Graphs.first_order_iff
#print ATG.Graphs.first_order_iff
#print axioms ATG.Graphs.first_order_iff

#check ATG.Graphs.loss_ratio_lower
#print ATG.Graphs.loss_ratio_lower
#print axioms ATG.Graphs.loss_ratio_lower

#check ATG.Graphs.loss_ratio_basic
#print ATG.Graphs.loss_ratio_basic
#print axioms ATG.Graphs.loss_ratio_basic

#check ATG.Graphs.loss_ratio_upper
#print ATG.Graphs.loss_ratio_upper
#print axioms ATG.Graphs.loss_ratio_upper

#check ATG.Graphs.holes_tendsto
#print ATG.Graphs.holes_tendsto
#print axioms ATG.Graphs.holes_tendsto

#check ATG.Graphs.scatter_necessary
#print ATG.Graphs.scatter_necessary
#print axioms ATG.Graphs.scatter_necessary

#check ATG.Graphs.phase
#print ATG.Graphs.phase
#print axioms ATG.Graphs.phase

#check ATG.Graphs.phase_nat
#print ATG.Graphs.phase_nat
#print axioms ATG.Graphs.phase_nat

#check ATG.Graphs.phase_add
#print ATG.Graphs.phase_add
#print axioms ATG.Graphs.phase_add

#check ATG.Graphs.phase_zero
#print ATG.Graphs.phase_zero
#print axioms ATG.Graphs.phase_zero

#check ATG.Graphs.phase_eq_one
#print ATG.Graphs.phase_eq_one
#print axioms ATG.Graphs.phase_eq_one

#check ATG.Graphs.phase_sum
#print ATG.Graphs.phase_sum
#print axioms ATG.Graphs.phase_sum

#check ATG.Graphs.phase_double
#print ATG.Graphs.phase_double
#print axioms ATG.Graphs.phase_double

#check ATG.Graphs.interpolation
#print ATG.Graphs.interpolation
#print axioms ATG.Graphs.interpolation

#check ATG.Graphs.orbitList
#print ATG.Graphs.orbitList
#print axioms ATG.Graphs.orbitList

#check ATG.Graphs.sampleList
#print ATG.Graphs.sampleList
#print axioms ATG.Graphs.sampleList

#check ATG.Graphs.phase_positive
#print ATG.Graphs.phase_positive
#print axioms ATG.Graphs.phase_positive

#check ATG.Graphs.orbit_cover
#print ATG.Graphs.orbit_cover
#print axioms ATG.Graphs.orbit_cover

#check ATG.Graphs.Homogeneous
#print ATG.Graphs.Homogeneous
#print axioms ATG.Graphs.Homogeneous

#check ATG.Graphs.Homogeneous.cancel
#print ATG.Graphs.Homogeneous.cancel
#print axioms ATG.Graphs.Homogeneous.cancel

#check ATG.Graphs.volume
#print ATG.Graphs.volume
#print axioms ATG.Graphs.volume

#check ATG.Graphs.volume_pos
#print ATG.Graphs.volume_pos
#print axioms ATG.Graphs.volume_pos

#check ATG.Graphs.extent
#print ATG.Graphs.extent
#print axioms ATG.Graphs.extent

#check ATG.Graphs.translates
#print ATG.Graphs.translates
#print axioms ATG.Graphs.translates

#check ATG.Graphs.translates_bound
#print ATG.Graphs.translates_bound
#print axioms ATG.Graphs.translates_bound

#check ATG.Graphs.width
#print ATG.Graphs.width
#print axioms ATG.Graphs.width

#check ATG.Graphs.width_pos
#print ATG.Graphs.width_pos
#print axioms ATG.Graphs.width_pos

#check ATG.Graphs.log_width
#print ATG.Graphs.log_width
#print axioms ATG.Graphs.log_width

#check ATG.Graphs.fee
#print ATG.Graphs.fee
#print axioms ATG.Graphs.fee

#check ATG.Graphs.edges_pos
#print ATG.Graphs.edges_pos
#print axioms ATG.Graphs.edges_pos

#check ATG.Graphs.orbit_bound
#print ATG.Graphs.orbit_bound
#print axioms ATG.Graphs.orbit_bound

#check ATG.Graphs.Path
#print ATG.Graphs.Path
#print axioms ATG.Graphs.Path

#check ATG.Graphs.row_ne
#print ATG.Graphs.row_ne
#print axioms ATG.Graphs.row_ne

#check ATG.Graphs.column_ne
#print ATG.Graphs.column_ne
#print axioms ATG.Graphs.column_ne

#check ATG.Graphs.pathCell
#print ATG.Graphs.pathCell
#print axioms ATG.Graphs.pathCell

#check ATG.Graphs.selectBit
#print ATG.Graphs.selectBit
#print axioms ATG.Graphs.selectBit

#check ATG.Graphs.bit_injective
#print ATG.Graphs.bit_injective
#print axioms ATG.Graphs.bit_injective

#check ATG.Graphs.path_cell
#print ATG.Graphs.path_cell
#print axioms ATG.Graphs.path_cell

#check ATG.Graphs.simulation
#print ATG.Graphs.simulation
#print axioms ATG.Graphs.simulation

#check ATG.Graphs.compatible
#print ATG.Graphs.compatible
#print axioms ATG.Graphs.compatible

#check ATG.Graphs.simulation_left
#print ATG.Graphs.simulation_left
#print axioms ATG.Graphs.simulation_left

#check ATG.Graphs.simulation_right
#print ATG.Graphs.simulation_right
#print axioms ATG.Graphs.simulation_right

#check ATG.Graphs.simulation_left_eq
#print ATG.Graphs.simulation_left_eq
#print axioms ATG.Graphs.simulation_left_eq

#check ATG.Graphs.simulation_right_eq
#print ATG.Graphs.simulation_right_eq
#print axioms ATG.Graphs.simulation_right_eq

#check ATG.Graphs.simulation_injective
#print ATG.Graphs.simulation_injective
#print axioms ATG.Graphs.simulation_injective

#check ATG.Graphs.simulation_rectangle
#print ATG.Graphs.simulation_rectangle
#print axioms ATG.Graphs.simulation_rectangle

#check ATG.Graphs.simulation_mass
#print ATG.Graphs.simulation_mass
#print axioms ATG.Graphs.simulation_mass

#check ATG.Graphs.path_power_gain
#print ATG.Graphs.path_power_gain
#print axioms ATG.Graphs.path_power_gain

#check ATG.Graphs.path_gap
#print ATG.Graphs.path_gap
#print axioms ATG.Graphs.path_gap

#check ATG.Graphs.strict_graph
#print ATG.Graphs.strict_graph
#print axioms ATG.Graphs.strict_graph

#check ATG.Graphs.pathLaw
#print ATG.Graphs.pathLaw
#print axioms ATG.Graphs.pathLaw

#check ATG.Graphs.pathGain
#print ATG.Graphs.pathGain
#print axioms ATG.Graphs.pathGain

#check ATG.Graphs.pathRatio
#print ATG.Graphs.pathRatio
#print axioms ATG.Graphs.pathRatio

#check ATG.Graphs.pathChannel
#print ATG.Graphs.pathChannel
#print axioms ATG.Graphs.pathChannel

#check ATG.Graphs.path_sum_lt
#print ATG.Graphs.path_sum_lt
#print axioms ATG.Graphs.path_sum_lt

#check ATG.Graphs.path_law
#print ATG.Graphs.path_law
#print axioms ATG.Graphs.path_law

#check ATG.Graphs.path_channel
#print ATG.Graphs.path_channel
#print axioms ATG.Graphs.path_channel

#check ATG.Graphs.path_reverse
#print ATG.Graphs.path_reverse
#print axioms ATG.Graphs.path_reverse

#check ATG.Graphs.path_nonneg
#print ATG.Graphs.path_nonneg
#print axioms ATG.Graphs.path_nonneg

#check ATG.Graphs.path_scale
#print ATG.Graphs.path_scale
#print axioms ATG.Graphs.path_scale

#check ATG.Graphs.path_concave
#print ATG.Graphs.path_concave
#print axioms ATG.Graphs.path_concave

#check ATG.Graphs.path_ratio_bound
#print ATG.Graphs.path_ratio_bound
#print axioms ATG.Graphs.path_ratio_bound

#check ATG.Graphs.path_ratio_left
#print ATG.Graphs.path_ratio_left
#print axioms ATG.Graphs.path_ratio_left

#check ATG.Graphs.path_ratio_reverse
#print ATG.Graphs.path_ratio_reverse
#print axioms ATG.Graphs.path_ratio_reverse

#check ATG.Graphs.path_ratio_mono
#print ATG.Graphs.path_ratio_mono
#print axioms ATG.Graphs.path_ratio_mono

#check ATG.Graphs.gain_score
#print ATG.Graphs.gain_score
#print axioms ATG.Graphs.gain_score

#check ATG.Graphs.score_le_typePrice
#print ATG.Graphs.score_le_typePrice
#print axioms ATG.Graphs.score_le_typePrice

#check ATG.Graphs.bits_path
#print ATG.Graphs.bits_path
#print axioms ATG.Graphs.bits_path

#check ATG.Graphs.bits_simple
#print ATG.Graphs.bits_simple
#print axioms ATG.Graphs.bits_simple

#check ATG.Graphs.bits_three
#print ATG.Graphs.bits_three
#print axioms ATG.Graphs.bits_three

#check ATG.Graphs.bits_gain
#print ATG.Graphs.bits_gain
#print axioms ATG.Graphs.bits_gain

#check ATG.Graphs.gain_witness
#print ATG.Graphs.gain_witness
#print axioms ATG.Graphs.gain_witness

#check ATG.Graphs.alpha_uniform_positive
#print ATG.Graphs.alpha_uniform_positive
#print axioms ATG.Graphs.alpha_uniform_positive

#check ATG.Graphs.alpha_positive
#print ATG.Graphs.alpha_positive
#print axioms ATG.Graphs.alpha_positive

#check ATG.Graphs.pair
#print ATG.Graphs.pair
#print axioms ATG.Graphs.pair

#check ATG.Graphs.tally_concat
#print ATG.Graphs.tally_concat
#print axioms ATG.Graphs.tally_concat

#check ATG.Graphs.tally_at
#print ATG.Graphs.tally_at
#print axioms ATG.Graphs.tally_at

#check ATG.Graphs.pair_concat
#print ATG.Graphs.pair_concat
#print axioms ATG.Graphs.pair_concat

#check ATG.Graphs.SharedChannel
#print ATG.Graphs.SharedChannel
#print axioms ATG.Graphs.SharedChannel

#check ATG.Graphs.channel_flip
#print ATG.Graphs.channel_flip
#print axioms ATG.Graphs.channel_flip

#check ATG.Graphs.rowCost
#print ATG.Graphs.rowCost
#print axioms ATG.Graphs.rowCost

#check ATG.Graphs.cost_combine
#print ATG.Graphs.cost_combine
#print axioms ATG.Graphs.cost_combine

#check ATG.Graphs.rowCost_concat
#print ATG.Graphs.rowCost_concat
#print axioms ATG.Graphs.rowCost_concat

#check ATG.Graphs.tally_sum_log
#print ATG.Graphs.tally_sum_log
#print axioms ATG.Graphs.tally_sum_log

#check ATG.Graphs.rowCost_sum
#print ATG.Graphs.rowCost_sum
#print axioms ATG.Graphs.rowCost_sum

#check ATG.Graphs.premium
#print ATG.Graphs.premium
#print axioms ATG.Graphs.premium

#check ATG.Graphs.premium_nonneg
#print ATG.Graphs.premium_nonneg
#print axioms ATG.Graphs.premium_nonneg

#check ATG.Graphs.premium_sum
#print ATG.Graphs.premium_sum
#print axioms ATG.Graphs.premium_sum

#check ATG.Graphs.premium_disclosure
#print ATG.Graphs.premium_disclosure
#print axioms ATG.Graphs.premium_disclosure

#check ATG.Graphs.puncture
#print ATG.Graphs.puncture
#print axioms ATG.Graphs.puncture

#check ATG.Graphs.isMark
#print ATG.Graphs.isMark
#print axioms ATG.Graphs.isMark

#check ATG.Graphs.sideLength
#print ATG.Graphs.sideLength
#print axioms ATG.Graphs.sideLength

#check ATG.Graphs.leafMass
#print ATG.Graphs.leafMass
#print axioms ATG.Graphs.leafMass

#check ATG.Graphs.markedChannel
#print ATG.Graphs.markedChannel
#print axioms ATG.Graphs.markedChannel

#check ATG.Graphs.puncture_total
#print ATG.Graphs.puncture_total
#print axioms ATG.Graphs.puncture_total

#check ATG.Graphs.puncture_law
#print ATG.Graphs.puncture_law
#print axioms ATG.Graphs.puncture_law

#check ATG.Graphs.puncture_row
#print ATG.Graphs.puncture_row
#print axioms ATG.Graphs.puncture_row

#check ATG.Graphs.puncture_joint_swap
#print ATG.Graphs.puncture_joint_swap
#print axioms ATG.Graphs.puncture_joint_swap

#check ATG.Graphs.puncture_col
#print ATG.Graphs.puncture_col
#print axioms ATG.Graphs.puncture_col

#check ATG.Graphs.puncture_entry
#print ATG.Graphs.puncture_entry
#print axioms ATG.Graphs.puncture_entry

#check ATG.Graphs.puncture_left
#print ATG.Graphs.puncture_left
#print axioms ATG.Graphs.puncture_left

#check ATG.Graphs.puncture_right
#print ATG.Graphs.puncture_right
#print axioms ATG.Graphs.puncture_right

#check ATG.Graphs.mark_mass
#print ATG.Graphs.mark_mass
#print axioms ATG.Graphs.mark_mass

#check ATG.Graphs.puncture_three
#print ATG.Graphs.puncture_three
#print axioms ATG.Graphs.puncture_three

#check ATG.Graphs.squareRate
#print ATG.Graphs.squareRate
#print axioms ATG.Graphs.squareRate

#check ATG.Graphs.square_rate_formula
#print ATG.Graphs.square_rate_formula
#print axioms ATG.Graphs.square_rate_formula

#check ATG.Graphs.square_nonneg
#print ATG.Graphs.square_nonneg
#print axioms ATG.Graphs.square_nonneg

#check ATG.Graphs.square_limit
#print ATG.Graphs.square_limit
#print axioms ATG.Graphs.square_limit

#check ATG.Graphs.puncture_price
#print ATG.Graphs.puncture_price
#print axioms ATG.Graphs.puncture_price

#check ATG.Graphs.radix
#print ATG.Graphs.radix
#print axioms ATG.Graphs.radix

#check ATG.Graphs.radix_succ
#print ATG.Graphs.radix_succ
#print axioms ATG.Graphs.radix_succ

#check ATG.Graphs.radix_le
#print ATG.Graphs.radix_le
#print axioms ATG.Graphs.radix_le

#check ATG.Graphs.radix_lt
#print ATG.Graphs.radix_lt
#print axioms ATG.Graphs.radix_lt

#check ATG.Graphs.radix_injective
#print ATG.Graphs.radix_injective
#print axioms ATG.Graphs.radix_injective

#check ATG.Graphs.shifts
#print ATG.Graphs.shifts
#print axioms ATG.Graphs.shifts

#check ATG.Graphs.frequency_radix
#print ATG.Graphs.frequency_radix
#print axioms ATG.Graphs.frequency_radix

#check ATG.Graphs.shifts_separate
#print ATG.Graphs.shifts_separate
#print axioms ATG.Graphs.shifts_separate

#check ATG.Graphs.shifts_injective
#print ATG.Graphs.shifts_injective
#print axioms ATG.Graphs.shifts_injective

#check ATG.Graphs.order_exists
#print ATG.Graphs.order_exists
#print axioms ATG.Graphs.order_exists

#check ATG.Graphs.small_cost
#print ATG.Graphs.small_cost
#print axioms ATG.Graphs.small_cost

#check ATG.Graphs.harmonic_power_gap
#print ATG.Graphs.harmonic_power_gap
#print axioms ATG.Graphs.harmonic_power_gap

#check ATG.Graphs.fixed_circulant_gap
#print ATG.Graphs.fixed_circulant_gap
#print axioms ATG.Graphs.fixed_circulant_gap

#check ATG.Graphs.or_bound
#print ATG.Graphs.or_bound
#print axioms ATG.Graphs.or_bound

#check ATG.Graphs.or_exponential
#print ATG.Graphs.or_exponential
#print axioms ATG.Graphs.or_exponential

#check ATG.Graphs.or_logarithm
#print ATG.Graphs.or_logarithm
#print axioms ATG.Graphs.or_logarithm

#check ATG.Graphs.rare_information
#print ATG.Graphs.rare_information
#print axioms ATG.Graphs.rare_information

#check ATG.Graphs.rareBound
#print ATG.Graphs.rareBound
#print axioms ATG.Graphs.rareBound

#check ATG.Graphs.rare_deficit
#print ATG.Graphs.rare_deficit
#print axioms ATG.Graphs.rare_deficit

#check ATG.Graphs.rare_limit
#print ATG.Graphs.rare_limit
#print axioms ATG.Graphs.rare_limit

#check ATG.Graphs.information
#print ATG.Graphs.information
#print axioms ATG.Graphs.information

#check ATG.Graphs.deficit
#print ATG.Graphs.deficit
#print axioms ATG.Graphs.deficit

#check ATG.Graphs.gain
#print ATG.Graphs.gain
#print axioms ATG.Graphs.gain

#check ATG.Graphs.typePrice_reverse
#print ATG.Graphs.typePrice_reverse
#print axioms ATG.Graphs.typePrice_reverse

#check ATG.Graphs.continuous_information
#print ATG.Graphs.continuous_information
#print axioms ATG.Graphs.continuous_information

#check ATG.Graphs.continuous_deficit
#print ATG.Graphs.continuous_deficit
#print axioms ATG.Graphs.continuous_deficit

#check ATG.Graphs.continuous_gain
#print ATG.Graphs.continuous_gain
#print axioms ATG.Graphs.continuous_gain

#check ATG.Graphs.type_match
#print ATG.Graphs.type_match
#print axioms ATG.Graphs.type_match

#check ATG.Graphs.type_match_right
#print ATG.Graphs.type_match_right
#print axioms ATG.Graphs.type_match_right

#check ATG.Graphs.deficit_match
#print ATG.Graphs.deficit_match
#print axioms ATG.Graphs.deficit_match

#check ATG.Graphs.Rectangle
#print ATG.Graphs.Rectangle
#print axioms ATG.Graphs.Rectangle

#check ATG.Graphs.onSample
#print ATG.Graphs.onSample
#print axioms ATG.Graphs.onSample

#check ATG.Graphs.onSample_inj
#print ATG.Graphs.onSample_inj
#print axioms ATG.Graphs.onSample_inj

#check ATG.Graphs.onSample_range
#print ATG.Graphs.onSample_range
#print axioms ATG.Graphs.onSample_range

#check ATG.Graphs.onSample_rectangle
#print ATG.Graphs.onSample_rectangle
#print axioms ATG.Graphs.onSample_rectangle

#check ATG.Graphs.scaled_gain
#print ATG.Graphs.scaled_gain
#print axioms ATG.Graphs.scaled_gain

#check ATG.Graphs.lifted_gain
#print ATG.Graphs.lifted_gain
#print axioms ATG.Graphs.lifted_gain

#check ATG.Graphs.sample_gain
#print ATG.Graphs.sample_gain
#print axioms ATG.Graphs.sample_gain

#check ATG.Graphs.rectangle_gain
#print ATG.Graphs.rectangle_gain
#print axioms ATG.Graphs.rectangle_gain

#check ATG.Graphs.information_channel
#print ATG.Graphs.information_channel
#print axioms ATG.Graphs.information_channel

#check ATG.Graphs.selection
#print ATG.Graphs.selection
#print axioms ATG.Graphs.selection

#check ATG.Graphs.selected_channel
#print ATG.Graphs.selected_channel
#print axioms ATG.Graphs.selected_channel

#check ATG.Graphs.decision_mix
#print ATG.Graphs.decision_mix
#print axioms ATG.Graphs.decision_mix

#check ATG.Graphs.gain_refine
#print ATG.Graphs.gain_refine
#print axioms ATG.Graphs.gain_refine

#check ATG.Graphs.deficit_refine
#print ATG.Graphs.deficit_refine
#print axioms ATG.Graphs.deficit_refine

#check ATG.Graphs.gain_refine_right
#print ATG.Graphs.gain_refine_right
#print axioms ATG.Graphs.gain_refine_right

#check ATG.Graphs.Homogeneous.both
#print ATG.Graphs.Homogeneous.both
#print axioms ATG.Graphs.Homogeneous.both

#check ATG.Graphs.Homogeneous.tally_eq
#print ATG.Graphs.Homogeneous.tally_eq
#print axioms ATG.Graphs.Homogeneous.tally_eq

#check ATG.Graphs.regular_mass
#print ATG.Graphs.regular_mass
#print axioms ATG.Graphs.regular_mass

#check ATG.Graphs.regular_entropy
#print ATG.Graphs.regular_entropy
#print axioms ATG.Graphs.regular_entropy

#check ATG.Graphs.absent
#print ATG.Graphs.absent
#print axioms ATG.Graphs.absent

#check ATG.Graphs.regular_absent
#print ATG.Graphs.regular_absent
#print axioms ATG.Graphs.regular_absent

#check ATG.Graphs.regular_bound
#print ATG.Graphs.regular_bound
#print axioms ATG.Graphs.regular_bound

#check ATG.Graphs.regular_transitive
#print ATG.Graphs.regular_transitive
#print axioms ATG.Graphs.regular_transitive

#check ATG.Graphs.word_transitive
#print ATG.Graphs.word_transitive
#print axioms ATG.Graphs.word_transitive

#check ATG.Graphs.class_bound
#print ATG.Graphs.class_bound
#print axioms ATG.Graphs.class_bound

#check ATG.Graphs.copies
#print ATG.Graphs.copies
#print axioms ATG.Graphs.copies

#check ATG.Graphs.batch
#print ATG.Graphs.batch
#print axioms ATG.Graphs.batch

#check ATG.Graphs.batch_subadditive
#print ATG.Graphs.batch_subadditive
#print axioms ATG.Graphs.batch_subadditive

#check ATG.Graphs.batch_bdd
#print ATG.Graphs.batch_bdd
#print axioms ATG.Graphs.batch_bdd

#check ATG.Graphs.empiricalFee
#print ATG.Graphs.empiricalFee
#print axioms ATG.Graphs.empiricalFee

#check ATG.Graphs.empiricalFee_tendsto
#print ATG.Graphs.empiricalFee_tendsto
#print axioms ATG.Graphs.empiricalFee_tendsto

#check ATG.Graphs.batch_le
#print ATG.Graphs.batch_le
#print axioms ATG.Graphs.batch_le

#check ATG.Graphs.channel_image
#print ATG.Graphs.channel_image
#print axioms ATG.Graphs.channel_image

#check ATG.Graphs.gain_relabel
#print ATG.Graphs.gain_relabel
#print axioms ATG.Graphs.gain_relabel

#check ATG.Graphs.relative
#print ATG.Graphs.relative
#print axioms ATG.Graphs.relative

#check ATG.Graphs.relative_sum
#print ATG.Graphs.relative_sum
#print axioms ATG.Graphs.relative_sum

#check ATG.Graphs.flat_pos
#print ATG.Graphs.flat_pos
#print axioms ATG.Graphs.flat_pos

#check ATG.Graphs.tangent_test
#print ATG.Graphs.tangent_test
#print axioms ATG.Graphs.tangent_test

#check ATG.Graphs.relative_test
#print ATG.Graphs.relative_test
#print axioms ATG.Graphs.relative_test

#check ATG.Graphs.relative_nonneg
#print ATG.Graphs.relative_nonneg
#print axioms ATG.Graphs.relative_nonneg

#check ATG.Graphs.chi_term
#print ATG.Graphs.chi_term
#print axioms ATG.Graphs.chi_term

#check ATG.Graphs.relative_chi
#print ATG.Graphs.relative_chi
#print axioms ATG.Graphs.relative_chi

#check ATG.Graphs.log_affine_limit
#print ATG.Graphs.log_affine_limit
#print axioms ATG.Graphs.log_affine_limit

#check ATG.Graphs.observed_homogeneous
#print ATG.Graphs.observed_homogeneous
#print axioms ATG.Graphs.observed_homogeneous

#check ATG.Graphs.fee_translate_power
#print ATG.Graphs.fee_translate_power
#print axioms ATG.Graphs.fee_translate_power

#check ATG.Graphs.reverse_orbit
#print ATG.Graphs.reverse_orbit
#print axioms ATG.Graphs.reverse_orbit

#check ATG.Graphs.select_columns
#print ATG.Graphs.select_columns
#print axioms ATG.Graphs.select_columns

#check ATG.Graphs.split_columns
#print ATG.Graphs.split_columns
#print axioms ATG.Graphs.split_columns

#check ATG.Graphs.covered_columns
#print ATG.Graphs.covered_columns
#print axioms ATG.Graphs.covered_columns

#check ATG.Graphs.rectangle_lower
#print ATG.Graphs.rectangle_lower
#print axioms ATG.Graphs.rectangle_lower

#check ATG.Graphs.Ordinary
#print ATG.Graphs.Ordinary
#print axioms ATG.Graphs.Ordinary

#check ATG.Graphs.RowEdges
#print ATG.Graphs.RowEdges
#print axioms ATG.Graphs.RowEdges

#check ATG.Graphs.rowLeft
#print ATG.Graphs.rowLeft
#print axioms ATG.Graphs.rowLeft

#check ATG.Graphs.rowRight
#print ATG.Graphs.rowRight
#print axioms ATG.Graphs.rowRight

#check ATG.Graphs.exceptional
#print ATG.Graphs.exceptional
#print axioms ATG.Graphs.exceptional

#check ATG.Graphs.largeSize
#print ATG.Graphs.largeSize
#print axioms ATG.Graphs.largeSize

#check ATG.Graphs.large_pos
#print ATG.Graphs.large_pos
#print axioms ATG.Graphs.large_pos

#check ATG.Graphs.normal_card
#print ATG.Graphs.normal_card
#print axioms ATG.Graphs.normal_card

#check ATG.Graphs.row_holes
#print ATG.Graphs.row_holes
#print axioms ATG.Graphs.row_holes

#check ATG.Graphs.row_simple
#print ATG.Graphs.row_simple
#print axioms ATG.Graphs.row_simple

#check ATG.Graphs.row_lower
#print ATG.Graphs.row_lower
#print axioms ATG.Graphs.row_lower

#check ATG.Graphs.row_cost
#print ATG.Graphs.row_cost
#print axioms ATG.Graphs.row_cost

#check ATG.Graphs.row_gain
#print ATG.Graphs.row_gain
#print axioms ATG.Graphs.row_gain

#check ATG.Graphs.row_error
#print ATG.Graphs.row_error
#print axioms ATG.Graphs.row_error

#check ATG.Graphs.row_gain_zero
#print ATG.Graphs.row_gain_zero
#print axioms ATG.Graphs.row_gain_zero

#check ATG.Graphs.row_loss_identity
#print ATG.Graphs.row_loss_identity
#print axioms ATG.Graphs.row_loss_identity

#check ATG.Graphs.row_loss_limit
#print ATG.Graphs.row_loss_limit
#print axioms ATG.Graphs.row_loss_limit

#check ATG.Graphs.row_holes_limit
#print ATG.Graphs.row_holes_limit
#print axioms ATG.Graphs.row_holes_limit

#check ATG.Graphs.bool_joint
#print ATG.Graphs.bool_joint
#print axioms ATG.Graphs.bool_joint

#check ATG.Graphs.dilute_corner
#print ATG.Graphs.dilute_corner
#print axioms ATG.Graphs.dilute_corner

#check ATG.Graphs.missingMass
#print ATG.Graphs.missingMass
#print axioms ATG.Graphs.missingMass

#check ATG.Graphs.row_pair
#print ATG.Graphs.row_pair
#print axioms ATG.Graphs.row_pair

#check ATG.Graphs.forbidden_row
#print ATG.Graphs.forbidden_row
#print axioms ATG.Graphs.forbidden_row

#check ATG.Graphs.forbidden_sum
#print ATG.Graphs.forbidden_sum
#print axioms ATG.Graphs.forbidden_sum

#check ATG.Graphs.forbidden_bound
#print ATG.Graphs.forbidden_bound
#print axioms ATG.Graphs.forbidden_bound

#check ATG.Graphs.empiricalFee_reindex
#print ATG.Graphs.empiricalFee_reindex
#print axioms ATG.Graphs.empiricalFee_reindex

#check ATG.Graphs.empiricalFee_same
#print ATG.Graphs.empiricalFee_same
#print axioms ATG.Graphs.empiricalFee_same

#check ATG.Graphs.push_twice
#print ATG.Graphs.push_twice
#print axioms ATG.Graphs.push_twice

#check ATG.Graphs.samples
#print ATG.Graphs.samples
#print axioms ATG.Graphs.samples

#check ATG.Graphs.samples_tendsto
#print ATG.Graphs.samples_tendsto
#print axioms ATG.Graphs.samples_tendsto

#check ATG.Graphs.Sample
#print ATG.Graphs.Sample
#print axioms ATG.Graphs.Sample

#check ATG.Graphs.sample_nonempty
#print ATG.Graphs.sample_nonempty
#print axioms ATG.Graphs.sample_nonempty

#check ATG.Graphs.sample_tally
#print ATG.Graphs.sample_tally
#print axioms ATG.Graphs.sample_tally

#check ATG.Graphs.sample_limit
#print ATG.Graphs.sample_limit
#print axioms ATG.Graphs.sample_limit

#check ATG.Graphs.premium_observation
#print ATG.Graphs.premium_observation
#print axioms ATG.Graphs.premium_observation

#check ATG.Graphs.score_le_fee
#print ATG.Graphs.score_le_fee
#print axioms ATG.Graphs.score_le_fee

#check ATG.Graphs.credit
#print ATG.Graphs.credit
#print axioms ATG.Graphs.credit

#check ATG.Graphs.credit_unique
#print ATG.Graphs.credit_unique
#print axioms ATG.Graphs.credit_unique

#check ATG.Graphs.credit_bound
#print ATG.Graphs.credit_bound
#print axioms ATG.Graphs.credit_bound

#check ATG.Graphs.square_credit
#print ATG.Graphs.square_credit
#print axioms ATG.Graphs.square_credit

#check ATG.Graphs.credit_mean
#print ATG.Graphs.credit_mean
#print axioms ATG.Graphs.credit_mean

#check ATG.Graphs.sample_estimate
#print ATG.Graphs.sample_estimate
#print axioms ATG.Graphs.sample_estimate

#check ATG.Graphs.empirical_sharp
#print ATG.Graphs.empirical_sharp
#print axioms ATG.Graphs.empirical_sharp

#check ATG.Graphs.information_bound
#print ATG.Graphs.information_bound
#print axioms ATG.Graphs.information_bound

#check ATG.Graphs.gain_bound
#print ATG.Graphs.gain_bound
#print axioms ATG.Graphs.gain_bound

#check ATG.Graphs.informationRatios
#print ATG.Graphs.informationRatios
#print axioms ATG.Graphs.informationRatios

#check ATG.Graphs.sharp_constant
#print ATG.Graphs.sharp_constant
#print axioms ATG.Graphs.sharp_constant

#check ATG.Graphs.universal_coefficient
#print ATG.Graphs.universal_coefficient
#print axioms ATG.Graphs.universal_coefficient

#check ATG.Graphs.total_marginal
#print ATG.Graphs.total_marginal
#print axioms ATG.Graphs.total_marginal

#check ATG.Graphs.weighted_push
#print ATG.Graphs.weighted_push
#print axioms ATG.Graphs.weighted_push

#check ATG.Graphs.cellMiss
#print ATG.Graphs.cellMiss
#print axioms ATG.Graphs.cellMiss

#check ATG.Graphs.support_push
#print ATG.Graphs.support_push
#print axioms ATG.Graphs.support_push

#check ATG.Graphs.singleMiss
#print ATG.Graphs.singleMiss
#print axioms ATG.Graphs.singleMiss

#check ATG.Graphs.single_push
#print ATG.Graphs.single_push
#print axioms ATG.Graphs.single_push

#check ATG.Graphs.single_price
#print ATG.Graphs.single_price
#print axioms ATG.Graphs.single_price

#check ATG.Graphs.coin
#print ATG.Graphs.coin
#print axioms ATG.Graphs.coin

#check ATG.Graphs.coin_law
#print ATG.Graphs.coin_law
#print axioms ATG.Graphs.coin_law

#check ATG.Graphs.splitChannel
#print ATG.Graphs.splitChannel
#print axioms ATG.Graphs.splitChannel

#check ATG.Graphs.split_channel
#print ATG.Graphs.split_channel
#print axioms ATG.Graphs.split_channel

#check ATG.Graphs.splitLaw
#print ATG.Graphs.splitLaw
#print axioms ATG.Graphs.splitLaw

#check ATG.Graphs.orBit
#print ATG.Graphs.orBit
#print axioms ATG.Graphs.orBit

#check ATG.Graphs.split_three
#print ATG.Graphs.split_three
#print axioms ATG.Graphs.split_three

#check ATG.Graphs.split_zero
#print ATG.Graphs.split_zero
#print axioms ATG.Graphs.split_zero

#check ATG.Graphs.split_off
#print ATG.Graphs.split_off
#print axioms ATG.Graphs.split_off

#check ATG.Graphs.split_law
#print ATG.Graphs.split_law
#print axioms ATG.Graphs.split_law

#check ATG.Graphs.split_marginal
#print ATG.Graphs.split_marginal
#print axioms ATG.Graphs.split_marginal

#check ATG.Graphs.row_pair_sum
#print ATG.Graphs.row_pair_sum
#print axioms ATG.Graphs.row_pair_sum

#check ATG.Graphs.or_law
#print ATG.Graphs.or_law
#print axioms ATG.Graphs.or_law

#check ATG.Graphs.split_reverse_channel
#print ATG.Graphs.split_reverse_channel
#print axioms ATG.Graphs.split_reverse_channel

#check ATG.Graphs.or_gain
#print ATG.Graphs.or_gain
#print axioms ATG.Graphs.or_gain

#check ATG.Graphs.classFee_many_fin
#print ATG.Graphs.classFee_many_fin
#print axioms ATG.Graphs.classFee_many_fin

#check ATG.Graphs.classFee_many
#print ATG.Graphs.classFee_many
#print axioms ATG.Graphs.classFee_many

#check ATG.Graphs.Preserves
#print ATG.Graphs.Preserves
#print axioms ATG.Graphs.Preserves

#check ATG.Graphs.Symmetries
#print ATG.Graphs.Symmetries
#print axioms ATG.Graphs.Symmetries

#check ATG.Graphs.symmetry_id
#print ATG.Graphs.symmetry_id
#print axioms ATG.Graphs.symmetry_id

#check ATG.Graphs.symmetry_move
#print ATG.Graphs.symmetry_move
#print axioms ATG.Graphs.symmetry_move

#check ATG.Graphs.composeSymm
#print ATG.Graphs.composeSymm
#print axioms ATG.Graphs.composeSymm

#check ATG.Graphs.balancedWord
#print ATG.Graphs.balancedWord
#print axioms ATG.Graphs.balancedWord

#check ATG.Graphs.tally_transport
#print ATG.Graphs.tally_transport
#print axioms ATG.Graphs.tally_transport

#check ATG.Graphs.balanced_tally
#print ATG.Graphs.balanced_tally
#print axioms ATG.Graphs.balanced_tally

#check ATG.Graphs.symmetrize
#print ATG.Graphs.symmetrize
#print axioms ATG.Graphs.symmetrize

#check ATG.Graphs.classFee_transitive
#print ATG.Graphs.classFee_transitive
#print axioms ATG.Graphs.classFee_transitive

#check ATG.Graphs.tally_absent
#print ATG.Graphs.tally_absent
#print axioms ATG.Graphs.tally_absent

#check ATG.Graphs.channel_separate
#print ATG.Graphs.channel_separate
#print axioms ATG.Graphs.channel_separate

#check ATG.Graphs.premium_accept
#print ATG.Graphs.premium_accept
#print axioms ATG.Graphs.premium_accept

#check ATG.Graphs.premium_test
#print ATG.Graphs.premium_test
#print axioms ATG.Graphs.premium_test

#check ATG.Graphs.premium_rectangle
#print ATG.Graphs.premium_rectangle
#print axioms ATG.Graphs.premium_rectangle

#check ATG.Graphs.MapsEdge
#print ATG.Graphs.MapsEdge
#print axioms ATG.Graphs.MapsEdge

#check ATG.Graphs.MapsEdge.refl
#print ATG.Graphs.MapsEdge.refl
#print axioms ATG.Graphs.MapsEdge.refl

#check ATG.Graphs.MapsEdge.trans
#print ATG.Graphs.MapsEdge.trans
#print axioms ATG.Graphs.MapsEdge.trans

#check ATG.Graphs.MapsEdge.symm
#print ATG.Graphs.MapsEdge.symm
#print axioms ATG.Graphs.MapsEdge.symm

#check ATG.Graphs.stepSize
#print ATG.Graphs.stepSize
#print axioms ATG.Graphs.stepSize

#check ATG.Graphs.endpoint
#print ATG.Graphs.endpoint
#print axioms ATG.Graphs.endpoint

#check ATG.Graphs.stepSize_injective
#print ATG.Graphs.stepSize_injective
#print axioms ATG.Graphs.stepSize_injective

#check ATG.Graphs.simple_circulant
#print ATG.Graphs.simple_circulant
#print axioms ATG.Graphs.simple_circulant

#check ATG.Graphs.translate_edge
#print ATG.Graphs.translate_edge
#print axioms ATG.Graphs.translate_edge

#check ATG.Graphs.stepSize_radix
#print ATG.Graphs.stepSize_radix
#print axioms ATG.Graphs.stepSize_radix

#check ATG.Graphs.base_unit
#print ATG.Graphs.base_unit
#print axioms ATG.Graphs.base_unit

#check ATG.Graphs.rotate_edge
#print ATG.Graphs.rotate_edge
#print axioms ATG.Graphs.rotate_edge

#check ATG.Graphs.edge_transitive
#print ATG.Graphs.edge_transitive
#print axioms ATG.Graphs.edge_transitive

#check ATG.Graphs.information_push
#print ATG.Graphs.information_push
#print axioms ATG.Graphs.information_push

#check ATG.Graphs.deficit_push
#print ATG.Graphs.deficit_push
#print axioms ATG.Graphs.deficit_push

#check ATG.Graphs.gain_push
#print ATG.Graphs.gain_push
#print axioms ATG.Graphs.gain_push

#check ATG.Graphs.observe_congr
#print ATG.Graphs.observe_congr
#print axioms ATG.Graphs.observe_congr

#check ATG.Graphs.information_congr
#print ATG.Graphs.information_congr
#print axioms ATG.Graphs.information_congr

#check ATG.Graphs.typePrice_congr
#print ATG.Graphs.typePrice_congr
#print axioms ATG.Graphs.typePrice_congr

#check ATG.Graphs.deficit_congr
#print ATG.Graphs.deficit_congr
#print axioms ATG.Graphs.deficit_congr

#check ATG.Graphs.gain_congr
#print ATG.Graphs.gain_congr
#print axioms ATG.Graphs.gain_congr

#check ATG.Graphs.information_reverse
#print ATG.Graphs.information_reverse
#print axioms ATG.Graphs.information_reverse

#check ATG.Graphs.gain_reverse
#print ATG.Graphs.gain_reverse
#print axioms ATG.Graphs.gain_reverse

#check ATG.Graphs.three
#print ATG.Graphs.three
#print axioms ATG.Graphs.three

#check ATG.Graphs.threeInfo
#print ATG.Graphs.threeInfo
#print axioms ATG.Graphs.threeInfo

#check ATG.Graphs.threeGain
#print ATG.Graphs.threeGain
#print axioms ATG.Graphs.threeGain

#check ATG.Graphs.threeDeficit
#print ATG.Graphs.threeDeficit
#print axioms ATG.Graphs.threeDeficit

#check ATG.Graphs.three_law
#print ATG.Graphs.three_law
#print axioms ATG.Graphs.three_law

#check ATG.Graphs.three_fst
#print ATG.Graphs.three_fst
#print axioms ATG.Graphs.three_fst

#check ATG.Graphs.three_snd
#print ATG.Graphs.three_snd
#print axioms ATG.Graphs.three_snd

#check ATG.Graphs.three_joint
#print ATG.Graphs.three_joint
#print axioms ATG.Graphs.three_joint

#check ATG.Graphs.three_info_eq
#print ATG.Graphs.three_info_eq
#print axioms ATG.Graphs.three_info_eq

#check ATG.Graphs.three_info_log
#print ATG.Graphs.three_info_log
#print axioms ATG.Graphs.three_info_log

#check ATG.Graphs.three_info_lower
#print ATG.Graphs.three_info_lower
#print axioms ATG.Graphs.three_info_lower

#check ATG.Graphs.neg_log_le
#print ATG.Graphs.neg_log_le
#print axioms ATG.Graphs.neg_log_le

#check ATG.Graphs.three_info_upper
#print ATG.Graphs.three_info_upper
#print axioms ATG.Graphs.three_info_upper

#check ATG.Graphs.three_info_bound
#print ATG.Graphs.three_info_bound
#print axioms ATG.Graphs.three_info_bound

#check ATG.Graphs.three_bounds
#print ATG.Graphs.three_bounds
#print axioms ATG.Graphs.three_bounds

#check ATG.Graphs.three_reverse
#print ATG.Graphs.three_reverse
#print axioms ATG.Graphs.three_reverse

#check ATG.Graphs.partTensor
#print ATG.Graphs.partTensor
#print axioms ATG.Graphs.partTensor

#check ATG.Graphs.part_bound
#print ATG.Graphs.part_bound
#print axioms ATG.Graphs.part_bound

#check ATG.Graphs.fee_cover
#print ATG.Graphs.fee_cover
#print axioms ATG.Graphs.fee_cover

#check ATG.Graphs.tally_bound
#print ATG.Graphs.tally_bound
#print axioms ATG.Graphs.tally_bound

#check ATG.Graphs.histogram
#print ATG.Graphs.histogram
#print axioms ATG.Graphs.histogram

#check ATG.Graphs.class_cover
#print ATG.Graphs.class_cover
#print axioms ATG.Graphs.class_cover

#check ATG.Graphs.empiricalFee_le
#print ATG.Graphs.empiricalFee_le
#print axioms ATG.Graphs.empiricalFee_le

#check ATG.Graphs.log_error_limit
#print ATG.Graphs.log_error_limit
#print axioms ATG.Graphs.log_error_limit

#check ATG.Graphs.transitive_exact
#print ATG.Graphs.transitive_exact
#print axioms ATG.Graphs.transitive_exact

#check ATG.Graphs.empirical_marginal
#print ATG.Graphs.empirical_marginal
#print axioms ATG.Graphs.empirical_marginal

#check ATG.Graphs.entropy_injection
#print ATG.Graphs.entropy_injection
#print axioms ATG.Graphs.entropy_injection

#check ATG.Graphs.premium_score
#print ATG.Graphs.premium_score
#print axioms ATG.Graphs.premium_score

#check ATG.Graphs.charge_middle
#print ATG.Graphs.charge_middle
#print axioms ATG.Graphs.charge_middle

#check ATG.Graphs.fixed_type_gap
#print ATG.Graphs.fixed_type_gap
#print axioms ATG.Graphs.fixed_type_gap

#check ATG.Graphs.opposite_tests
#print ATG.Graphs.opposite_tests
#print axioms ATG.Graphs.opposite_tests

#check ATG.Graphs.swapped_simple
#print ATG.Graphs.swapped_simple
#print axioms ATG.Graphs.swapped_simple

#check ATG.Graphs.variance_cost
#print ATG.Graphs.variance_cost
#print axioms ATG.Graphs.variance_cost

#check ATG.Graphs.row_chi
#print ATG.Graphs.row_chi
#print axioms ATG.Graphs.row_chi

#check ATG.Graphs.total
#print ATG.Graphs.total
#print axioms ATG.Graphs.total

#check ATG.Graphs.normalized
#print ATG.Graphs.normalized
#print axioms ATG.Graphs.normalized

#check ATG.Graphs.weightedGain
#print ATG.Graphs.weightedGain
#print axioms ATG.Graphs.weightedGain

#check ATG.Graphs.total_nonneg
#print ATG.Graphs.total_nonneg
#print axioms ATG.Graphs.total_nonneg

#check ATG.Graphs.total_zero
#print ATG.Graphs.total_zero
#print axioms ATG.Graphs.total_zero

#check ATG.Graphs.normalized_law
#print ATG.Graphs.normalized_law
#print axioms ATG.Graphs.normalized_law

#check ATG.Graphs.weighted_nonneg
#print ATG.Graphs.weighted_nonneg
#print axioms ATG.Graphs.weighted_nonneg

#check ATG.Graphs.weighted_reverse
#print ATG.Graphs.weighted_reverse
#print axioms ATG.Graphs.weighted_reverse

#check ATG.Graphs.marginal_factor
#print ATG.Graphs.marginal_factor
#print axioms ATG.Graphs.marginal_factor

#check ATG.Graphs.marginal_normalized
#print ATG.Graphs.marginal_normalized
#print axioms ATG.Graphs.marginal_normalized

#check ATG.Graphs.weighted_channel
#print ATG.Graphs.weighted_channel
#print axioms ATG.Graphs.weighted_channel

#check ATG.Graphs.weighted_disclose
#print ATG.Graphs.weighted_disclose
#print axioms ATG.Graphs.weighted_disclose

#check ATG.Graphs.factorialError
#print ATG.Graphs.factorialError
#print axioms ATG.Graphs.factorialError

#check ATG.Graphs.factorial_error
#print ATG.Graphs.factorial_error
#print axioms ATG.Graphs.factorial_error

#check ATG.Graphs.entropy_counts
#print ATG.Graphs.entropy_counts
#print axioms ATG.Graphs.entropy_counts

#check ATG.Graphs.extent_error
#print ATG.Graphs.extent_error
#print axioms ATG.Graphs.extent_error

#check ATG.Graphs.extent_close
#print ATG.Graphs.extent_close
#print axioms ATG.Graphs.extent_close

#check ATG.Graphs.permWord
#print ATG.Graphs.permWord
#print axioms ATG.Graphs.permWord

#check ATG.Graphs.perm_homogeneous
#print ATG.Graphs.perm_homogeneous
#print axioms ATG.Graphs.perm_homogeneous

#check ATG.Graphs.tally
#print ATG.Graphs.tally
#print axioms ATG.Graphs.tally

#check ATG.Graphs.empirical
#print ATG.Graphs.empirical
#print axioms ATG.Graphs.empirical

#check ATG.Graphs.tally_congr
#print ATG.Graphs.tally_congr
#print axioms ATG.Graphs.tally_congr

#check ATG.Graphs.tally_equiv
#print ATG.Graphs.tally_equiv
#print axioms ATG.Graphs.tally_equiv

#check ATG.Graphs.permWord_iff
#print ATG.Graphs.permWord_iff
#print axioms ATG.Graphs.permWord_iff

#check ATG.Graphs.tally_sum
#print ATG.Graphs.tally_sum
#print axioms ATG.Graphs.tally_sum

#check ATG.Graphs.empirical_mem
#print ATG.Graphs.empirical_mem
#print axioms ATG.Graphs.empirical_mem

#check ATG.Graphs.perm_volume
#print ATG.Graphs.perm_volume
#print axioms ATG.Graphs.perm_volume

#check ATG.Graphs.Arc
#print ATG.Graphs.Arc
#print axioms ATG.Graphs.Arc

#check ATG.Graphs.arcL
#print ATG.Graphs.arcL
#print axioms ATG.Graphs.arcL

#check ATG.Graphs.arcR
#print ATG.Graphs.arcR
#print axioms ATG.Graphs.arcR

#check ATG.Graphs.arcBit
#print ATG.Graphs.arcBit
#print axioms ATG.Graphs.arcBit

#check ATG.Graphs.arcMap
#print ATG.Graphs.arcMap
#print axioms ATG.Graphs.arcMap

#check ATG.Graphs.arc_left
#print ATG.Graphs.arc_left
#print axioms ATG.Graphs.arc_left

#check ATG.Graphs.arc_right
#print ATG.Graphs.arc_right
#print axioms ATG.Graphs.arc_right

#check ATG.Graphs.arc_step
#print ATG.Graphs.arc_step
#print axioms ATG.Graphs.arc_step

#check ATG.Graphs.cast_under
#print ATG.Graphs.cast_under
#print axioms ATG.Graphs.cast_under

#check ATG.Graphs.arc_simple
#print ATG.Graphs.arc_simple
#print axioms ATG.Graphs.arc_simple

#check ATG.Graphs.arc_slice
#print ATG.Graphs.arc_slice
#print axioms ATG.Graphs.arc_slice

#check ATG.Graphs.block_decode
#print ATG.Graphs.block_decode
#print axioms ATG.Graphs.block_decode

#check ATG.Graphs.arc_pack
#print ATG.Graphs.arc_pack
#print axioms ATG.Graphs.arc_pack

#check ATG.Graphs.binary_cost
#print ATG.Graphs.binary_cost
#print axioms ATG.Graphs.binary_cost

#check ATG.Graphs.binary_limit
#print ATG.Graphs.binary_limit
#print axioms ATG.Graphs.binary_limit

#check ATG.Graphs.bitJoint
#print ATG.Graphs.bitJoint
#print axioms ATG.Graphs.bitJoint

#check ATG.Graphs.symJoint
#print ATG.Graphs.symJoint
#print axioms ATG.Graphs.symJoint

#check ATG.Graphs.maskJoint
#print ATG.Graphs.maskJoint
#print axioms ATG.Graphs.maskJoint

#check ATG.Graphs.mask_erased
#print ATG.Graphs.mask_erased
#print axioms ATG.Graphs.mask_erased

#check ATG.Graphs.mask_half
#print ATG.Graphs.mask_half
#print axioms ATG.Graphs.mask_half

#check ATG.Graphs.sym_channel
#print ATG.Graphs.sym_channel
#print axioms ATG.Graphs.sym_channel

#check ATG.Graphs.sym_gain
#print ATG.Graphs.sym_gain
#print axioms ATG.Graphs.sym_gain

#check ATG.Graphs.sym_value
#print ATG.Graphs.sym_value
#print axioms ATG.Graphs.sym_value

#check ATG.Graphs.branch
#print ATG.Graphs.branch
#print axioms ATG.Graphs.branch

#check ATG.Graphs.branch_law
#print ATG.Graphs.branch_law
#print axioms ATG.Graphs.branch_law

#check ATG.Graphs.branch_sum
#print ATG.Graphs.branch_sum
#print axioms ATG.Graphs.branch_sum

#check ATG.Graphs.branch_disclosure
#print ATG.Graphs.branch_disclosure
#print axioms ATG.Graphs.branch_disclosure

#check ATG.Graphs.componentFinite
#print ATG.Graphs.componentFinite
#print axioms ATG.Graphs.componentFinite

#check ATG.Graphs.component_mass
#print ATG.Graphs.component_mass
#print axioms ATG.Graphs.component_mass

#check ATG.Graphs.residual_bound
#print ATG.Graphs.residual_bound
#print axioms ATG.Graphs.residual_bound

#check ATG.Graphs.combineMod
#print ATG.Graphs.combineMod
#print axioms ATG.Graphs.combineMod

#check ATG.Graphs.crt_combine
#print ATG.Graphs.crt_combine
#print axioms ATG.Graphs.crt_combine

#check ATG.Graphs.combine_add
#print ATG.Graphs.combine_add
#print axioms ATG.Graphs.combine_add

#check ATG.Graphs.combine_injective
#print ATG.Graphs.combine_injective
#print axioms ATG.Graphs.combine_injective

#check ATG.Graphs.combine_bijective
#print ATG.Graphs.combine_bijective
#print axioms ATG.Graphs.combine_bijective

#check ATG.Graphs.phase_combine
#print ATG.Graphs.phase_combine
#print axioms ATG.Graphs.phase_combine

#check ATG.Graphs.opening
#print ATG.Graphs.opening
#print axioms ATG.Graphs.opening

#check ATG.Graphs.opening_bound
#print ATG.Graphs.opening_bound
#print axioms ATG.Graphs.opening_bound

#check ATG.Graphs.opening_limit
#print ATG.Graphs.opening_limit
#print axioms ATG.Graphs.opening_limit

#check ATG.Graphs.cycle_upper
#print ATG.Graphs.cycle_upper
#print axioms ATG.Graphs.cycle_upper

#check ATG.Graphs.cycle_lower
#print ATG.Graphs.cycle_lower
#print axioms ATG.Graphs.cycle_lower

#check ATG.Graphs.harmonic_limit
#print ATG.Graphs.harmonic_limit
#print axioms ATG.Graphs.harmonic_limit

#check ATG.Graphs.cycle_number
#print ATG.Graphs.cycle_number
#print axioms ATG.Graphs.cycle_number

#check ATG.Graphs.cycle_alpha
#print ATG.Graphs.cycle_alpha
#print axioms ATG.Graphs.cycle_alpha

#check ATG.Graphs.alpha_number
#print ATG.Graphs.alpha_number
#print axioms ATG.Graphs.alpha_number

#check ATG.Graphs.exponential_test
#print ATG.Graphs.exponential_test
#print axioms ATG.Graphs.exponential_test

#check ATG.Graphs.exponential_remainder
#print ATG.Graphs.exponential_remainder
#print axioms ATG.Graphs.exponential_remainder

#check ATG.Graphs.dual_pair
#print ATG.Graphs.dual_pair
#print axioms ATG.Graphs.dual_pair

#check ATG.Graphs.scaled_path
#print ATG.Graphs.scaled_path
#print axioms ATG.Graphs.scaled_path

#check ATG.Graphs.degree_cube
#print ATG.Graphs.degree_cube
#print axioms ATG.Graphs.degree_cube

#check ATG.Graphs.effective_gain
#print ATG.Graphs.effective_gain
#print axioms ATG.Graphs.effective_gain

#check ATG.Graphs.polynomial_gap
#print ATG.Graphs.polynomial_gap
#print axioms ATG.Graphs.polynomial_gap

#check ATG.Graphs.erased
#print ATG.Graphs.erased
#print axioms ATG.Graphs.erased

#check ATG.Graphs.halfLaw
#print ATG.Graphs.halfLaw
#print axioms ATG.Graphs.halfLaw

#check ATG.Graphs.flash
#print ATG.Graphs.flash
#print axioms ATG.Graphs.flash

#check ATG.Graphs.path_mixture
#print ATG.Graphs.path_mixture
#print axioms ATG.Graphs.path_mixture

#check ATG.Graphs.half_gain
#print ATG.Graphs.half_gain
#print axioms ATG.Graphs.half_gain

#check ATG.Graphs.mask_sum
#print ATG.Graphs.mask_sum
#print axioms ATG.Graphs.mask_sum

#check ATG.Graphs.erase_match
#print ATG.Graphs.erase_match
#print axioms ATG.Graphs.erase_match

#check ATG.Graphs.stepEnd
#print ATG.Graphs.stepEnd
#print axioms ATG.Graphs.stepEnd

#check ATG.Graphs.stepFee
#print ATG.Graphs.stepFee
#print axioms ATG.Graphs.stepFee

#check ATG.Graphs.bitStep
#print ATG.Graphs.bitStep
#print axioms ATG.Graphs.bitStep

#check ATG.Graphs.cycleFee
#print ATG.Graphs.cycleFee
#print axioms ATG.Graphs.cycleFee

#check ATG.Graphs.cycleGain
#print ATG.Graphs.cycleGain
#print axioms ATG.Graphs.cycleGain

#check ATG.Graphs.cycleFee_eq
#print ATG.Graphs.cycleFee_eq
#print axioms ATG.Graphs.cycleFee_eq

#check ATG.Graphs.cycle_simple
#print ATG.Graphs.cycle_simple
#print axioms ATG.Graphs.cycle_simple

#check ATG.Graphs.cycle_moves
#print ATG.Graphs.cycle_moves
#print axioms ATG.Graphs.cycle_moves

#check ATG.Graphs.cycle_flat
#print ATG.Graphs.cycle_flat
#print axioms ATG.Graphs.cycle_flat

#check ATG.Graphs.diagonal_fee
#print ATG.Graphs.diagonal_fee
#print axioms ATG.Graphs.diagonal_fee

#check ATG.Graphs.join_saturated
#print ATG.Graphs.join_saturated
#print axioms ATG.Graphs.join_saturated

#check ATG.Graphs.accept_left
#print ATG.Graphs.accept_left
#print axioms ATG.Graphs.accept_left

#check ATG.Graphs.filtered_gain
#print ATG.Graphs.filtered_gain
#print axioms ATG.Graphs.filtered_gain

#check ATG.Graphs.restrict_gain
#print ATG.Graphs.restrict_gain
#print axioms ATG.Graphs.restrict_gain

#check ATG.Graphs.mirror
#print ATG.Graphs.mirror
#print axioms ATG.Graphs.mirror

#check ATG.Graphs.reflectBits
#print ATG.Graphs.reflectBits
#print axioms ATG.Graphs.reflectBits

#check ATG.Graphs.oneChange
#print ATG.Graphs.oneChange
#print axioms ATG.Graphs.oneChange

#check ATG.Graphs.reflect_injective
#print ATG.Graphs.reflect_injective
#print axioms ATG.Graphs.reflect_injective

#check ATG.Graphs.reflect_joint
#print ATG.Graphs.reflect_joint
#print axioms ATG.Graphs.reflect_joint

#check ATG.Graphs.reflect_next
#print ATG.Graphs.reflect_next
#print axioms ATG.Graphs.reflect_next

#check ATG.Graphs.reflected_code
#print ATG.Graphs.reflected_code
#print axioms ATG.Graphs.reflected_code

#check ATG.Graphs.cyclic_code
#print ATG.Graphs.cyclic_code
#print axioms ATG.Graphs.cyclic_code

#check ATG.Graphs.law_strict
#print ATG.Graphs.law_strict
#print axioms ATG.Graphs.law_strict

#check ATG.Graphs.individual_equality
#print ATG.Graphs.individual_equality
#print axioms ATG.Graphs.individual_equality

#check ATG.Graphs.path_common
#print ATG.Graphs.path_common
#print axioms ATG.Graphs.path_common

#check ATG.Graphs.residual_sharp
#print ATG.Graphs.residual_sharp
#print axioms ATG.Graphs.residual_sharp

#check ATG.Graphs.packing_limit
#print ATG.Graphs.packing_limit
#print axioms ATG.Graphs.packing_limit

#check ATG.Graphs.cycle_cauchy
#print ATG.Graphs.cycle_cauchy
#print axioms ATG.Graphs.cycle_cauchy

#check ATG.Graphs.cycle_limit
#print ATG.Graphs.cycle_limit
#print axioms ATG.Graphs.cycle_limit

#check ATG.Graphs.row_cube
#print ATG.Graphs.row_cube
#print axioms ATG.Graphs.row_cube

#check ATG.Graphs.largest_mass
#print ATG.Graphs.largest_mass
#print axioms ATG.Graphs.largest_mass

#check ATG.Graphs.pathDegree
#print ATG.Graphs.pathDegree
#print axioms ATG.Graphs.pathDegree

#check ATG.Graphs.pathMass
#print ATG.Graphs.pathMass
#print axioms ATG.Graphs.pathMass

#check ATG.Graphs.path_degree
#print ATG.Graphs.path_degree
#print axioms ATG.Graphs.path_degree

#check ATG.Graphs.path_cube
#print ATG.Graphs.path_cube
#print axioms ATG.Graphs.path_cube

#check ATG.Graphs.tilted
#print ATG.Graphs.tilted
#print axioms ATG.Graphs.tilted

#check ATG.Graphs.tilted_law
#print ATG.Graphs.tilted_law
#print axioms ATG.Graphs.tilted_law

#check ATG.Graphs.tilted_zero
#print ATG.Graphs.tilted_zero
#print axioms ATG.Graphs.tilted_zero

#check ATG.Graphs.tilt_cost
#print ATG.Graphs.tilt_cost
#print axioms ATG.Graphs.tilt_cost

#check ATG.Graphs.commonWeight
#print ATG.Graphs.commonWeight
#print axioms ATG.Graphs.commonWeight

#check ATG.Graphs.weight_pos
#print ATG.Graphs.weight_pos
#print axioms ATG.Graphs.weight_pos

#check ATG.Graphs.keep
#print ATG.Graphs.keep
#print axioms ATG.Graphs.keep

#check ATG.Graphs.keep_le
#print ATG.Graphs.keep_le
#print axioms ATG.Graphs.keep_le

#check ATG.Graphs.minor_power
#print ATG.Graphs.minor_power
#print axioms ATG.Graphs.minor_power

#check ATG.Graphs.disclosureInfo
#print ATG.Graphs.disclosureInfo
#print axioms ATG.Graphs.disclosureInfo

#check ATG.Graphs.mixture_lower
#print ATG.Graphs.mixture_lower
#print axioms ATG.Graphs.mixture_lower

#check ATG.Graphs.mixture_upper
#print ATG.Graphs.mixture_upper
#print axioms ATG.Graphs.mixture_upper

#check ATG.Graphs.auxiliary_bound
#print ATG.Graphs.auxiliary_bound
#print axioms ATG.Graphs.auxiliary_bound

#check ATG.Graphs.common_mixture
#print ATG.Graphs.common_mixture
#print axioms ATG.Graphs.common_mixture

#check ATG.Graphs.tilted_limit
#print ATG.Graphs.tilted_limit
#print axioms ATG.Graphs.tilted_limit

#check ATG.Graphs.tilted_positive
#print ATG.Graphs.tilted_positive
#print axioms ATG.Graphs.tilted_positive

#check ATG.Graphs.Obstruction
#print ATG.Graphs.Obstruction
#print axioms ATG.Graphs.Obstruction

#check ATG.Graphs.law_separation
#print ATG.Graphs.law_separation
#print axioms ATG.Graphs.law_separation

#check ATG.Graphs.posterior
#print ATG.Graphs.posterior
#print axioms ATG.Graphs.posterior

#check ATG.Graphs.symbol
#print ATG.Graphs.symbol
#print axioms ATG.Graphs.symbol

#check ATG.Graphs.bit_channel
#print ATG.Graphs.bit_channel
#print axioms ATG.Graphs.bit_channel

#check ATG.Graphs.bit_posterior
#print ATG.Graphs.bit_posterior
#print axioms ATG.Graphs.bit_posterior

#check ATG.Graphs.one_match
#print ATG.Graphs.one_match
#print axioms ATG.Graphs.one_match

#check ATG.Graphs.pair_cols
#print ATG.Graphs.pair_cols
#print axioms ATG.Graphs.pair_cols

#check ATG.Graphs.credit_exact
#print ATG.Graphs.credit_exact
#print axioms ATG.Graphs.credit_exact

#check ATG.Graphs.sample_refined
#print ATG.Graphs.sample_refined
#print axioms ATG.Graphs.sample_refined

#check ATG.Graphs.parityVertex
#print ATG.Graphs.parityVertex
#print axioms ATG.Graphs.parityVertex

#check ATG.Graphs.parity_bijective
#print ATG.Graphs.parity_bijective
#print axioms ATG.Graphs.parity_bijective

#check ATG.Graphs.parity_add
#print ATG.Graphs.parity_add
#print axioms ATG.Graphs.parity_add

#check ATG.Graphs.parity_fee
#print ATG.Graphs.parity_fee
#print axioms ATG.Graphs.parity_fee

#check ATG.Graphs.discrepancy
#print ATG.Graphs.discrepancy
#print axioms ATG.Graphs.discrepancy

#check ATG.Graphs.discrepancy_le
#print ATG.Graphs.discrepancy_le
#print axioms ATG.Graphs.discrepancy_le

#check ATG.Graphs.cycle_to_path
#print ATG.Graphs.cycle_to_path
#print axioms ATG.Graphs.cycle_to_path

#check ATG.Graphs.path_number
#print ATG.Graphs.path_number
#print axioms ATG.Graphs.path_number

#check ATG.Graphs.graph_number
#print ATG.Graphs.graph_number
#print axioms ATG.Graphs.graph_number

#check ATG.Graphs.corner_number
#print ATG.Graphs.corner_number
#print axioms ATG.Graphs.corner_number

#check ATG.Graphs.price_list
#print ATG.Graphs.price_list
#print axioms ATG.Graphs.price_list

#check ATG.Graphs.gain_power
#print ATG.Graphs.gain_power
#print axioms ATG.Graphs.gain_power

#check ATG.Graphs.uniform_path_gap
#print ATG.Graphs.uniform_path_gap
#print axioms ATG.Graphs.uniform_path_gap

#check ATG.Graphs.combined
#print ATG.Graphs.combined
#print axioms ATG.Graphs.combined

#check ATG.Graphs.combined_fee
#print ATG.Graphs.combined_fee
#print axioms ATG.Graphs.combined_fee

#check ATG.Graphs.combined_list
#print ATG.Graphs.combined_list
#print axioms ATG.Graphs.combined_list

#check ATG.Graphs.combined_discrepancy
#print ATG.Graphs.combined_discrepancy
#print axioms ATG.Graphs.combined_discrepancy

#check ATG.Graphs.discrepancy_small
#print ATG.Graphs.discrepancy_small
#print axioms ATG.Graphs.discrepancy_small

#check ATG.Graphs.shared_column
#print ATG.Graphs.shared_column
#print axioms ATG.Graphs.shared_column

#check ATG.Graphs.rowLaw
#print ATG.Graphs.rowLaw
#print axioms ATG.Graphs.rowLaw

#check ATG.Graphs.common_row
#print ATG.Graphs.common_row
#print axioms ATG.Graphs.common_row

#check ATG.Graphs.ComponentProduct
#print ATG.Graphs.ComponentProduct
#print axioms ATG.Graphs.ComponentProduct

#check ATG.Graphs.rank_one
#print ATG.Graphs.rank_one
#print axioms ATG.Graphs.rank_one

#check ATG.Graphs.room
#print ATG.Graphs.room
#print axioms ATG.Graphs.room

#check ATG.Graphs.room_concat
#print ATG.Graphs.room_concat
#print axioms ATG.Graphs.room_concat

#check ATG.Graphs.slack
#print ATG.Graphs.slack
#print axioms ATG.Graphs.slack

#check ATG.Graphs.room_limit
#print ATG.Graphs.room_limit
#print axioms ATG.Graphs.room_limit

#check ATG.Graphs.slack_concave
#print ATG.Graphs.slack_concave
#print axioms ATG.Graphs.slack_concave

#check ATG.Graphs.movement
#print ATG.Graphs.movement
#print axioms ATG.Graphs.movement

#check ATG.Graphs.extent_simple
#print ATG.Graphs.extent_simple
#print axioms ATG.Graphs.extent_simple

#check ATG.Graphs.extent_onto
#print ATG.Graphs.extent_onto
#print axioms ATG.Graphs.extent_onto

#check ATG.Graphs.slice_edges
#print ATG.Graphs.slice_edges
#print axioms ATG.Graphs.slice_edges

#check ATG.Graphs.slope
#print ATG.Graphs.slope
#print axioms ATG.Graphs.slope

#check ATG.Graphs.chart
#print ATG.Graphs.chart
#print axioms ATG.Graphs.chart

#check ATG.Graphs.interpolate_slope
#print ATG.Graphs.interpolate_slope
#print axioms ATG.Graphs.interpolate_slope

#check ATG.Graphs.slope_bound
#print ATG.Graphs.slope_bound
#print axioms ATG.Graphs.slope_bound

#check ATG.Graphs.density_cost
#print ATG.Graphs.density_cost
#print axioms ATG.Graphs.density_cost

#check ATG.Graphs.spreadCost
#print ATG.Graphs.spreadCost
#print axioms ATG.Graphs.spreadCost

#check ATG.Graphs.spread_row
#print ATG.Graphs.spread_row
#print axioms ATG.Graphs.spread_row

#check ATG.Graphs.loss_spread
#print ATG.Graphs.loss_spread
#print axioms ATG.Graphs.loss_spread

#check ATG.Graphs.spread_le
#print ATG.Graphs.spread_le
#print axioms ATG.Graphs.spread_le

#check ATG.Graphs.alpha_path
#print ATG.Graphs.alpha_path
#print axioms ATG.Graphs.alpha_path

#check ATG.Graphs.uniform_from_path
#print ATG.Graphs.uniform_from_path
#print axioms ATG.Graphs.uniform_from_path

#check ATG.Graphs.coefficient_strict
#print ATG.Graphs.coefficient_strict
#print axioms ATG.Graphs.coefficient_strict

#check ATG.Graphs.cycle_ratio
#print ATG.Graphs.cycle_ratio
#print axioms ATG.Graphs.cycle_ratio

#check ATG.Graphs.auxiliary_interval
#print ATG.Graphs.auxiliary_interval
#print axioms ATG.Graphs.auxiliary_interval

#check ATG.Graphs.auxiliary_variable
#print ATG.Graphs.auxiliary_variable
#print axioms ATG.Graphs.auxiliary_variable

#check ATG.Graphs.strict_collision
#print ATG.Graphs.strict_collision
#print axioms ATG.Graphs.strict_collision

#check ATG.Graphs.fibre_size
#print ATG.Graphs.fibre_size
#print axioms ATG.Graphs.fibre_size

#check ATG.Graphs.fraction_exact
#print ATG.Graphs.fraction_exact
#print axioms ATG.Graphs.fraction_exact

#check ATG.Graphs.translates_exact
#print ATG.Graphs.translates_exact
#print axioms ATG.Graphs.translates_exact

#check ATG.Graphs.width_exact
#print ATG.Graphs.width_exact
#print axioms ATG.Graphs.width_exact

#check ATG.Graphs.penalty_spread
#print ATG.Graphs.penalty_spread
#print axioms ATG.Graphs.penalty_spread

#check ATG.Graphs.sixth_factor
#print ATG.Graphs.sixth_factor
#print axioms ATG.Graphs.sixth_factor

#check ATG.Graphs.loss_ratio_sixth
#print ATG.Graphs.loss_ratio_sixth
#print axioms ATG.Graphs.loss_ratio_sixth

#check ATG.Graphs.sample_comparison
#print ATG.Graphs.sample_comparison
#print axioms ATG.Graphs.sample_comparison

#check ATG.Graphs.cycle_chain
#print ATG.Graphs.cycle_chain
#print axioms ATG.Graphs.cycle_chain

#check ATG.Graphs.cycle_information
#print ATG.Graphs.cycle_information
#print axioms ATG.Graphs.cycle_information

#check ATG.Graphs.row_log_gain
#print ATG.Graphs.row_log_gain
#print axioms ATG.Graphs.row_log_gain

#check ATG.Graphs.uniform_chi_identity
#print ATG.Graphs.uniform_chi_identity
#print axioms ATG.Graphs.uniform_chi_identity

#check ATG.Graphs.puncture_counts
#print ATG.Graphs.puncture_counts
#print axioms ATG.Graphs.puncture_counts

#check ATG.Graphs.credit_total
#print ATG.Graphs.credit_total
#print axioms ATG.Graphs.credit_total

#check ATG.Graphs.credit_cases
#print ATG.Graphs.credit_cases
#print axioms ATG.Graphs.credit_cases

#check ATG.Graphs.harmonic_usage
#print ATG.Graphs.harmonic_usage
#print axioms ATG.Graphs.harmonic_usage

#check ATG.Graphs.harmonic_normalization
#print ATG.Graphs.harmonic_normalization
#print axioms ATG.Graphs.harmonic_normalization

#check ATG.Graphs.translate_count
#print ATG.Graphs.translate_count
#print axioms ATG.Graphs.translate_count

#check ATG.Graphs.two_frequencies_collide
#print ATG.Graphs.two_frequencies_collide
#print axioms ATG.Graphs.two_frequencies_collide

#check ATG.Graphs.specified_circulant
#print ATG.Graphs.specified_circulant
#print axioms ATG.Graphs.specified_circulant

#check ATG.Graphs.nonzero_list
#print ATG.Graphs.nonzero_list
#print axioms ATG.Graphs.nonzero_list

#check ATG.Graphs.multiplicity_cover
#print ATG.Graphs.multiplicity_cover
#print axioms ATG.Graphs.multiplicity_cover

#check ATG.Graphs.nonzero_transfer
#print ATG.Graphs.nonzero_transfer
#print axioms ATG.Graphs.nonzero_transfer

#check ATG.Graphs.binary_orbit
#print ATG.Graphs.binary_orbit
#print axioms ATG.Graphs.binary_orbit

#check ATG.Graphs.binary_nonzero
#print ATG.Graphs.binary_nonzero
#print axioms ATG.Graphs.binary_nonzero

#check ATG.Graphs.log_copy
#print ATG.Graphs.log_copy
#print axioms ATG.Graphs.log_copy

#check ATG.Graphs.positions_card
#print ATG.Graphs.positions_card
#print axioms ATG.Graphs.positions_card

#check ATG.Graphs.exponential_point
#print ATG.Graphs.exponential_point
#print axioms ATG.Graphs.exponential_point

#check ATG.Graphs.parity_exact
#print ATG.Graphs.parity_exact
#print axioms ATG.Graphs.parity_exact

#check ATG.Graphs.combined_exact
#print ATG.Graphs.combined_exact
#print axioms ATG.Graphs.combined_exact

#check ATG.Graphs.discrepancy_sum
#print ATG.Graphs.discrepancy_sum
#print axioms ATG.Graphs.discrepancy_sum

#check ATG.Graphs.listDifference
#print ATG.Graphs.listDifference
#print axioms ATG.Graphs.listDifference

#check ATG.Graphs.bit_discrepancy
#print ATG.Graphs.bit_discrepancy
#print axioms ATG.Graphs.bit_discrepancy

#check ATG.Graphs.many_cycles
#print ATG.Graphs.many_cycles
#print axioms ATG.Graphs.many_cycles

#check ATG.Graphs.gray_bijection
#print ATG.Graphs.gray_bijection
#print axioms ATG.Graphs.gray_bijection

#check ATG.Graphs.componentTotal
#print ATG.Graphs.componentTotal
#print axioms ATG.Graphs.componentTotal

#check ATG.Graphs.component_sum
#print ATG.Graphs.component_sum
#print axioms ATG.Graphs.component_sum

#check ATG.Graphs.optimal_law
#print ATG.Graphs.optimal_law
#print axioms ATG.Graphs.optimal_law

#check ATG.Graphs.equiv_law
#print ATG.Graphs.equiv_law
#print axioms ATG.Graphs.equiv_law

#check ATG.Graphs.word_price
#print ATG.Graphs.word_price
#print axioms ATG.Graphs.word_price

#check ATG.Graphs.gain_power_eq
#print ATG.Graphs.gain_power_eq
#print axioms ATG.Graphs.gain_power_eq

#check ATG.Graphs.otherFactors
#print ATG.Graphs.otherFactors
#print axioms ATG.Graphs.otherFactors

#check ATG.Graphs.times_other
#print ATG.Graphs.times_other
#print axioms ATG.Graphs.times_other

#check ATG.Graphs.aggregate
#print ATG.Graphs.aggregate
#print axioms ATG.Graphs.aggregate

#check ATG.Graphs.aggregate_coordinate
#print ATG.Graphs.aggregate_coordinate
#print axioms ATG.Graphs.aggregate_coordinate

#check ATG.Graphs.aggregate_bijective
#print ATG.Graphs.aggregate_bijective
#print axioms ATG.Graphs.aggregate_bijective

#check ATG.Graphs.family_shifts
#print ATG.Graphs.family_shifts
#print axioms ATG.Graphs.family_shifts

#check ATG.Graphs.aggregate_phase
#print ATG.Graphs.aggregate_phase
#print axioms ATG.Graphs.aggregate_phase

#check ATG.Graphs.edge_labels_distinct
#print ATG.Graphs.edge_labels_distinct
#print axioms ATG.Graphs.edge_labels_distinct

#check ATG.Graphs.common_factor
#print ATG.Graphs.common_factor
#print axioms ATG.Graphs.common_factor

#check ATG.Graphs.positiveLaw
#print ATG.Graphs.positiveLaw
#print axioms ATG.Graphs.positiveLaw

#check ATG.Graphs.positive_push
#print ATG.Graphs.positive_push
#print axioms ATG.Graphs.positive_push

#check ATG.Graphs.positive_law
#print ATG.Graphs.positive_law
#print axioms ATG.Graphs.positive_law

#check ATG.Graphs.support_equality
#print ATG.Graphs.support_equality
#print axioms ATG.Graphs.support_equality

#check ATG.Graphs.deficit_refine_right
#print ATG.Graphs.deficit_refine_right
#print axioms ATG.Graphs.deficit_refine_right

#check ATG.Graphs.support_decomposition
#print ATG.Graphs.support_decomposition
#print axioms ATG.Graphs.support_decomposition

#check ATG.Graphs.support_separation
#print ATG.Graphs.support_separation
#print axioms ATG.Graphs.support_separation

#check ATG.Graphs.pair_collision
#print ATG.Graphs.pair_collision
#print axioms ATG.Graphs.pair_collision

#check ATG.Graphs.missed_rounds
#print ATG.Graphs.missed_rounds
#print axioms ATG.Graphs.missed_rounds

#check ATG.Graphs.missed_translates
#print ATG.Graphs.missed_translates
#print axioms ATG.Graphs.missed_translates

#check ATG.Graphs.missed_cover
#print ATG.Graphs.missed_cover
#print axioms ATG.Graphs.missed_cover

#check ATG.Graphs.coordinate_expectation
#print ATG.Graphs.coordinate_expectation
#print axioms ATG.Graphs.coordinate_expectation

#check ATG.Graphs.product_entropy
#print ATG.Graphs.product_entropy
#print axioms ATG.Graphs.product_entropy

#check ATG.Graphs.tuple_disclosure
#print ATG.Graphs.tuple_disclosure
#print axioms ATG.Graphs.tuple_disclosure

#check ATG.Graphs.tuple_disclosure_right
#print ATG.Graphs.tuple_disclosure_right
#print axioms ATG.Graphs.tuple_disclosure_right
