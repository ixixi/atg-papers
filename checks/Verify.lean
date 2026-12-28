module

import ATG
import all ATG.Foundations.Triple
import all ATG.Foundations.Wire
import all ATG.A.Perturbation
import all ATG.A.PriceGap
import all ATG.A.Sparse
import all ATG.A.Sampling
import all ATG.A.LowPrice
import all ATG.A.Walsh
import all ATG.A.Cuts
import all ATG.A.Gram
import all ATG.A.Rectangle
import all ATG.A.Excess
import all ATG.A.Comparison
import all ATG.Types.Entropy
import all ATG.Types.Selection
import all ATG.B.Components
import all ATG.B.Filters
import all ATG.B.Golden
import all ATG.B.Optimizer
import all ATG.B.Cycle
import all ATG.B.PrimeSelection
import all ATG.D.RankTest
import all ATG.D.Catalyst
import all ATG.E.Contraction
import all ATG.E.Catalyst
import all ATG.E.Singular
import all ATG.E.Labels
import all ATG.E.Pencil
import all ATG.E.Steps
import all ATG.E.Certificate
import all ATG.E.Words
import all ATG.E.Frames
import all ATG.E.Threshold

#check ATG.Triple
#print ATG.Triple
#print axioms ATG.Triple

#check ATG.localImage
#print ATG.localImage
#print axioms ATG.localImage

#check ATG.blockSum
#print ATG.blockSum
#print axioms ATG.blockSum

#check ATG.delta
#print ATG.delta
#print axioms ATG.delta

#check ATG.foldLeg
#print ATG.foldLeg
#print axioms ATG.foldLeg

#check ATG.Evaluation
#print ATG.Evaluation
#print axioms ATG.Evaluation

#check ATG.MonotoneLocal
#print ATG.MonotoneLocal
#print axioms ATG.MonotoneLocal

#check ATG.AdditiveBlocks
#print ATG.AdditiveBlocks
#print axioms ATG.AdditiveBlocks

#check ATG.fold_blockSum
#print ATG.fold_blockSum
#print axioms ATG.fold_blockSum

#check ATG.image_scale
#print ATG.image_scale
#print axioms ATG.image_scale

#check ATG.ordinary_add_le
#print ATG.ordinary_add_le
#print axioms ATG.ordinary_add_le

#check ATG.scale_eq
#print ATG.scale_eq
#print axioms ATG.scale_eq

#check ATG.pencil_estimate
#print ATG.pencil_estimate
#print axioms ATG.pencil_estimate

#check ATG.wire
#print ATG.wire
#print axioms ATG.wire

#check ATG.WireLaw
#print ATG.WireLaw
#print axioms ATG.WireLaw

#check ATG.zero_price_le
#print ATG.zero_price_le
#print axioms ATG.zero_price_le

#check ATG.one_le_price
#print ATG.one_le_price
#print axioms ATG.one_le_price

#check ATG.price_sum_le
#print ATG.price_sum_le
#print axioms ATG.price_sum_le

#check ATG.A.minor
#print ATG.A.minor
#print axioms ATG.A.minor

#check ATG.A.Uniform
#print ATG.A.Uniform
#print axioms ATG.A.Uniform

#check ATG.A.SameSigns
#print ATG.A.SameSigns
#print axioms ATG.A.SameSigns

#check ATG.A.SameSigns.uniform
#print ATG.A.SameSigns.uniform
#print axioms ATG.A.SameSigns.uniform

#check ATG.A.extend
#print ATG.A.extend
#print axioms ATG.A.extend

#check ATG.A.minor_extend
#print ATG.A.minor_extend
#print axioms ATG.A.minor_extend

#check ATG.A.uniform_extend_iff
#print ATG.A.uniform_extend_iff
#print axioms ATG.A.uniform_extend_iff

#check ATG.A.extend_pencil
#print ATG.A.extend_pencil
#print axioms ATG.A.extend_pencil

#check ATG.A.continuous_minor_pencil
#print ATG.A.continuous_minor_pencil
#print axioms ATG.A.continuous_minor_pencil

#check ATG.A.sign_interval
#print ATG.A.sign_interval
#print axioms ATG.A.sign_interval

#check ATG.A.small_segment
#print ATG.A.small_segment
#print axioms ATG.A.small_segment

#check ATG.A.columns
#print ATG.A.columns
#print axioms ATG.A.columns

#check ATG.A.columns_pencil
#print ATG.A.columns_pencil
#print axioms ATG.A.columns_pencil

#check ATG.A.value
#print ATG.A.value
#print axioms ATG.A.value

#check ATG.A.bits
#print ATG.A.bits
#print axioms ATG.A.bits

#check ATG.A.jump
#print ATG.A.jump
#print axioms ATG.A.jump

#check ATG.A.jump_pos_iff
#print ATG.A.jump_pos_iff
#print axioms ATG.A.jump_pos_iff

#check ATG.A.jump_lower
#print ATG.A.jump_lower
#print axioms ATG.A.jump_lower

#check ATG.A.transfer_bits
#print ATG.A.transfer_bits
#print axioms ATG.A.transfer_bits

#check ATG.A.value_pencil
#print ATG.A.value_pencil
#print axioms ATG.A.value_pencil

#check ATG.A.price_gap
#print ATG.A.price_gap
#print axioms ATG.A.price_gap

#check ATG.A.simultaneous_perturbation
#print ATG.A.simultaneous_perturbation
#print axioms ATG.A.simultaneous_perturbation

#check ATG.A.HallUpTo
#print ATG.A.HallUpTo
#print axioms ATG.A.HallUpTo

#check ATG.A.matching
#print ATG.A.matching
#print axioms ATG.A.matching

#check ATG.A.Slot
#print ATG.A.Slot
#print axioms ATG.A.Slot

#check ATG.A.leftFactor
#print ATG.A.leftFactor
#print axioms ATG.A.leftFactor

#check ATG.A.rightFactor
#print ATG.A.rightFactor
#print axioms ATG.A.rightFactor

#check ATG.A.minorPoly
#print ATG.A.minorPoly
#print axioms ATG.A.minorPoly

#check ATG.A.eval_minorPoly
#print ATG.A.eval_minorPoly
#print axioms ATG.A.eval_minorPoly

#check ATG.A.selector
#print ATG.A.selector
#print axioms ATG.A.selector

#check ATG.A.selected_identity
#print ATG.A.selected_identity
#print axioms ATG.A.selected_identity

#check ATG.A.minorPoly_ne_zero
#print ATG.A.minorPoly_ne_zero
#print axioms ATG.A.minorPoly_ne_zero

#check ATG.A.sparse_realization
#print ATG.A.sparse_realization
#print axioms ATG.A.sparse_realization

#check ATG.A.Draws
#print ATG.A.Draws
#print axioms ATG.A.Draws

#check ATG.A.trapped
#print ATG.A.trapped
#print axioms ATG.A.trapped

#check ATG.A.card_trapped
#print ATG.A.card_trapped
#print axioms ATG.A.card_trapped

#check ATG.A.trapped_fraction
#print ATG.A.trapped_fraction
#print axioms ATG.A.trapped_fraction

#check ATG.A.obstructions
#print ATG.A.obstructions
#print axioms ATG.A.obstructions

#check ATG.A.card_obstructions
#print ATG.A.card_obstructions
#print axioms ATG.A.card_obstructions

#check ATG.A.support
#print ATG.A.support
#print axioms ATG.A.support

#check ATG.A.hall_of_avoid
#print ATG.A.hall_of_avoid
#print axioms ATG.A.hall_of_avoid

#check ATG.A.choose_estimate
#print ATG.A.choose_estimate
#print axioms ATG.A.choose_estimate

#check ATG.A.one_size_bound
#print ATG.A.one_size_bound
#print axioms ATG.A.one_size_bound

#check ATG.A.fraction_obstructions
#print ATG.A.fraction_obstructions
#print axioms ATG.A.fraction_obstructions

#check ATG.A.finite_half_sum
#print ATG.A.finite_half_sum
#print axioms ATG.A.finite_half_sum

#check ATG.A.sparse_support
#print ATG.A.sparse_support
#print axioms ATG.A.sparse_support

#check ATG.A.degree
#print ATG.A.degree
#print axioms ATG.A.degree

#check ATG.A.degree_bound
#print ATG.A.degree_bound
#print axioms ATG.A.degree_bound

#check ATG.A.uniform_value_pos
#print ATG.A.uniform_value_pos
#print axioms ATG.A.uniform_value_pos

#check ATG.A.rowSupport
#print ATG.A.rowSupport
#print axioms ATG.A.rowSupport

#check ATG.A.contribution
#print ATG.A.contribution
#print axioms ATG.A.contribution

#check ATG.A.contribution_image
#print ATG.A.contribution_image
#print axioms ATG.A.contribution_image

#check ATG.A.sum_contributions
#print ATG.A.sum_contributions
#print axioms ATG.A.sum_contributions

#check ATG.A.row_bound
#print ATG.A.row_bound
#print axioms ATG.A.row_bound

#check ATG.A.count_support
#print ATG.A.count_support
#print axioms ATG.A.count_support

#check ATG.A.holder_count
#print ATG.A.holder_count
#print axioms ATG.A.holder_count

#check ATG.A.sparse_price
#print ATG.A.sparse_price
#print axioms ATG.A.sparse_price

#check ATG.A.baseline
#print ATG.A.baseline
#print axioms ATG.A.baseline

#check ATG.A.bits_sparse_bound
#print ATG.A.bits_sparse_bound
#print axioms ATG.A.bits_sparse_bound

#check ATG.A.low_price_pair
#print ATG.A.low_price_pair
#print axioms ATG.A.low_price_pair

#check ATG.A.direction_transfer
#print ATG.A.direction_transfer
#print axioms ATG.A.direction_transfer

#check ATG.A.Word
#print ATG.A.Word
#print axioms ATG.A.Word

#check ATG.A.card_word
#print ATG.A.card_word
#print axioms ATG.A.card_word

#check ATG.A.word_cancel
#print ATG.A.word_cancel
#print axioms ATG.A.word_cancel

#check ATG.A.walsh
#print ATG.A.walsh
#print axioms ATG.A.walsh

#check ATG.A.walsh_comm
#print ATG.A.walsh_comm
#print axioms ATG.A.walsh_comm

#check ATG.A.walsh_transpose
#print ATG.A.walsh_transpose
#print axioms ATG.A.walsh_transpose

#check ATG.A.walsh_add
#print ATG.A.walsh_add
#print axioms ATG.A.walsh_add

#check ATG.A.walsh_shift
#print ATG.A.walsh_shift
#print axioms ATG.A.walsh_shift

#check ATG.A.walsh_sum
#print ATG.A.walsh_sum
#print axioms ATG.A.walsh_sum

#check ATG.A.walsh_square
#print ATG.A.walsh_square
#print axioms ATG.A.walsh_square

#check ATG.A.walsh_inverse
#print ATG.A.walsh_inverse
#print axioms ATG.A.walsh_inverse

#check ATG.A.twoBases
#print ATG.A.twoBases
#print axioms ATG.A.twoBases

#check ATG.A.twoBases_gram
#print ATG.A.twoBases_gram
#print axioms ATG.A.twoBases_gram

#check ATG.A.twoBases_cast
#print ATG.A.twoBases_cast
#print axioms ATG.A.twoBases_cast

#check ATG.A.fourLeg
#print ATG.A.fourLeg
#print axioms ATG.A.fourLeg

#check ATG.A.binaryCode
#print ATG.A.binaryCode
#print axioms ATG.A.binaryCode

#check ATG.A.binaryCode_mem
#print ATG.A.binaryCode_mem
#print axioms ATG.A.binaryCode_mem

#check ATG.A.transform_fourLeg
#print ATG.A.transform_fourLeg
#print axioms ATG.A.transform_fourLeg

#check ATG.A.walsh_rank
#print ATG.A.walsh_rank
#print axioms ATG.A.walsh_rank

#check ATG.A.leftCut
#print ATG.A.leftCut
#print axioms ATG.A.leftCut

#check ATG.A.leftCut_rank
#print ATG.A.leftCut_rank
#print axioms ATG.A.leftCut_rank

#check ATG.A.singleton_symmetries
#print ATG.A.singleton_symmetries
#print axioms ATG.A.singleton_symmetries

#check ATG.A.verticalCut
#print ATG.A.verticalCut
#print axioms ATG.A.verticalCut

#check ATG.A.verticalCut_rank
#print ATG.A.verticalCut_rank
#print axioms ATG.A.verticalCut_rank

#check ATG.A.crossCut
#print ATG.A.crossCut
#print axioms ATG.A.crossCut

#check ATG.A.crossCut_diagonal
#print ATG.A.crossCut_diagonal
#print axioms ATG.A.crossCut_diagonal

#check ATG.A.crossCut_rank
#print ATG.A.crossCut_rank
#print axioms ATG.A.crossCut_rank

#check ATG.A.singleCut
#print ATG.A.singleCut
#print axioms ATG.A.singleCut

#check ATG.A.singleCut_rank
#print ATG.A.singleCut_rank
#print axioms ATG.A.singleCut_rank

#check ATG.A.otherCrossCut
#print ATG.A.otherCrossCut
#print axioms ATG.A.otherCrossCut

#check ATG.A.otherCrossCut_rank
#print ATG.A.otherCrossCut_rank
#print axioms ATG.A.otherCrossCut_rank

#check ATG.A.listTensor
#print ATG.A.listTensor
#print axioms ATG.A.listTensor

#check ATG.A.contract_lists
#print ATG.A.contract_lists
#print axioms ATG.A.contract_lists

#check ATG.A.fourSum
#print ATG.A.fourSum
#print axioms ATG.A.fourSum

#check ATG.A.diagonalPart
#print ATG.A.diagonalPart
#print axioms ATG.A.diagonalPart

#check ATG.A.diagonalPart_eq
#print ATG.A.diagonalPart_eq
#print axioms ATG.A.diagonalPart_eq

#check ATG.A.split_gram
#print ATG.A.split_gram
#print axioms ATG.A.split_gram

#check ATG.A.contract_twoBases
#print ATG.A.contract_twoBases
#print axioms ATG.A.contract_twoBases

#check ATG.A.width
#print ATG.A.width
#print axioms ATG.A.width

#check ATG.A.width_bounds
#print ATG.A.width_bounds
#print axioms ATG.A.width_bounds

#check ATG.A.ratio
#print ATG.A.ratio
#print axioms ATG.A.ratio

#check ATG.A.excess
#print ATG.A.excess
#print axioms ATG.A.excess

#check ATG.A.ratio_bounds
#print ATG.A.ratio_bounds
#print axioms ATG.A.ratio_bounds

#check ATG.A.rectangle_scalar
#print ATG.A.rectangle_scalar
#print axioms ATG.A.rectangle_scalar

#check ATG.A.TripleDiagonal
#print ATG.A.TripleDiagonal
#print axioms ATG.A.TripleDiagonal

#check ATG.A.diagonal_image
#print ATG.A.diagonal_image
#print axioms ATG.A.diagonal_image

#check ATG.A.list_price_bound
#print ATG.A.list_price_bound
#print axioms ATG.A.list_price_bound

#check ATG.A.twoBases_upper
#print ATG.A.twoBases_upper
#print axioms ATG.A.twoBases_upper

#check ATG.A.width_interval
#print ATG.A.width_interval
#print axioms ATG.A.width_interval

#check ATG.A.ratio64_le
#print ATG.A.ratio64_le
#print axioms ATG.A.ratio64_le

#check ATG.A.log_ratio64
#print ATG.A.log_ratio64
#print axioms ATG.A.log_ratio64

#check ATG.A.excess64_bound
#print ATG.A.excess64_bound
#print axioms ATG.A.excess64_bound

#check ATG.A.Four
#print ATG.A.Four
#print axioms ATG.A.Four

#check ATG.A.RectangleValue
#print ATG.A.RectangleValue
#print axioms ATG.A.RectangleValue

#check ATG.A.RectangleRules
#print ATG.A.RectangleRules
#print axioms ATG.A.RectangleRules

#check ATG.A.PairingBound
#print ATG.A.PairingBound
#print axioms ATG.A.PairingBound

#check ATG.A.twoBases_positive
#print ATG.A.twoBases_positive
#print axioms ATG.A.twoBases_positive

#check ATG.A.gram_estimate
#print ATG.A.gram_estimate
#print axioms ATG.A.gram_estimate

#check ATG.A.twoBases_comparison
#print ATG.A.twoBases_comparison
#print axioms ATG.A.twoBases_comparison

#check ATG.A.twoBases64_comparison
#print ATG.A.twoBases64_comparison
#print axioms ATG.A.twoBases64_comparison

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

#check ATG.B.Adj
#print ATG.B.Adj
#print axioms ATG.B.Adj

#check ATG.B.CompleteComponents
#print ATG.B.CompleteComponents
#print axioms ATG.B.CompleteComponents

#check ATG.B.Corner
#print ATG.B.Corner
#print axioms ATG.B.Corner

#check ATG.B.Corner.distinct
#print ATG.B.Corner.distinct
#print axioms ATG.B.Corner.distinct

#check ATG.B.Corner.not_complete
#print ATG.B.Corner.not_complete
#print axioms ATG.B.Corner.not_complete

#check ATG.B.complete_of_rectangles
#print ATG.B.complete_of_rectangles
#print axioms ATG.B.complete_of_rectangles

#check ATG.B.not_complete_iff_corner
#print ATG.B.not_complete_iff_corner
#print axioms ATG.B.not_complete_iff_corner

#check ATG.B.Edge
#print ATG.B.Edge
#print axioms ATG.B.Edge

#check ATG.B.row
#print ATG.B.row
#print axioms ATG.B.row

#check ATG.B.col
#print ATG.B.col
#print axioms ATG.B.col

#check ATG.B.accepted
#print ATG.B.accepted
#print axioms ATG.B.accepted

#check ATG.B.Valid
#print ATG.B.Valid
#print axioms ATG.B.Valid

#check ATG.B.gate
#print ATG.B.gate
#print axioms ATG.B.gate

#check ATG.B.peak
#print ATG.B.peak
#print axioms ATG.B.peak

#check ATG.B.peak_valid
#print ATG.B.peak_valid
#print axioms ATG.B.peak_valid

#check ATG.B.peak_lt_one
#print ATG.B.peak_lt_one
#print axioms ATG.B.peak_lt_one

#check ATG.B.gate_le
#print ATG.B.gate_le
#print axioms ATG.B.gate_le

#check ATG.B.gate_valid
#print ATG.B.gate_valid
#print axioms ATG.B.gate_valid

#check ATG.B.scaled_valid
#print ATG.B.scaled_valid
#print axioms ATG.B.scaled_valid

#check ATG.B.Corner.mid
#print ATG.B.Corner.mid
#print axioms ATG.B.Corner.mid

#check ATG.B.Corner.armL
#print ATG.B.Corner.armL
#print axioms ATG.B.Corner.armL

#check ATG.B.Corner.armR
#print ATG.B.Corner.armR
#print axioms ATG.B.Corner.armR

#check ATG.B.Corner.target
#print ATG.B.Corner.target
#print axioms ATG.B.Corner.target

#check ATG.B.Corner.target_values
#print ATG.B.Corner.target_values
#print axioms ATG.B.Corner.target_values

#check ATG.B.Corner.target_mem
#print ATG.B.Corner.target_mem
#print axioms ATG.B.Corner.target_mem

#check ATG.B.Corner.sum_target
#print ATG.B.Corner.sum_target
#print axioms ATG.B.Corner.sum_target

#check ATG.B.Corner.leftGate
#print ATG.B.Corner.leftGate
#print axioms ATG.B.Corner.leftGate

#check ATG.B.Corner.rightGate
#print ATG.B.Corner.rightGate
#print axioms ATG.B.Corner.rightGate

#check ATG.B.Corner.leftPeak
#print ATG.B.Corner.leftPeak
#print axioms ATG.B.Corner.leftPeak

#check ATG.B.Corner.rightPeak
#print ATG.B.Corner.rightPeak
#print axioms ATG.B.Corner.rightPeak

#check ATG.B.Corner.base
#print ATG.B.Corner.base
#print axioms ATG.B.Corner.base

#check ATG.B.Corner.base_pos
#print ATG.B.Corner.base_pos
#print axioms ATG.B.Corner.base_pos

#check ATG.B.Corner.gate_values
#print ATG.B.Corner.gate_values
#print axioms ATG.B.Corner.gate_values

#check ATG.B.Corner.off_path
#print ATG.B.Corner.off_path
#print axioms ATG.B.Corner.off_path

#check ATG.B.Corner.filter_base
#print ATG.B.Corner.filter_base
#print axioms ATG.B.Corner.filter_base

#check ATG.B.Corner.best
#print ATG.B.Corner.best
#print axioms ATG.B.Corner.best

#check ATG.B.Corner.attainable
#print ATG.B.Corner.attainable
#print axioms ATG.B.Corner.attainable

#check ATG.B.Corner.base_attainable
#print ATG.B.Corner.base_attainable
#print axioms ATG.B.Corner.base_attainable

#check ATG.B.Corner.peak_pos
#print ATG.B.Corner.peak_pos
#print axioms ATG.B.Corner.peak_pos

#check ATG.B.Corner.best_attainable
#print ATG.B.Corner.best_attainable
#print axioms ATG.B.Corner.best_attainable

#check ATG.B.Corner.fourth_product
#print ATG.B.Corner.fourth_product
#print axioms ATG.B.Corner.fourth_product

#check ATG.B.Corner.best_bound
#print ATG.B.Corner.best_bound
#print axioms ATG.B.Corner.best_bound

#check ATG.B.Corner.strict_gain
#print ATG.B.Corner.strict_gain
#print axioms ATG.B.Corner.strict_gain

#check ATG.B.Corner.sharp
#print ATG.B.Corner.sharp
#print axioms ATG.B.Corner.sharp

#check ATG.B.Corner.attainable_mass
#print ATG.B.Corner.attainable_mass
#print axioms ATG.B.Corner.attainable_mass

#check ATG.B.Corner.transfer
#print ATG.B.Corner.transfer
#print axioms ATG.B.Corner.transfer

#check ATG.B.Corner.positive_gap
#print ATG.B.Corner.positive_gap
#print axioms ATG.B.Corner.positive_gap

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

#check ATG.B.loss
#print ATG.B.loss
#print axioms ATG.B.loss

#check ATG.B.loss_zero
#print ATG.B.loss_zero
#print axioms ATG.B.loss_zero

#check ATG.B.prime_batch
#print ATG.B.prime_batch
#print axioms ATG.B.prime_batch

#check ATG.B.large_prime_excess
#print ATG.B.large_prime_excess
#print axioms ATG.B.large_prime_excess

#check ATG.B.positive_path_powers
#print ATG.B.positive_path_powers
#print axioms ATG.B.positive_path_powers

#check ATG.Projective.rank_add_bound
#print ATG.Projective.rank_add_bound
#print axioms ATG.Projective.rank_add_bound

#check ATG.Projective.rank_sum_bound
#print ATG.Projective.rank_sum_bound
#print axioms ATG.Projective.rank_sum_bound

#check ATG.Projective.rank_blocks
#print ATG.Projective.rank_blocks
#print axioms ATG.Projective.rank_blocks

#check ATG.Projective.image
#print ATG.Projective.image
#print axioms ATG.Projective.image

#check ATG.Projective.probe
#print ATG.Projective.probe
#print axioms ATG.Projective.probe

#check ATG.Projective.probe_diagonal
#print ATG.Projective.probe_diagonal
#print axioms ATG.Projective.probe_diagonal

#check ATG.Projective.liftLabel
#print ATG.Projective.liftLabel
#print axioms ATG.Projective.liftLabel

#check ATG.Projective.probe_image
#print ATG.Projective.probe_image
#print axioms ATG.Projective.probe_image

#check ATG.Projective.rank_probe_image
#print ATG.Projective.rank_probe_image
#print axioms ATG.Projective.rank_probe_image

#check ATG.Projective.test_bound
#print ATG.Projective.test_bound
#print axioms ATG.Projective.test_bound

#check ATG.Projective.exact_test_bound
#print ATG.Projective.exact_test_bound
#print axioms ATG.Projective.exact_test_bound

#check ATG.Projective.scalar
#print ATG.Projective.scalar
#print axioms ATG.Projective.scalar

#check ATG.Projective.survives
#print ATG.Projective.survives
#print axioms ATG.Projective.survives

#check ATG.Projective.rank_scalar
#print ATG.Projective.rank_scalar
#print axioms ATG.Projective.rank_scalar

#check ATG.Projective.rowTest
#print ATG.Projective.rowTest
#print axioms ATG.Projective.rowTest

#check ATG.Projective.colTest
#print ATG.Projective.colTest
#print axioms ATG.Projective.colTest

#check ATG.Projective.cutRank
#print ATG.Projective.cutRank
#print axioms ATG.Projective.cutRank

#check ATG.Projective.rank_contract_le
#print ATG.Projective.rank_contract_le
#print axioms ATG.Projective.rank_contract_le

#check ATG.Projective.count_bound
#print ATG.Projective.count_bound
#print axioms ATG.Projective.count_bound

#check ATG.Projective.cutRank_zero
#print ATG.Projective.cutRank_zero
#print axioms ATG.Projective.cutRank_zero

#check ATG.Projective.positive_rank
#print ATG.Projective.positive_rank
#print axioms ATG.Projective.positive_rank

#check ATG.Projective.max_slice
#print ATG.Projective.max_slice
#print axioms ATG.Projective.max_slice

#check ATG.Projective.slice
#print ATG.Projective.slice
#print axioms ATG.Projective.slice

#check ATG.Projective.rank_slice
#print ATG.Projective.rank_slice
#print axioms ATG.Projective.rank_slice

#check ATG.Projective.sliceError
#print ATG.Projective.sliceError
#print axioms ATG.Projective.sliceError

#check ATG.Projective.Returns
#print ATG.Projective.Returns
#print axioms ATG.Projective.Returns

#check ATG.Projective.slice_bound
#print ATG.Projective.slice_bound
#print axioms ATG.Projective.slice_bound

#check ATG.Projective.cancel_slice
#print ATG.Projective.cancel_slice
#print axioms ATG.Projective.cancel_slice

#check ATG.Projective.Plane
#print ATG.Projective.Plane
#print axioms ATG.Projective.Plane

#check ATG.Projective.Word
#print ATG.Projective.Word
#print axioms ATG.Projective.Word

#check ATG.Projective.Label
#print ATG.Projective.Label
#print axioms ATG.Projective.Label

#check ATG.Projective.Space
#print ATG.Projective.Space
#print axioms ATG.Projective.Space

#check ATG.Projective.Configuration
#print ATG.Projective.Configuration
#print axioms ATG.Projective.Configuration

#check ATG.Projective.Equivalent
#print ATG.Projective.Equivalent
#print axioms ATG.Projective.Equivalent

#check ATG.Projective.perp
#print ATG.Projective.perp
#print axioms ATG.Projective.perp

#check ATG.Projective.perp_self
#print ATG.Projective.perp_self
#print axioms ATG.Projective.perp_self

#check ATG.Projective.perp_zero
#print ATG.Projective.perp_zero
#print axioms ATG.Projective.perp_zero

#check ATG.Projective.exists_outside
#print ATG.Projective.exists_outside
#print axioms ATG.Projective.exists_outside

#check ATG.Projective.tensor
#print ATG.Projective.tensor
#print axioms ATG.Projective.tensor

#check ATG.Projective.grid
#print ATG.Projective.grid
#print axioms ATG.Projective.grid

#check ATG.Projective.copies
#print ATG.Projective.copies
#print axioms ATG.Projective.copies

#check ATG.Projective.tensor_pair
#print ATG.Projective.tensor_pair
#print axioms ATG.Projective.tensor_pair

#check ATG.Projective.tensor_survives
#print ATG.Projective.tensor_survives
#print axioms ATG.Projective.tensor_survives

#check ATG.Projective.count_copies
#print ATG.Projective.count_copies
#print axioms ATG.Projective.count_copies

#check ATG.Projective.count_digit
#print ATG.Projective.count_digit
#print axioms ATG.Projective.count_digit

#check ATG.Projective.count_digit_miss
#print ATG.Projective.count_digit_miss
#print axioms ATG.Projective.count_digit_miss

#check ATG.Projective.budget
#print ATG.Projective.budget
#print axioms ATG.Projective.budget

#check ATG.Projective.count_assigned
#print ATG.Projective.count_assigned
#print axioms ATG.Projective.count_assigned

#check ATG.Projective.residual
#print ATG.Projective.residual
#print axioms ATG.Projective.residual

#check ATG.Projective.assignment_bound
#print ATG.Projective.assignment_bound
#print axioms ATG.Projective.assignment_bound

#check ATG.Projective.common_bound
#print ATG.Projective.common_bound
#print axioms ATG.Projective.common_bound

#check ATG.Projective.mapped
#print ATG.Projective.mapped
#print axioms ATG.Projective.mapped

#check ATG.Projective.projective_bound
#print ATG.Projective.projective_bound
#print axioms ATG.Projective.projective_bound

#check ATG.Projective.two_bound
#print ATG.Projective.two_bound
#print axioms ATG.Projective.two_bound

#check ATG.Projective.five_cost
#print ATG.Projective.five_cost
#print axioms ATG.Projective.five_cost

#check ATG.Projective.five_bound
#print ATG.Projective.five_bound
#print axioms ATG.Projective.five_bound

#check ATG.Projective.five_residual
#print ATG.Projective.five_residual
#print axioms ATG.Projective.five_residual

#check ATG.Projective.five_impossible
#print ATG.Projective.five_impossible
#print axioms ATG.Projective.five_impossible

#check ATG.Projective.five_partial
#print ATG.Projective.five_partial
#print axioms ATG.Projective.five_partial

#check ATG.Projective.assignment_slice
#print ATG.Projective.assignment_slice
#print axioms ATG.Projective.assignment_slice

#check ATG.Projective.assignment_return
#print ATG.Projective.assignment_return
#print axioms ATG.Projective.assignment_return

#check ATG.Projective.common_return
#print ATG.Projective.common_return
#print axioms ATG.Projective.common_return

#check ATG.Projective.projective_slice
#print ATG.Projective.projective_slice
#print axioms ATG.Projective.projective_slice

#check ATG.Projective.projective_return
#print ATG.Projective.projective_return
#print axioms ATG.Projective.projective_return

#check ATG.Projective.two_slice
#print ATG.Projective.two_slice
#print axioms ATG.Projective.two_slice

#check ATG.Projective.five_return
#print ATG.Projective.five_return
#print axioms ATG.Projective.five_return

#check ATG.Projective.five_slice
#print ATG.Projective.five_slice
#print axioms ATG.Projective.five_slice

#check ATG.Projective.five_no_return
#print ATG.Projective.five_no_return
#print axioms ATG.Projective.five_no_return

#check ATG.Projective.live
#print ATG.Projective.live
#print axioms ATG.Projective.live

#check ATG.Projective.live_positive
#print ATG.Projective.live_positive
#print axioms ATG.Projective.live_positive

#check ATG.Projective.singular_annihilator
#print ATG.Projective.singular_annihilator
#print axioms ATG.Projective.singular_annihilator

#check ATG.Projective.choose_digit
#print ATG.Projective.choose_digit
#print axioms ATG.Projective.choose_digit

#check ATG.Projective.linearGrid
#print ATG.Projective.linearGrid
#print axioms ATG.Projective.linearGrid

#check ATG.Projective.singular_ratio
#print ATG.Projective.singular_ratio
#print axioms ATG.Projective.singular_ratio

#check ATG.Projective.singular_product
#print ATG.Projective.singular_product
#print axioms ATG.Projective.singular_product

#check ATG.Projective.singular_counts
#print ATG.Projective.singular_counts
#print axioms ATG.Projective.singular_counts

#check ATG.Projective.singular_exact
#print ATG.Projective.singular_exact
#print axioms ATG.Projective.singular_exact

#check ATG.Projective.five_linear_impossible
#print ATG.Projective.five_linear_impossible
#print axioms ATG.Projective.five_linear_impossible

#check ATG.Projective.singular_return
#print ATG.Projective.singular_return
#print axioms ATG.Projective.singular_return

#check ATG.Projective.five_linear_no_return
#print ATG.Projective.five_linear_no_return
#print axioms ATG.Projective.five_linear_no_return

#check ATG.Projective.five_numbers
#print ATG.Projective.five_numbers
#print axioms ATG.Projective.five_numbers

#check ATG.Projective.Moves
#print ATG.Projective.Moves
#print axioms ATG.Projective.Moves

#check ATG.Projective.Moves.compose
#print ATG.Projective.Moves.compose
#print axioms ATG.Projective.Moves.compose

#check ATG.Projective.Moves.map
#print ATG.Projective.Moves.map
#print axioms ATG.Projective.Moves.map

#check ATG.Projective.Moves.parallel
#print ATG.Projective.Moves.parallel
#print axioms ATG.Projective.Moves.parallel

#check ATG.Projective.moves_relabel
#print ATG.Projective.moves_relabel
#print axioms ATG.Projective.moves_relabel

#check ATG.Projective.moves_same
#print ATG.Projective.moves_same
#print axioms ATG.Projective.moves_same

#check ATG.Projective.Moves.split
#print ATG.Projective.Moves.split
#print axioms ATG.Projective.Moves.split

#check ATG.Projective.census
#print ATG.Projective.census
#print axioms ATG.Projective.census

#check ATG.Projective.census_sum
#print ATG.Projective.census_sum
#print axioms ATG.Projective.census_sum

#check ATG.Projective.moves_census
#print ATG.Projective.moves_census
#print axioms ATG.Projective.moves_census

#check ATG.Projective.Realizes
#print ATG.Projective.Realizes
#print axioms ATG.Projective.Realizes

#check ATG.Projective.Realizes.of_moves
#print ATG.Projective.Realizes.of_moves
#print axioms ATG.Projective.Realizes.of_moves

#check ATG.Projective.Realizes.on_labels
#print ATG.Projective.Realizes.on_labels
#print axioms ATG.Projective.Realizes.on_labels

#check ATG.Projective.Realizes.compose
#print ATG.Projective.Realizes.compose
#print axioms ATG.Projective.Realizes.compose

#check ATG.Projective.Realizes.parallel
#print ATG.Projective.Realizes.parallel
#print axioms ATG.Projective.Realizes.parallel

#check ATG.Projective.realizes_empty
#print ATG.Projective.realizes_empty
#print axioms ATG.Projective.realizes_empty

#check ATG.Projective.bracket
#print ATG.Projective.bracket
#print axioms ATG.Projective.bracket

#check ATG.Projective.bracket_swap
#print ATG.Projective.bracket_swap
#print axioms ATG.Projective.bracket_swap

#check ATG.Projective.bracket_ne
#print ATG.Projective.bracket_ne
#print axioms ATG.Projective.bracket_ne

#check ATG.Projective.config_bracket
#print ATG.Projective.config_bracket
#print axioms ATG.Projective.config_bracket

#check ATG.Projective.resolve_pair
#print ATG.Projective.resolve_pair
#print axioms ATG.Projective.resolve_pair

#check ATG.Projective.quad
#print ATG.Projective.quad
#print axioms ATG.Projective.quad

#check ATG.Projective.resolve_triple
#print ATG.Projective.resolve_triple
#print axioms ATG.Projective.resolve_triple

#check ATG.Projective.moves_pair
#print ATG.Projective.moves_pair
#print axioms ATG.Projective.moves_pair

#check ATG.Projective.interpolate_row
#print ATG.Projective.interpolate_row
#print axioms ATG.Projective.interpolate_row

#check ATG.Projective.moves_triple
#print ATG.Projective.moves_triple
#print axioms ATG.Projective.moves_triple

#check ATG.Projective.realizes_keep
#print ATG.Projective.realizes_keep
#print axioms ATG.Projective.realizes_keep

#check ATG.Projective.Letter
#print ATG.Projective.Letter
#print axioms ATG.Projective.Letter

#check ATG.Projective.Triple
#print ATG.Projective.Triple
#print axioms ATG.Projective.Triple

#check ATG.Projective.direction
#print ATG.Projective.direction
#print axioms ATG.Projective.direction

#check ATG.Projective.line
#print ATG.Projective.line
#print axioms ATG.Projective.line

#check ATG.Projective.lineMap
#print ATG.Projective.lineMap
#print axioms ATG.Projective.lineMap

#check ATG.Projective.direction_line
#print ATG.Projective.direction_line
#print axioms ATG.Projective.direction_line

#check ATG.Projective.Op
#print ATG.Projective.Op
#print axioms ATG.Projective.Op

#check ATG.Projective.Op.good
#print ATG.Projective.Op.good
#print axioms ATG.Projective.Op.good

#check ATG.Projective.Step
#print ATG.Projective.Step
#print axioms ATG.Projective.Step

#check ATG.Projective.hit
#print ATG.Projective.hit
#print axioms ATG.Projective.hit

#check ATG.Projective.Step.used
#print ATG.Projective.Step.used
#print axioms ATG.Projective.Step.used

#check ATG.Projective.Step.made
#print ATG.Projective.Step.made
#print axioms ATG.Projective.Step.made

#check ATG.Projective.Six
#print ATG.Projective.Six
#print axioms ATG.Projective.Six

#check ATG.Projective.step_realizes
#print ATG.Projective.step_realizes
#print axioms ATG.Projective.step_realizes

#check ATG.Projective.tally
#print ATG.Projective.tally
#print axioms ATG.Projective.tally

#check ATG.Projective.tally_realizes
#print ATG.Projective.tally_realizes
#print axioms ATG.Projective.tally_realizes

#check ATG.Projective.stageOK
#print ATG.Projective.stageOK
#print axioms ATG.Projective.stageOK

#check ATG.Projective.stageDec
#print ATG.Projective.stageDec
#print axioms ATG.Projective.stageDec

#check ATG.Projective.stage_realizes
#print ATG.Projective.stage_realizes
#print axioms ATG.Projective.stage_realizes

#check ATG.Projective.firstSet
#print ATG.Projective.firstSet
#print axioms ATG.Projective.firstSet

#check ATG.Projective.secondSet
#print ATG.Projective.secondSet
#print axioms ATG.Projective.secondSet

#check ATG.Projective.outputSet
#print ATG.Projective.outputSet
#print axioms ATG.Projective.outputSet

#check ATG.Projective.cube
#print ATG.Projective.cube
#print axioms ATG.Projective.cube

#check ATG.Projective.start
#print ATG.Projective.start
#print axioms ATG.Projective.start

#check ATG.Projective.finish
#print ATG.Projective.finish
#print axioms ATG.Projective.finish

#check ATG.Projective.cell
#print ATG.Projective.cell
#print axioms ATG.Projective.cell

#check ATG.Projective.firstTable
#print ATG.Projective.firstTable
#print axioms ATG.Projective.firstTable

#check ATG.Projective.secondTable
#print ATG.Projective.secondTable
#print axioms ATG.Projective.secondTable

#check ATG.Projective.oneSteps
#print ATG.Projective.oneSteps
#print axioms ATG.Projective.oneSteps

#check ATG.Projective.twoSteps
#print ATG.Projective.twoSteps
#print axioms ATG.Projective.twoSteps

#check ATG.Projective.threeSteps
#print ATG.Projective.threeSteps
#print axioms ATG.Projective.threeSteps

#check ATG.Projective.one_ok
#print ATG.Projective.one_ok
#print axioms ATG.Projective.one_ok

#check ATG.Projective.two_ok
#print ATG.Projective.two_ok
#print axioms ATG.Projective.two_ok

#check ATG.Projective.three_ok
#print ATG.Projective.three_ok
#print axioms ATG.Projective.three_ok

#check ATG.Projective.three_stages
#print ATG.Projective.three_stages
#print axioms ATG.Projective.three_stages

#check ATG.Projective.volume
#print ATG.Projective.volume
#print axioms ATG.Projective.volume

#check ATG.Projective.volume_table
#print ATG.Projective.volume_table
#print axioms ATG.Projective.volume_table

#check ATG.Projective.stage_axes
#print ATG.Projective.stage_axes
#print axioms ATG.Projective.stage_axes

#check ATG.Projective.stage_counts
#print ATG.Projective.stage_counts
#print axioms ATG.Projective.stage_counts

#check ATG.Projective.readable
#print ATG.Projective.readable
#print axioms ATG.Projective.readable

#check ATG.Projective.stage_readable
#print ATG.Projective.stage_readable
#print axioms ATG.Projective.stage_readable

#check ATG.Projective.srcLetter
#print ATG.Projective.srcLetter
#print axioms ATG.Projective.srcLetter

#check ATG.Projective.tgtLetter
#print ATG.Projective.tgtLetter
#print axioms ATG.Projective.tgtLetter

#check ATG.Projective.spelling
#print ATG.Projective.spelling
#print axioms ATG.Projective.spelling

#check ATG.Projective.tripleEquiv
#print ATG.Projective.tripleEquiv
#print axioms ATG.Projective.tripleEquiv

#check ATG.Projective.occurs
#print ATG.Projective.occurs
#print axioms ATG.Projective.occurs

#check ATG.Projective.spelling_census
#print ATG.Projective.spelling_census
#print axioms ATG.Projective.spelling_census

#check ATG.Projective.source_census
#print ATG.Projective.source_census
#print axioms ATG.Projective.source_census

#check ATG.Projective.target_census
#print ATG.Projective.target_census
#print axioms ATG.Projective.target_census

#check ATG.Projective.direction_grid
#print ATG.Projective.direction_grid
#print axioms ATG.Projective.direction_grid

#check ATG.Projective.six_moves
#print ATG.Projective.six_moves
#print axioms ATG.Projective.six_moves

#check ATG.Projective.grid_scale
#print ATG.Projective.grid_scale
#print axioms ATG.Projective.grid_scale

#check ATG.Projective.six_exact
#print ATG.Projective.six_exact
#print axioms ATG.Projective.six_exact

#check ATG.Projective.coordinates
#print ATG.Projective.coordinates
#print axioms ATG.Projective.coordinates

#check ATG.Projective.frame
#print ATG.Projective.frame
#print axioms ATG.Projective.frame

#check ATG.Projective.frame_zero
#print ATG.Projective.frame_zero
#print axioms ATG.Projective.frame_zero

#check ATG.Projective.frame_one
#print ATG.Projective.frame_one
#print axioms ATG.Projective.frame_one

#check ATG.Projective.frame_ne
#print ATG.Projective.frame_ne
#print axioms ATG.Projective.frame_ne

#check ATG.Projective.stretch
#print ATG.Projective.stretch
#print axioms ATG.Projective.stretch

#check ATG.Projective.last
#print ATG.Projective.last
#print axioms ATG.Projective.last

#check ATG.Projective.last_ge
#print ATG.Projective.last_ge
#print axioms ATG.Projective.last_ge

#check ATG.Projective.align
#print ATG.Projective.align
#print axioms ATG.Projective.align

#check ATG.Projective.align_coord
#print ATG.Projective.align_coord
#print axioms ATG.Projective.align_coord

#check ATG.Projective.align_zero
#print ATG.Projective.align_zero
#print axioms ATG.Projective.align_zero

#check ATG.Projective.align_one
#print ATG.Projective.align_one
#print axioms ATG.Projective.align_one

#check ATG.Projective.align_two
#print ATG.Projective.align_two
#print axioms ATG.Projective.align_two

#check ATG.Projective.fourthMap
#print ATG.Projective.fourthMap
#print axioms ATG.Projective.fourthMap

#check ATG.Projective.align_three
#print ATG.Projective.align_three
#print axioms ATG.Projective.align_three

#check ATG.Projective.align_outside
#print ATG.Projective.align_outside
#print axioms ATG.Projective.align_outside

#check ATG.Projective.fourth_distinct
#print ATG.Projective.fourth_distinct
#print axioms ATG.Projective.fourth_distinct

#check ATG.Projective.alphabet
#print ATG.Projective.alphabet
#print axioms ATG.Projective.alphabet

#check ATG.Projective.alphabet_six
#print ATG.Projective.alphabet_six
#print axioms ATG.Projective.alphabet_six

#check ATG.Projective.three_exact
#print ATG.Projective.three_exact
#print axioms ATG.Projective.three_exact

#check ATG.Projective.count_grid
#print ATG.Projective.count_grid
#print axioms ATG.Projective.count_grid

#check ATG.Projective.one_strict
#print ATG.Projective.one_strict
#print axioms ATG.Projective.one_strict

#check ATG.Projective.one_impossible
#print ATG.Projective.one_impossible
#print axioms ATG.Projective.one_impossible

#check ATG.Projective.three_words
#print ATG.Projective.three_words
#print axioms ATG.Projective.three_words
