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
import all ATG.A.Local
import all ATG.A.Power
import all ATG.A.Benchmark
import all ATG.A.Quantum
import all ATG.A.Four
import all ATG.A.Code
import all ATG.A.Plane
import all ATG.A.Gain
import all ATG.A.Separation
import all ATG.A.Bridge
import all ATG.Types.Entropy
import all ATG.Types.Selection
import all ATG.B.Components
import all ATG.B.Filters
import all ATG.B.Golden
import all ATG.B.Optimizer
import all ATG.B.Cycle
import all ATG.B.PrimeSelection
import all ATG.B.Blocks
import all ATG.B.Ternary
import all ATG.B.Value
import all ATG.B.Antichain
import all ATG.B.Consequences
import all ATG.B.Mixed
import all ATG.D.RankTest
import all ATG.D.Catalyst
import all ATG.D.Bilinear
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
import all ATG.E.FourLines
import all ATG.E.Eight
import all ATG.E.Gain
import all ATG.E.LineRank
import all ATG.E.LineValue
import all ATG.E.FourWords
import all ATG.E.Boundary
import all ATG.E.Patterns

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

#check ATG.A.LocalRules
#print ATG.A.LocalRules
#print axioms ATG.A.LocalRules

#check ATG.A.zero_price
#print ATG.A.zero_price
#print axioms ATG.A.zero_price

#check ATG.A.wire_bits
#print ATG.A.wire_bits
#print axioms ATG.A.wire_bits

#check ATG.A.price_relabel
#print ATG.A.price_relabel
#print axioms ATG.A.price_relabel

#check ATG.A.triple_diagonal
#print ATG.A.triple_diagonal
#print axioms ATG.A.triple_diagonal

#check ATG.A.grouped
#print ATG.A.grouped
#print axioms ATG.A.grouped

#check ATG.A.Multiplicative
#print ATG.A.Multiplicative
#print axioms ATG.A.Multiplicative

#check ATG.A.exact_support
#print ATG.A.exact_support
#print axioms ATG.A.exact_support

#check ATG.A.coordinates
#print ATG.A.coordinates
#print axioms ATG.A.coordinates

#check ATG.A.power_value
#print ATG.A.power_value
#print axioms ATG.A.power_value

#check ATG.A.rationalPower
#print ATG.A.rationalPower
#print axioms ATG.A.rationalPower

#check ATG.A.list_power
#print ATG.A.list_power
#print axioms ATG.A.list_power

#check ATG.A.power_direction
#print ATG.A.power_direction
#print axioms ATG.A.power_direction

#check ATG.A.power_sizes
#print ATG.A.power_sizes
#print axioms ATG.A.power_sizes

#check ATG.A.copied
#print ATG.A.copied
#print axioms ATG.A.copied

#check ATG.A.CopyLaw
#print ATG.A.CopyLaw
#print axioms ATG.A.CopyLaw

#check ATG.A.cyclicColumns
#print ATG.A.cyclicColumns
#print axioms ATG.A.cyclicColumns

#check ATG.A.window
#print ATG.A.window
#print axioms ATG.A.window

#check ATG.A.cyclic_value
#print ATG.A.cyclic_value
#print axioms ATG.A.cyclic_value

#check ATG.A.cyclic_diagonal
#print ATG.A.cyclic_diagonal
#print axioms ATG.A.cyclic_diagonal

#check ATG.A.benchmark_arithmetic
#print ATG.A.benchmark_arithmetic
#print axioms ATG.A.benchmark_arithmetic

#check ATG.A.uniform_benchmark
#print ATG.A.uniform_benchmark
#print axioms ATG.A.uniform_benchmark

#check ATG.A.DimensionBound
#print ATG.A.DimensionBound
#print axioms ATG.A.DimensionBound

#check ATG.A.uniform_quantum
#print ATG.A.uniform_quantum
#print axioms ATG.A.uniform_quantum

#check ATG.A.uniform_variation
#print ATG.A.uniform_variation
#print axioms ATG.A.uniform_variation

#check ATG.A.Mixed
#print ATG.A.Mixed
#print axioms ATG.A.Mixed

#check ATG.A.QuantumData
#print ATG.A.QuantumData
#print axioms ATG.A.QuantumData

#check ATG.A.mixed_wire
#print ATG.A.mixed_wire
#print axioms ATG.A.mixed_wire

#check ATG.A.quantum_local
#print ATG.A.quantum_local
#print axioms ATG.A.quantum_local

#check ATG.A.quantum_benchmark
#print ATG.A.quantum_benchmark
#print axioms ATG.A.quantum_benchmark

#check ATG.A.fourBlocks
#print ATG.A.fourBlocks
#print axioms ATG.A.fourBlocks

#check ATG.A.fourImage
#print ATG.A.fourImage
#print axioms ATG.A.fourImage

#check ATG.A.signedFold
#print ATG.A.signedFold
#print axioms ATG.A.signedFold

#check ATG.A.fold_difference
#print ATG.A.fold_difference
#print axioms ATG.A.fold_difference

#check ATG.A.FourRules
#print ATG.A.FourRules
#print axioms ATG.A.FourRules

#check ATG.A.rectangle_rules
#print ATG.A.rectangle_rules
#print axioms ATG.A.rectangle_rules

#check ATG.A.isolate
#print ATG.A.isolate
#print axioms ATG.A.isolate

#check ATG.A.sides
#print ATG.A.sides
#print axioms ATG.A.sides

#check ATG.A.levels
#print ATG.A.levels
#print axioms ATG.A.levels

#check ATG.A.indicator4
#print ATG.A.indicator4
#print axioms ATG.A.indicator4

#check ATG.A.codeArray
#print ATG.A.codeArray
#print axioms ATG.A.codeArray

#check ATG.A.code_entry
#print ATG.A.code_entry
#print axioms ATG.A.code_entry

#check ATG.A.isolate_code_rank
#print ATG.A.isolate_code_rank
#print axioms ATG.A.isolate_code_rank

#check ATG.A.sides_code_rank
#print ATG.A.sides_code_rank
#print axioms ATG.A.sides_code_rank

#check ATG.A.levels_code_rank
#print ATG.A.levels_code_rank
#print axioms ATG.A.levels_code_rank

#check ATG.A.sideOf
#print ATG.A.sideOf
#print axioms ATG.A.sideOf

#check ATG.A.linePattern
#print ATG.A.linePattern
#print axioms ATG.A.linePattern

#check ATG.A.no_diagonal
#print ATG.A.no_diagonal
#print axioms ATG.A.no_diagonal

#check ATG.A.wireCut
#print ATG.A.wireCut
#print axioms ATG.A.wireCut

#check ATG.A.lineRank
#print ATG.A.lineRank
#print axioms ATG.A.lineRank

#check ATG.A.line_cost
#print ATG.A.line_cost
#print axioms ATG.A.line_cost

#check ATG.A.Profile
#print ATG.A.Profile
#print axioms ATG.A.Profile

#check ATG.A.LineMean
#print ATG.A.LineMean
#print axioms ATG.A.LineMean

#check ATG.A.rectangle_geometry
#print ATG.A.rectangle_geometry
#print axioms ATG.A.rectangle_geometry

#check ATG.A.projected_pattern
#print ATG.A.projected_pattern
#print axioms ATG.A.projected_pattern

#check ATG.A.cutProfile
#print ATG.A.cutProfile
#print axioms ATG.A.cutProfile

#check ATG.A.GaussianLaw
#print ATG.A.GaussianLaw
#print axioms ATG.A.GaussianLaw

#check ATG.A.code_integral
#print ATG.A.code_integral
#print axioms ATG.A.code_integral

#check ATG.A.BasisLaw
#print ATG.A.BasisLaw
#print axioms ATG.A.BasisLaw

#check ATG.A.character_price
#print ATG.A.character_price
#print axioms ATG.A.character_price

#check ATG.A.Five
#print ATG.A.Five
#print axioms ATG.A.Five

#check ATG.A.FiveValue
#print ATG.A.FiveValue
#print axioms ATG.A.FiveValue

#check ATG.A.joined
#print ATG.A.joined
#print axioms ATG.A.joined

#check ATG.A.centerMap
#print ATG.A.centerMap
#print axioms ATG.A.centerMap

#check ATG.A.pad
#print ATG.A.pad
#print axioms ATG.A.pad

#check ATG.A.UnionRules
#print ATG.A.UnionRules
#print axioms ATG.A.UnionRules

#check ATG.A.central_contraction
#print ATG.A.central_contraction
#print axioms ATG.A.central_contraction

#check ATG.A.pairing
#print ATG.A.pairing
#print axioms ATG.A.pairing

#check ATG.A.Planar
#print ATG.A.Planar
#print axioms ATG.A.Planar

#check ATG.A.planar_excess
#print ATG.A.planar_excess
#print axioms ATG.A.planar_excess

#check ATG.A.draws
#print ATG.A.draws
#print axioms ATG.A.draws

#check ATG.A.gain
#print ATG.A.gain
#print axioms ATG.A.gain

#check ATG.A.draws_one
#print ATG.A.draws_one
#print axioms ATG.A.draws_one

#check ATG.A.single_copy_shortfall
#print ATG.A.single_copy_shortfall
#print axioms ATG.A.single_copy_shortfall

#check ATG.A.draws_bound
#print ATG.A.draws_bound
#print axioms ATG.A.draws_bound

#check ATG.A.gain_bound
#print ATG.A.gain_bound
#print axioms ATG.A.gain_bound

#check ATG.A.gain_unbounded
#print ATG.A.gain_unbounded
#print axioms ATG.A.gain_unbounded

#check ATG.A.draws64
#print ATG.A.draws64
#print axioms ATG.A.draws64

#check ATG.A.gain64
#print ATG.A.gain64
#print axioms ATG.A.gain64

#check ATG.A.jump64
#print ATG.A.jump64
#print axioms ATG.A.jump64

#check ATG.A.ceiling
#print ATG.A.ceiling
#print axioms ATG.A.ceiling

#check ATG.A.high_direction
#print ATG.A.high_direction
#print axioms ATG.A.high_direction

#check ATG.A.low_matrix
#print ATG.A.low_matrix
#print axioms ATG.A.low_matrix

#check ATG.A.common_ceiling
#print ATG.A.common_ceiling
#print axioms ATG.A.common_ceiling

#check ATG.A.prices
#print ATG.A.prices
#print axioms ATG.A.prices

#check ATG.A.separate_prices
#print ATG.A.separate_prices
#print axioms ATG.A.separate_prices

#check ATG.A.ClosePencil
#print ATG.A.ClosePencil
#print axioms ATG.A.ClosePencil

#check ATG.A.close_pencil
#print ATG.A.close_pencil
#print axioms ATG.A.close_pencil

#check ATG.A.Separation
#print ATG.A.Separation
#print axioms ATG.A.Separation

#check ATG.A.amplified_gap
#print ATG.A.amplified_gap
#print axioms ATG.A.amplified_gap

#check ATG.A.unbounded_gap
#print ATG.A.unbounded_gap
#print axioms ATG.A.unbounded_gap

#check ATG.A.five_bit_gap
#print ATG.A.five_bit_gap
#print axioms ATG.A.five_bit_gap

#check ATG.A.SpectralCopying
#print ATG.A.SpectralCopying
#print axioms ATG.A.SpectralCopying

#check ATG.A.binary_prices
#print ATG.A.binary_prices
#print axioms ATG.A.binary_prices

#check ATG.A.copying_input
#print ATG.A.copying_input
#print axioms ATG.A.copying_input

#check ATG.A.universal_bounds
#print ATG.A.universal_bounds
#print axioms ATG.A.universal_bounds

#check ATG.A.quantum_no_gap
#print ATG.A.quantum_no_gap
#print axioms ATG.A.quantum_no_gap

#check ATG.A.quantum_two_bases
#print ATG.A.quantum_two_bases
#print axioms ATG.A.quantum_two_bases

#check ATG.A.no_planar_extension
#print ATG.A.no_planar_extension
#print axioms ATG.A.no_planar_extension

#check ATG.A.strict_of_avoid
#print ATG.A.strict_of_avoid
#print axioms ATG.A.strict_of_avoid

#check ATG.A.degree_positive
#print ATG.A.degree_positive
#print axioms ATG.A.degree_positive

#check ATG.A.complex_transfer
#print ATG.A.complex_transfer
#print axioms ATG.A.complex_transfer

#check ATG.A.markCopy
#print ATG.A.markCopy
#print axioms ATG.A.markCopy

#check ATG.A.quotient_distinct
#print ATG.A.quotient_distinct
#print axioms ATG.A.quotient_distinct

#check ATG.A.markCopy_ne_zero
#print ATG.A.markCopy_ne_zero
#print axioms ATG.A.markCopy_ne_zero

#check ATG.A.copy_factor
#print ATG.A.copy_factor
#print axioms ATG.A.copy_factor

#check ATG.A.geometric_benchmark
#print ATG.A.geometric_benchmark
#print axioms ATG.A.geometric_benchmark

#check ATG.A.one_sided_variation
#print ATG.A.one_sided_variation
#print axioms ATG.A.one_sided_variation

#check ATG.A.absolute_variation
#print ATG.A.absolute_variation
#print axioms ATG.A.absolute_variation

#check ATG.A.extremal_comparison
#print ATG.A.extremal_comparison
#print axioms ATG.A.extremal_comparison

#check ATG.A.log_aspect
#print ATG.A.log_aspect
#print axioms ATG.A.log_aspect

#check ATG.A.linear_gain
#print ATG.A.linear_gain
#print axioms ATG.A.linear_gain

#check ATG.A.amplified_band
#print ATG.A.amplified_band
#print axioms ATG.A.amplified_band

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

#check ATG.B.deficit
#print ATG.B.deficit
#print axioms ATG.B.deficit

#check ATG.B.deficit_sum
#print ATG.B.deficit_sum
#print axioms ATG.B.deficit_sum

#check ATG.B.eventual_excess
#print ATG.B.eventual_excess
#print axioms ATG.B.eventual_excess

#check ATG.B.eventual_prime_excess
#print ATG.B.eventual_prime_excess
#print axioms ATG.B.eventual_prime_excess

#check ATG.B.large_prime_excess
#print ATG.B.large_prime_excess
#print axioms ATG.B.large_prime_excess

#check ATG.B.eventual_positive_path_powers
#print ATG.B.eventual_positive_path_powers
#print axioms ATG.B.eventual_positive_path_powers

#check ATG.B.positive_path_powers
#print ATG.B.positive_path_powers
#print axioms ATG.B.positive_path_powers

#check ATG.B.loss_normalization
#print ATG.B.loss_normalization
#print axioms ATG.B.loss_normalization

#check ATG.B.Corner.bridge
#print ATG.B.Corner.bridge
#print axioms ATG.B.Corner.bridge

#check ATG.B.Blocks.marks
#print ATG.B.Blocks.marks
#print axioms ATG.B.Blocks.marks

#check ATG.B.Blocks.holes
#print ATG.B.Blocks.holes
#print axioms ATG.B.Blocks.holes

#check ATG.B.Blocks.mark_at
#print ATG.B.Blocks.mark_at
#print axioms ATG.B.Blocks.mark_at

#check ATG.B.Blocks.marks_injective
#print ATG.B.Blocks.marks_injective
#print axioms ATG.B.Blocks.marks_injective

#check ATG.B.Blocks.compatible
#print ATG.B.Blocks.compatible
#print axioms ATG.B.Blocks.compatible

#check ATG.B.Blocks.holes_eq
#print ATG.B.Blocks.holes_eq
#print axioms ATG.B.Blocks.holes_eq

#check ATG.B.Blocks.forbidden
#print ATG.B.Blocks.forbidden
#print axioms ATG.B.Blocks.forbidden

#check ATG.B.Blocks.block_mass
#print ATG.B.Blocks.block_mass
#print axioms ATG.B.Blocks.block_mass

#check ATG.B.Blocks.pair_mass
#print ATG.B.Blocks.pair_mass
#print axioms ATG.B.Blocks.pair_mass

#check ATG.B.Blocks.left
#print ATG.B.Blocks.left
#print axioms ATG.B.Blocks.left

#check ATG.B.Blocks.right
#print ATG.B.Blocks.right
#print axioms ATG.B.Blocks.right

#check ATG.B.Blocks.left_injective
#print ATG.B.Blocks.left_injective
#print axioms ATG.B.Blocks.left_injective

#check ATG.B.Blocks.right_injective
#print ATG.B.Blocks.right_injective
#print axioms ATG.B.Blocks.right_injective

#check ATG.B.Blocks.pair
#print ATG.B.Blocks.pair
#print axioms ATG.B.Blocks.pair

#check ATG.B.Blocks.pair_injective
#print ATG.B.Blocks.pair_injective
#print axioms ATG.B.Blocks.pair_injective

#check ATG.B.Blocks.pair_iid
#print ATG.B.Blocks.pair_iid
#print axioms ATG.B.Blocks.pair_iid

#check ATG.B.Blocks.uniform
#print ATG.B.Blocks.uniform
#print axioms ATG.B.Blocks.uniform

#check ATG.B.Blocks.uniform_pair
#print ATG.B.Blocks.uniform_pair
#print axioms ATG.B.Blocks.uniform_pair

#check ATG.B.Blocks.uniform_mem
#print ATG.B.Blocks.uniform_mem
#print axioms ATG.B.Blocks.uniform_mem

#check ATG.B.Blocks.keep
#print ATG.B.Blocks.keep
#print axioms ATG.B.Blocks.keep

#check ATG.B.Blocks.success
#print ATG.B.Blocks.success
#print axioms ATG.B.Blocks.success

#check ATG.B.Blocks.filter_eq
#print ATG.B.Blocks.filter_eq
#print axioms ATG.B.Blocks.filter_eq

#check ATG.B.Blocks.success_pos
#print ATG.B.Blocks.success_pos
#print axioms ATG.B.Blocks.success_pos

#check ATG.B.Blocks.total_success
#print ATG.B.Blocks.total_success
#print axioms ATG.B.Blocks.total_success

#check ATG.B.Blocks.conditioned
#print ATG.B.Blocks.conditioned
#print axioms ATG.B.Blocks.conditioned

#check ATG.B.Blocks.logarithmic
#print ATG.B.Blocks.logarithmic
#print axioms ATG.B.Blocks.logarithmic

#check ATG.B.Blocks.label_bound
#print ATG.B.Blocks.label_bound
#print axioms ATG.B.Blocks.label_bound

#check ATG.B.Blocks.gold_success
#print ATG.B.Blocks.gold_success
#print axioms ATG.B.Blocks.gold_success

#check ATG.B.Blocks.sixty_four
#print ATG.B.Blocks.sixty_four
#print axioms ATG.B.Blocks.sixty_four

#check ATG.B.Blocks.sharp
#print ATG.B.Blocks.sharp
#print axioms ATG.B.Blocks.sharp

#check ATG.B.Blocks.direct_sharp
#print ATG.B.Blocks.direct_sharp
#print axioms ATG.B.Blocks.direct_sharp

#check ATG.B.Blocks.transfer
#print ATG.B.Blocks.transfer
#print axioms ATG.B.Blocks.transfer

#check ATG.B.Blocks.numeric_bounds
#print ATG.B.Blocks.numeric_bounds
#print axioms ATG.B.Blocks.numeric_bounds

#check ATG.B.Ternary.Letter
#print ATG.B.Ternary.Letter
#print axioms ATG.B.Ternary.Letter

#check ATG.B.Ternary.Word
#print ATG.B.Ternary.Word
#print axioms ATG.B.Ternary.Word

#check ATG.B.Ternary.Near
#print ATG.B.Ternary.Near
#print axioms ATG.B.Ternary.Near

#check ATG.B.Ternary.put
#print ATG.B.Ternary.put
#print axioms ATG.B.Ternary.put

#check ATG.B.Ternary.put_inj
#print ATG.B.Ternary.put_inj
#print axioms ATG.B.Ternary.put_inj

#check ATG.B.Ternary.change_head
#print ATG.B.Ternary.change_head
#print axioms ATG.B.Ternary.change_head

#check ATG.B.Ternary.same_head
#print ATG.B.Ternary.same_head
#print axioms ATG.B.Ternary.same_head

#check ATG.B.Ternary.Route
#print ATG.B.Ternary.Route
#print axioms ATG.B.Ternary.Route

#check ATG.B.Ternary.route_put
#print ATG.B.Ternary.route_put
#print axioms ATG.B.Ternary.route_put

#check ATG.B.Ternary.join
#print ATG.B.Ternary.join
#print axioms ATG.B.Ternary.join

#check ATG.B.Ternary.route_join
#print ATG.B.Ternary.route_join
#print axioms ATG.B.Ternary.route_join

#check ATG.B.Ternary.origin
#print ATG.B.Ternary.origin
#print axioms ATG.B.Ternary.origin

#check ATG.B.Ternary.third
#print ATG.B.Ternary.third
#print axioms ATG.B.Ternary.third

#check ATG.B.Ternary.short_route
#print ATG.B.Ternary.short_route
#print axioms ATG.B.Ternary.short_route

#check ATG.B.Ternary.split_two
#print ATG.B.Ternary.split_two
#print axioms ATG.B.Ternary.split_two

#check ATG.B.Ternary.routes
#print ATG.B.Ternary.routes
#print axioms ATG.B.Ternary.routes

#check ATG.B.Ternary.pancyclic
#print ATG.B.Ternary.pancyclic
#print axioms ATG.B.Ternary.pancyclic

#check ATG.B.feasible
#print ATG.B.feasible
#print axioms ATG.B.feasible

#check ATG.B.value
#print ATG.B.value
#print axioms ATG.B.value

#check ATG.B.zero_feasible
#print ATG.B.zero_feasible
#print axioms ATG.B.zero_feasible

#check ATG.B.feasible_swap
#print ATG.B.feasible_swap
#print axioms ATG.B.feasible_swap

#check ATG.B.feasible_compact
#print ATG.B.feasible_compact
#print axioms ATG.B.feasible_compact

#check ATG.B.optimum
#print ATG.B.optimum
#print axioms ATG.B.optimum

#check ATG.B.value_self
#print ATG.B.value_self
#print axioms ATG.B.value_self

#check ATG.B.compatible_right
#print ATG.B.compatible_right
#print axioms ATG.B.compatible_right

#check ATG.B.row_thinning
#print ATG.B.row_thinning
#print axioms ATG.B.row_thinning

#check ATG.B.feasible_mix
#print ATG.B.feasible_mix
#print axioms ATG.B.feasible_mix

#check ATG.B.value_left
#print ATG.B.value_left
#print axioms ATG.B.value_left

#check ATG.B.value_right
#print ATG.B.value_right
#print axioms ATG.B.value_right

#check ATG.B.normalized
#print ATG.B.normalized
#print axioms ATG.B.normalized

#check ATG.B.value_normalized
#print ATG.B.value_normalized
#print axioms ATG.B.value_normalized

#check ATG.B.value_transfer
#print ATG.B.value_transfer
#print axioms ATG.B.value_transfer

#check ATG.B.variational
#print ATG.B.variational
#print axioms ATG.B.variational

#check ATG.B.Corner.variational
#print ATG.B.Corner.variational
#print axioms ATG.B.Corner.variational

#check ATG.B.deterministic_value
#print ATG.B.deterministic_value
#print axioms ATG.B.deterministic_value

#check ATG.B.SelectionTree
#print ATG.B.SelectionTree
#print axioms ATG.B.SelectionTree

#check ATG.B.tree_iff
#print ATG.B.tree_iff
#print axioms ATG.B.tree_iff

#check ATG.B.equal_conditionals
#print ATG.B.equal_conditionals
#print axioms ATG.B.equal_conditionals

#check ATG.B.score_record
#print ATG.B.score_record
#print axioms ATG.B.score_record

#check ATG.B.Cycle.ones
#print ATG.B.Cycle.ones
#print axioms ATG.B.Cycle.ones

#check ATG.B.Cycle.zeros
#print ATG.B.Cycle.zeros
#print axioms ATG.B.Cycle.zeros

#check ATG.B.Cycle.support
#print ATG.B.Cycle.support
#print axioms ATG.B.Cycle.support

#check ATG.B.Cycle.support_cycle
#print ATG.B.Cycle.support_cycle
#print axioms ATG.B.Cycle.support_cycle

#check ATG.B.Cycle.cover_free
#print ATG.B.Cycle.cover_free
#print axioms ATG.B.Cycle.cover_free

#check ATG.B.Cycle.cycle_antichain
#print ATG.B.Cycle.cycle_antichain
#print axioms ATG.B.Cycle.cycle_antichain

#check ATG.B.Cycle.sperner_bound
#print ATG.B.Cycle.sperner_bound
#print axioms ATG.B.Cycle.sperner_bound

#check ATG.B.Cycle.sperner_sixty_four
#print ATG.B.Cycle.sperner_sixty_four
#print axioms ATG.B.Cycle.sperner_sixty_four

#check ATG.B.test_mass
#print ATG.B.test_mass
#print axioms ATG.B.test_mass

#check ATG.B.feasible_transfer
#print ATG.B.feasible_transfer
#print axioms ATG.B.feasible_transfer

#check ATG.B.sharp_coefficient
#print ATG.B.sharp_coefficient
#print axioms ATG.B.sharp_coefficient

#check ATG.B.least_majorant
#print ATG.B.least_majorant
#print axioms ATG.B.least_majorant

#check ATG.B.eventual_path_bound
#print ATG.B.eventual_path_bound
#print axioms ATG.B.eventual_path_bound

#check ATG.B.Mixed.restricted
#print ATG.B.Mixed.restricted
#print axioms ATG.B.Mixed.restricted

#check ATG.B.Mixed.put_restricted
#print ATG.B.Mixed.put_restricted
#print axioms ATG.B.Mixed.put_restricted

#check ATG.B.Mixed.mixed_routes
#print ATG.B.Mixed.mixed_routes
#print axioms ATG.B.Mixed.mixed_routes

#check ATG.B.Mixed.mixed_cycle
#print ATG.B.Mixed.mixed_cycle
#print axioms ATG.B.Mixed.mixed_cycle

#check ATG.B.Mixed.omitted
#print ATG.B.Mixed.omitted
#print axioms ATG.B.Mixed.omitted

#check ATG.B.Mixed.omitted_card
#print ATG.B.Mixed.omitted_card
#print axioms ATG.B.Mixed.omitted_card

#check ATG.B.Mixed.omitted_bit
#print ATG.B.Mixed.omitted_bit
#print axioms ATG.B.Mixed.omitted_bit

#check ATG.B.Mixed.proj
#print ATG.B.Mixed.proj
#print axioms ATG.B.Mixed.proj

#check ATG.B.Mixed.retained
#print ATG.B.Mixed.retained
#print axioms ATG.B.Mixed.retained

#check ATG.B.Mixed.proj_injective
#print ATG.B.Mixed.proj_injective
#print axioms ATG.B.Mixed.proj_injective

#check ATG.B.Mixed.factor
#print ATG.B.Mixed.factor
#print axioms ATG.B.Mixed.factor

#check ATG.B.Mixed.edge
#print ATG.B.Mixed.edge
#print axioms ATG.B.Mixed.edge

#check ATG.B.Mixed.target
#print ATG.B.Mixed.target
#print axioms ATG.B.Mixed.target

#check ATG.B.Mixed.target_mem
#print ATG.B.Mixed.target_mem
#print axioms ATG.B.Mixed.target_mem

#check ATG.B.Mixed.project_filter
#print ATG.B.Mixed.project_filter
#print axioms ATG.B.Mixed.project_filter

#check ATG.B.Mixed.mixed_sharp
#print ATG.B.Mixed.mixed_sharp
#print axioms ATG.B.Mixed.mixed_sharp

#check ATG.B.Mixed.thirty_six
#print ATG.B.Mixed.thirty_six
#print axioms ATG.B.Mixed.thirty_six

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

#check ATG.Projective.sliceErrorBilinear
#print ATG.Projective.sliceErrorBilinear
#print axioms ATG.Projective.sliceErrorBilinear

#check ATG.Projective.sliceErrorBilinear_apply
#print ATG.Projective.sliceErrorBilinear_apply
#print axioms ATG.Projective.sliceErrorBilinear_apply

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

#check ATG.Projective.Realizes.repeat
#print ATG.Projective.Realizes.repeat
#print axioms ATG.Projective.Realizes.repeat

#check ATG.Projective.Op.takeAt
#print ATG.Projective.Op.takeAt
#print axioms ATG.Projective.Op.takeAt

#check ATG.Projective.Op.putAt
#print ATG.Projective.Op.putAt
#print axioms ATG.Projective.Op.putAt

#check ATG.Projective.op_realizes
#print ATG.Projective.op_realizes
#print axioms ATG.Projective.op_realizes

#check ATG.Projective.Row
#print ATG.Projective.Row
#print axioms ATG.Projective.Row

#check ATG.Projective.Quad
#print ATG.Projective.Quad
#print axioms ATG.Projective.Quad

#check ATG.Projective.Batch
#print ATG.Projective.Batch
#print axioms ATG.Projective.Batch

#check ATG.Projective.rowCount
#print ATG.Projective.rowCount
#print axioms ATG.Projective.rowCount

#check ATG.Projective.row_realizes
#print ATG.Projective.row_realizes
#print axioms ATG.Projective.row_realizes

#check ATG.Projective.rotate4
#print ATG.Projective.rotate4
#print axioms ATG.Projective.rotate4

#check ATG.Projective.rotate4_back
#print ATG.Projective.rotate4_back
#print axioms ATG.Projective.rotate4_back

#check ATG.Projective.direction4
#print ATG.Projective.direction4
#print axioms ATG.Projective.direction4

#check ATG.Projective.insert4
#print ATG.Projective.insert4
#print axioms ATG.Projective.insert4

#check ATG.Projective.place4
#print ATG.Projective.place4
#print axioms ATG.Projective.place4

#check ATG.Projective.place4_direction
#print ATG.Projective.place4_direction
#print axioms ATG.Projective.place4_direction

#check ATG.Projective.extend4
#print ATG.Projective.extend4
#print axioms ATG.Projective.extend4

#check ATG.Projective.census_place4
#print ATG.Projective.census_place4
#print axioms ATG.Projective.census_place4

#check ATG.Projective.line4_realizes
#print ATG.Projective.line4_realizes
#print axioms ATG.Projective.line4_realizes

#check ATG.Projective.batchCount
#print ATG.Projective.batchCount
#print axioms ATG.Projective.batchCount

#check ATG.Projective.Valid
#print ATG.Projective.Valid
#print axioms ATG.Projective.Valid

#check ATG.Projective.validDec
#print ATG.Projective.validDec
#print axioms ATG.Projective.validDec

#check ATG.Projective.Routine
#print ATG.Projective.Routine
#print axioms ATG.Projective.Routine

#check ATG.Projective.Routine.realizes
#print ATG.Projective.Routine.realizes
#print axioms ATG.Projective.Routine.realizes

#check ATG.Projective.routine_sum
#print ATG.Projective.routine_sum
#print axioms ATG.Projective.routine_sum

#check ATG.Projective.batch_routine
#print ATG.Projective.batch_routine
#print axioms ATG.Projective.batch_routine

#check ATG.Projective.Covers4
#print ATG.Projective.Covers4
#print axioms ATG.Projective.Covers4

#check ATG.Projective.covers4Dec
#print ATG.Projective.covers4Dec
#print axioms ATG.Projective.covers4Dec

#check ATG.Projective.cover_routine
#print ATG.Projective.cover_routine
#print axioms ATG.Projective.cover_routine

#check ATG.Projective.cycleCount
#print ATG.Projective.cycleCount
#print axioms ATG.Projective.cycleCount

#check ATG.Projective.cycle_routine
#print ATG.Projective.cycle_routine
#print axioms ATG.Projective.cycle_routine

#check ATG.Projective.fourth
#print ATG.Projective.fourth
#print axioms ATG.Projective.fourth

#check ATG.Projective.launch
#print ATG.Projective.launch
#print axioms ATG.Projective.launch

#check ATG.Projective.goal4
#print ATG.Projective.goal4
#print axioms ATG.Projective.goal4

#check ATG.Projective.rows4
#print ATG.Projective.rows4
#print axioms ATG.Projective.rows4

#check ATG.Projective.digits4
#print ATG.Projective.digits4
#print axioms ATG.Projective.digits4

#check ATG.Projective.volume4
#print ATG.Projective.volume4
#print axioms ATG.Projective.volume4

#check ATG.Projective.eightBatch1
#print ATG.Projective.eightBatch1
#print axioms ATG.Projective.eightBatch1

#check ATG.Projective.eightState1
#print ATG.Projective.eightState1
#print axioms ATG.Projective.eightState1

#check ATG.Projective.eightStage1
#print ATG.Projective.eightStage1
#print axioms ATG.Projective.eightStage1

#check ATG.Projective.eightBatch2
#print ATG.Projective.eightBatch2
#print axioms ATG.Projective.eightBatch2

#check ATG.Projective.eightState2
#print ATG.Projective.eightState2
#print axioms ATG.Projective.eightState2

#check ATG.Projective.eightStage2
#print ATG.Projective.eightStage2
#print axioms ATG.Projective.eightStage2

#check ATG.Projective.eightBatch3
#print ATG.Projective.eightBatch3
#print axioms ATG.Projective.eightBatch3

#check ATG.Projective.eightState3
#print ATG.Projective.eightState3
#print axioms ATG.Projective.eightState3

#check ATG.Projective.eightStage3
#print ATG.Projective.eightStage3
#print axioms ATG.Projective.eightStage3

#check ATG.Projective.eightBatch4
#print ATG.Projective.eightBatch4
#print axioms ATG.Projective.eightBatch4

#check ATG.Projective.eightStage4
#print ATG.Projective.eightStage4
#print axioms ATG.Projective.eightStage4

#check ATG.Projective.eightVolumes
#print ATG.Projective.eightVolumes
#print axioms ATG.Projective.eightVolumes

#check ATG.Projective.eightRoutine
#print ATG.Projective.eightRoutine
#print axioms ATG.Projective.eightRoutine

#check ATG.Projective.gainBatch1
#print ATG.Projective.gainBatch1
#print axioms ATG.Projective.gainBatch1

#check ATG.Projective.gainState1
#print ATG.Projective.gainState1
#print axioms ATG.Projective.gainState1

#check ATG.Projective.gainStage1
#print ATG.Projective.gainStage1
#print axioms ATG.Projective.gainStage1

#check ATG.Projective.gainBatch2
#print ATG.Projective.gainBatch2
#print axioms ATG.Projective.gainBatch2

#check ATG.Projective.gainState2
#print ATG.Projective.gainState2
#print axioms ATG.Projective.gainState2

#check ATG.Projective.gainStage2
#print ATG.Projective.gainStage2
#print axioms ATG.Projective.gainStage2

#check ATG.Projective.gainBatch3
#print ATG.Projective.gainBatch3
#print axioms ATG.Projective.gainBatch3

#check ATG.Projective.gainState3
#print ATG.Projective.gainState3
#print axioms ATG.Projective.gainState3

#check ATG.Projective.gainStage3
#print ATG.Projective.gainStage3
#print axioms ATG.Projective.gainStage3

#check ATG.Projective.gainBatch4
#print ATG.Projective.gainBatch4
#print axioms ATG.Projective.gainBatch4

#check ATG.Projective.gainState4
#print ATG.Projective.gainState4
#print axioms ATG.Projective.gainState4

#check ATG.Projective.gainStage4
#print ATG.Projective.gainStage4
#print axioms ATG.Projective.gainStage4

#check ATG.Projective.gainBatch5
#print ATG.Projective.gainBatch5
#print axioms ATG.Projective.gainBatch5

#check ATG.Projective.gainStage5
#print ATG.Projective.gainStage5
#print axioms ATG.Projective.gainStage5

#check ATG.Projective.gainVolumes
#print ATG.Projective.gainVolumes
#print axioms ATG.Projective.gainVolumes

#check ATG.Projective.gainRoutine
#print ATG.Projective.gainRoutine
#print axioms ATG.Projective.gainRoutine

#check ATG.Projective.six_nonzero
#print ATG.Projective.six_nonzero
#print axioms ATG.Projective.six_nonzero

#check ATG.Projective.full_labels
#print ATG.Projective.full_labels
#print axioms ATG.Projective.full_labels

#check ATG.Projective.census_total
#print ATG.Projective.census_total
#print axioms ATG.Projective.census_total

#check ATG.Projective.census_probe
#print ATG.Projective.census_probe
#print axioms ATG.Projective.census_probe

#check ATG.Projective.line_losses
#print ATG.Projective.line_losses
#print axioms ATG.Projective.line_losses

#check ATG.Projective.variation
#print ATG.Projective.variation
#print axioms ATG.Projective.variation

#check ATG.Projective.letter_value
#print ATG.Projective.letter_value
#print axioms ATG.Projective.letter_value

#check ATG.Projective.line_value
#print ATG.Projective.line_value
#print axioms ATG.Projective.line_value

#check ATG.Projective.typeCode
#print ATG.Projective.typeCode
#print axioms ATG.Projective.typeCode

#check ATG.Projective.wordWeight
#print ATG.Projective.wordWeight
#print axioms ATG.Projective.wordWeight

#check ATG.Projective.worth
#print ATG.Projective.worth
#print axioms ATG.Projective.worth

#check ATG.Projective.lineWeight
#print ATG.Projective.lineWeight
#print axioms ATG.Projective.lineWeight

#check ATG.Projective.weight_valid
#print ATG.Projective.weight_valid
#print axioms ATG.Projective.weight_valid

#check ATG.Projective.weight_totals
#print ATG.Projective.weight_totals
#print axioms ATG.Projective.weight_totals

#check ATG.Projective.worth_fourth
#print ATG.Projective.worth_fourth
#print axioms ATG.Projective.worth_fourth

#check ATG.Projective.worth_launch
#print ATG.Projective.worth_launch
#print axioms ATG.Projective.worth_launch

#check ATG.Projective.worth_goal
#print ATG.Projective.worth_goal
#print axioms ATG.Projective.worth_goal

#check ATG.Projective.rotateEquiv
#print ATG.Projective.rotateEquiv
#print axioms ATG.Projective.rotateEquiv

#check ATG.Projective.worth_line
#print ATG.Projective.worth_line
#print axioms ATG.Projective.worth_line

#check ATG.Projective.worth_add
#print ATG.Projective.worth_add
#print axioms ATG.Projective.worth_add

#check ATG.Projective.Routine.nonincrease
#print ATG.Projective.Routine.nonincrease
#print axioms ATG.Projective.Routine.nonincrease

#check ATG.Projective.sharp_line_bound
#print ATG.Projective.sharp_line_bound
#print axioms ATG.Projective.sharp_line_bound

#check ATG.Projective.sharp_line_gain
#print ATG.Projective.sharp_line_gain
#print axioms ATG.Projective.sharp_line_gain

#check ATG.Projective.spell4
#print ATG.Projective.spell4
#print axioms ATG.Projective.spell4

#check ATG.Projective.quadEquiv
#print ATG.Projective.quadEquiv
#print axioms ATG.Projective.quadEquiv

#check ATG.Projective.spell4_census
#print ATG.Projective.spell4_census
#print axioms ATG.Projective.spell4_census

#check ATG.Projective.source4_census
#print ATG.Projective.source4_census
#print axioms ATG.Projective.source4_census

#check ATG.Projective.target4_census
#print ATG.Projective.target4_census
#print axioms ATG.Projective.target4_census

#check ATG.Projective.direction4_grid
#print ATG.Projective.direction4_grid
#print axioms ATG.Projective.direction4_grid

#check ATG.Projective.align_letter
#print ATG.Projective.align_letter
#print axioms ATG.Projective.align_letter

#check ATG.Projective.ExactFour
#print ATG.Projective.ExactFour
#print axioms ATG.Projective.ExactFour

#check ATG.Projective.four_from_routine
#print ATG.Projective.four_from_routine
#print axioms ATG.Projective.four_from_routine

#check ATG.Projective.four_exact
#print ATG.Projective.four_exact
#print axioms ATG.Projective.four_exact

#check ATG.Projective.four_gain
#print ATG.Projective.four_gain
#print axioms ATG.Projective.four_gain

#check ATG.Projective.four_numbers
#print ATG.Projective.four_numbers
#print axioms ATG.Projective.four_numbers

#check ATG.Projective.ExactFour.probe
#print ATG.Projective.ExactFour.probe
#print axioms ATG.Projective.ExactFour.probe

#check ATG.Projective.four_probe_eight
#print ATG.Projective.four_probe_eight
#print axioms ATG.Projective.four_probe_eight

#check ATG.Projective.four_probe_bound
#print ATG.Projective.four_probe_bound
#print axioms ATG.Projective.four_probe_bound

#check ATG.Projective.shared
#print ATG.Projective.shared
#print axioms ATG.Projective.shared

#check ATG.Projective.shared_nonzero
#print ATG.Projective.shared_nonzero
#print axioms ATG.Projective.shared_nonzero

#check ATG.Projective.applyScalar
#print ATG.Projective.applyScalar
#print axioms ATG.Projective.applyScalar

#check ATG.Projective.shared_slice
#print ATG.Projective.shared_slice
#print axioms ATG.Projective.shared_slice

#check ATG.Projective.shared_image
#print ATG.Projective.shared_image
#print axioms ATG.Projective.shared_image

#check ATG.Projective.shared_return
#print ATG.Projective.shared_return
#print axioms ATG.Projective.shared_return

#check ATG.Projective.four_return
#print ATG.Projective.four_return
#print axioms ATG.Projective.four_return

#check ATG.Projective.copies_strict
#print ATG.Projective.copies_strict
#print axioms ATG.Projective.copies_strict

#check ATG.Projective.one_copies_impossible
#print ATG.Projective.one_copies_impossible
#print axioms ATG.Projective.one_copies_impossible

#check ATG.Projective.one_no_return
#print ATG.Projective.one_no_return
#print axioms ATG.Projective.one_no_return

#check ATG.Projective.AdmitsTwo
#print ATG.Projective.AdmitsTwo
#print axioms ATG.Projective.AdmitsTwo

#check ATG.Projective.four_maximum
#print ATG.Projective.four_maximum
#print axioms ATG.Projective.four_maximum

#check ATG.Projective.table_traces
#print ATG.Projective.table_traces
#print axioms ATG.Projective.table_traces

#check ATG.Projective.Pattern
#print ATG.Projective.Pattern
#print axioms ATG.Projective.Pattern

#check ATG.Projective.fixedCode
#print ATG.Projective.fixedCode
#print axioms ATG.Projective.fixedCode

#check ATG.Projective.sortThree
#print ATG.Projective.sortThree
#print axioms ATG.Projective.sortThree

#check ATG.Projective.swapCode
#print ATG.Projective.swapCode
#print axioms ATG.Projective.swapCode

#check ATG.Projective.moveCode
#print ATG.Projective.moveCode
#print axioms ATG.Projective.moveCode

#check ATG.Projective.lineCode
#print ATG.Projective.lineCode
#print axioms ATG.Projective.lineCode

#check ATG.Projective.rowCodes
#print ATG.Projective.rowCodes
#print axioms ATG.Projective.rowCodes

#check ATG.Projective.insertCode
#print ATG.Projective.insertCode
#print axioms ATG.Projective.insertCode

#check ATG.Projective.sortedCodes
#print ATG.Projective.sortedCodes
#print axioms ATG.Projective.sortedCodes

#check ATG.Projective.checkPatterns
#print ATG.Projective.checkPatterns
#print axioms ATG.Projective.checkPatterns

#check ATG.Projective.patternsDec
#print ATG.Projective.patternsDec
#print axioms ATG.Projective.patternsDec

#check ATG.Projective.eightPatterns1
#print ATG.Projective.eightPatterns1
#print axioms ATG.Projective.eightPatterns1

#check ATG.Projective.eightCompression1
#print ATG.Projective.eightCompression1
#print axioms ATG.Projective.eightCompression1

#check ATG.Projective.eight_first_row
#print ATG.Projective.eight_first_row
#print axioms ATG.Projective.eight_first_row

#check ATG.Projective.eightPatterns2
#print ATG.Projective.eightPatterns2
#print axioms ATG.Projective.eightPatterns2

#check ATG.Projective.eightCompression2
#print ATG.Projective.eightCompression2
#print axioms ATG.Projective.eightCompression2

#check ATG.Projective.eightPatterns3
#print ATG.Projective.eightPatterns3
#print axioms ATG.Projective.eightPatterns3

#check ATG.Projective.eightCompression3
#print ATG.Projective.eightCompression3
#print axioms ATG.Projective.eightCompression3

#check ATG.Projective.eightPatterns4
#print ATG.Projective.eightPatterns4
#print axioms ATG.Projective.eightPatterns4

#check ATG.Projective.eightCompression4
#print ATG.Projective.eightCompression4
#print axioms ATG.Projective.eightCompression4

#check ATG.Projective.gainPatterns1
#print ATG.Projective.gainPatterns1
#print axioms ATG.Projective.gainPatterns1

#check ATG.Projective.gainCompression1
#print ATG.Projective.gainCompression1
#print axioms ATG.Projective.gainCompression1

#check ATG.Projective.gainPatterns2
#print ATG.Projective.gainPatterns2
#print axioms ATG.Projective.gainPatterns2

#check ATG.Projective.gainCompression2
#print ATG.Projective.gainCompression2
#print axioms ATG.Projective.gainCompression2

#check ATG.Projective.gainPatterns3
#print ATG.Projective.gainPatterns3
#print axioms ATG.Projective.gainPatterns3

#check ATG.Projective.gainCompression3
#print ATG.Projective.gainCompression3
#print axioms ATG.Projective.gainCompression3

#check ATG.Projective.gainPatterns4
#print ATG.Projective.gainPatterns4
#print axioms ATG.Projective.gainPatterns4

#check ATG.Projective.gainCompression4
#print ATG.Projective.gainCompression4
#print axioms ATG.Projective.gainCompression4

#check ATG.Projective.gainPatterns5
#print ATG.Projective.gainPatterns5
#print axioms ATG.Projective.gainPatterns5

#check ATG.Projective.gainCompression5
#print ATG.Projective.gainCompression5
#print axioms ATG.Projective.gainCompression5
