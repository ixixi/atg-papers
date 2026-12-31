module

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
import all ATG.A.Weighted
import all ATG.A.Slices
import all ATG.A.Copying
import all ATG.A.Bridge
import all ATG.A.Planar.Network
import all ATG.A.Planar.Coordinates
import all ATG.A.Planar.Slicing
import all ATG.A.Planar.Copy
import all ATG.A.Planar.Phase
import all ATG.A.Planar.Swap
import all ATG.A.Planar.Rays
import all ATG.A.Planar.Triangle
import all ATG.A.Planar.Rectangle
import all ATG.A.Planar.Calibrated
import all ATG.A.Planar.Paired
import all ATG.A.Planar.Band
import all ATG.A.ColumnBasis
import all ATG.A.Principal
import all ATG.A.Flag
import all ATG.A.Graded
import all ATG.A.Cover
import all ATG.A.Lower
import all ATG.A.Entropy
import all ATG.A.Density
import all ATG.A.CVZ.Probability
import all ATG.A.CVZ.States
import all ATG.A.CVZ.Samples
import all ATG.A.CVZ.Triangular
import all ATG.A.CVZ.Diagonals
import all ATG.A.CVZ.Support
import all ATG.A.CVZ.Bounds
import all ATG.A.CVZ.Balance
import all ATG.A.CVZ.Rotation
import all ATG.A.CVZ.Jacobi
import all ATG.A.CVZ.Compact
import all ATG.A.CVZ.Axis
import all ATG.A.CVZ.Optimal
import all ATG.A.CVZ.Energy
import all ATG.A.CVZ.Orbit
import all ATG.A.CVZ.Powers
import all ATG.A.CVZ.Duality
import all ATG.A.CVZ.Identification
import all ATG.A.CVZ.Spectral
import all ATG.A.CVZ.Variation
import all ATG.A.CVZ.ListEntropy
import all ATG.A.CVZ.Existence
import all ATG.A.Minimum
import all ATG.A.Recovery
import all ATG.A.Quiver
import all ATG.A.Probes
import all ATG.A.ProbeData
import all ATG.A.BlockLists
import all ATG.A.ProbePolynomial
import all ATG.A.RationalCollision
import all ATG.A.SizeRule
import all ATG.A.SizeCollision
import all ATG.A.RadicalNorm
import all ATG.A.RadicalTrace
import all ATG.A.SmallRatio
import all ATG.A.Threshold
import all ATG.A.ProbeSeries
import all ATG.A.ExplicitProbe
import all ATG.A.UniversalProbe
import all ATG.A.SharpRecovery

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

#check ATG.A.strict_of_avoid
#print ATG.A.strict_of_avoid
#print axioms ATG.A.strict_of_avoid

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

#check ATG.A.degree_positive
#print ATG.A.degree_positive
#print axioms ATG.A.degree_positive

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

#check ATG.A.gain_center
#print ATG.A.gain_center
#print axioms ATG.A.gain_center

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

#check ATG.A.complex_transfer
#print ATG.A.complex_transfer
#print axioms ATG.A.complex_transfer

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

#check ATG.A.Weighted
#print ATG.A.Weighted
#print axioms ATG.A.Weighted

#check ATG.A.original_weight
#print ATG.A.original_weight
#print axioms ATG.A.original_weight

#check ATG.A.weighted_zero
#print ATG.A.weighted_zero
#print axioms ATG.A.weighted_zero

#check ATG.A.weighted_pos
#print ATG.A.weighted_pos
#print axioms ATG.A.weighted_pos

#check ATG.A.weighted_nonneg
#print ATG.A.weighted_nonneg
#print axioms ATG.A.weighted_nonneg

#check ATG.A.weighted_diag
#print ATG.A.weighted_diag
#print axioms ATG.A.weighted_diag

#check ATG.A.weighted_power
#print ATG.A.weighted_power
#print axioms ATG.A.weighted_power

#check ATG.A.subexponential
#print ATG.A.subexponential
#print axioms ATG.A.subexponential

#check ATG.A.interpolate_weight
#print ATG.A.interpolate_weight
#print axioms ATG.A.interpolate_weight

#check ATG.A.slice
#print ATG.A.slice
#print axioms ATG.A.slice

#check ATG.A.weighted_sum
#print ATG.A.weighted_sum
#print axioms ATG.A.weighted_sum

#check ATG.A.slice_bound
#print ATG.A.slice_bound
#print axioms ATG.A.slice_bound

#check ATG.A.minimum_slice
#print ATG.A.minimum_slice
#print axioms ATG.A.minimum_slice

#check ATG.A.appendLabel
#print ATG.A.appendLabel
#print axioms ATG.A.appendLabel

#check ATG.A.square_filter
#print ATG.A.square_filter
#print axioms ATG.A.square_filter

#check ATG.A.copy_filter
#print ATG.A.copy_filter
#print axioms ATG.A.copy_filter

#check ATG.A.copy_power
#print ATG.A.copy_power
#print axioms ATG.A.copy_power

#check ATG.A.copy_label
#print ATG.A.copy_label
#print axioms ATG.A.copy_label

#check ATG.A.markCopy
#print ATG.A.markCopy
#print axioms ATG.A.markCopy

#check ATG.A.weighted_copy
#print ATG.A.weighted_copy
#print axioms ATG.A.weighted_copy

#check ATG.A.copying_input
#print ATG.A.copying_input
#print axioms ATG.A.copying_input

#check ATG.A.geometric_benchmark
#print ATG.A.geometric_benchmark
#print axioms ATG.A.geometric_benchmark

#check ATG.A.one_sided_variation
#print ATG.A.one_sided_variation
#print axioms ATG.A.one_sided_variation

#check ATG.A.absolute_variation
#print ATG.A.absolute_variation
#print axioms ATG.A.absolute_variation

#check ATG.A.universal_bounds
#print ATG.A.universal_bounds
#print axioms ATG.A.universal_bounds

#check ATG.A.separate_prices_of_direction
#print ATG.A.separate_prices_of_direction
#print axioms ATG.A.separate_prices_of_direction

#check ATG.A.extremal_local_comparison
#print ATG.A.extremal_local_comparison
#print axioms ATG.A.extremal_local_comparison

#check ATG.A.Network.Point
#print ATG.A.Network.Point
#print axioms ATG.A.Network.Point

#check ATG.A.Network.length
#print ATG.A.Network.length
#print axioms ATG.A.Network.length

#check ATG.A.Network.semi
#print ATG.A.Network.semi
#print axioms ATG.A.Network.semi

#check ATG.A.Network.Shape
#print ATG.A.Network.Shape
#print axioms ATG.A.Network.Shape

#check ATG.A.Network.Agree
#print ATG.A.Network.Agree
#print axioms ATG.A.Network.Agree

#check ATG.A.Network.Reads
#print ATG.A.Network.Reads
#print axioms ATG.A.Network.Reads

#check ATG.A.Network.Local
#print ATG.A.Network.Local
#print axioms ATG.A.Network.Local

#check ATG.A.Network.pairArray
#print ATG.A.Network.pairArray
#print axioms ATG.A.Network.pairArray

#check ATG.A.Network.powerArray
#print ATG.A.Network.powerArray
#print axioms ATG.A.Network.powerArray

#check ATG.A.Network.wireArray
#print ATG.A.Network.wireArray
#print axioms ATG.A.Network.wireArray

#check ATG.A.Network.diagArray
#print ATG.A.Network.diagArray
#print axioms ATG.A.Network.diagArray

#check ATG.A.Network.NetworkValue
#print ATG.A.Network.NetworkValue
#print axioms ATG.A.Network.NetworkValue

#check ATG.A.Network.Reads.fst
#print ATG.A.Network.Reads.fst
#print axioms ATG.A.Network.Reads.fst

#check ATG.A.Network.Reads.snd
#print ATG.A.Network.Reads.snd
#print axioms ATG.A.Network.Reads.snd

#check ATG.A.Network.Reads.fn
#print ATG.A.Network.Reads.fn
#print axioms ATG.A.Network.Reads.fn

#check ATG.A.Network.Reads.on_leg
#print ATG.A.Network.Reads.on_leg
#print axioms ATG.A.Network.Reads.on_leg

#check ATG.A.Network.Local.pre
#print ATG.A.Network.Local.pre
#print axioms ATG.A.Network.Local.pre

#check ATG.A.Network.Local.prod
#print ATG.A.Network.Local.prod
#print axioms ATG.A.Network.Local.prod

#check ATG.A.Network.local_delta
#print ATG.A.Network.local_delta
#print axioms ATG.A.Network.local_delta

#check ATG.A.Network.NetworkValue.relabel
#print ATG.A.Network.NetworkValue.relabel
#print axioms ATG.A.Network.NetworkValue.relabel

#check ATG.A.Network.NetworkValue.coherent
#print ATG.A.Network.NetworkValue.coherent
#print axioms ATG.A.Network.NetworkValue.coherent

#check ATG.A.Network.Coordinates
#print ATG.A.Network.Coordinates
#print axioms ATG.A.Network.Coordinates

#check ATG.A.Network.sumCode
#print ATG.A.Network.sumCode
#print axioms ATG.A.Network.sumCode

#check ATG.A.Network.copyCode
#print ATG.A.Network.copyCode
#print axioms ATG.A.Network.copyCode

#check ATG.A.Network.coordinates
#print ATG.A.Network.coordinates
#print axioms ATG.A.Network.coordinates

#check ATG.A.Network.length_nonneg
#print ATG.A.Network.length_nonneg
#print axioms ATG.A.Network.length_nonneg

#check ATG.A.Network.semi_nonneg
#print ATG.A.Network.semi_nonneg
#print axioms ATG.A.Network.semi_nonneg

#check ATG.A.Network.remove_cost
#print ATG.A.Network.remove_cost
#print axioms ATG.A.Network.remove_cost

#check ATG.A.Network.grade
#print ATG.A.Network.grade
#print axioms ATG.A.Network.grade

#check ATG.A.Network.grade_bound
#print ATG.A.Network.grade_bound
#print axioms ATG.A.Network.grade_bound

#check ATG.A.Network.Reads.sum_power
#print ATG.A.Network.Reads.sum_power
#print axioms ATG.A.Network.Reads.sum_power

#check ATG.A.Network.minimal_grade
#print ATG.A.Network.minimal_grade
#print axioms ATG.A.Network.minimal_grade

#check ATG.A.Network.tagged
#print ATG.A.Network.tagged
#print axioms ATG.A.Network.tagged

#check ATG.A.Network.Stage
#print ATG.A.Network.Stage
#print axioms ATG.A.Network.Stage

#check ATG.A.Network.stageArray
#print ATG.A.Network.stageArray
#print axioms ATG.A.Network.stageArray

#check ATG.A.Network.stage_cost
#print ATG.A.Network.stage_cost
#print axioms ATG.A.Network.stage_cost

#check ATG.A.Network.copy_once
#print ATG.A.Network.copy_once
#print axioms ATG.A.Network.copy_once

#check ATG.A.Network.tagged_power
#print ATG.A.Network.tagged_power
#print axioms ATG.A.Network.tagged_power

#check ATG.A.Network.copy
#print ATG.A.Network.copy
#print axioms ATG.A.Network.copy

#check ATG.A.Network.copy_shift
#print ATG.A.Network.copy_shift
#print axioms ATG.A.Network.copy_shift

#check ATG.A.Network.Quad
#print ATG.A.Network.Quad
#print axioms ATG.A.Network.Quad

#check ATG.A.Network.corners
#print ATG.A.Network.corners
#print axioms ATG.A.Network.corners

#check ATG.A.Network.phase
#print ATG.A.Network.phase
#print axioms ATG.A.Network.phase

#check ATG.A.Network.charge
#print ATG.A.Network.charge
#print axioms ATG.A.Network.charge

#check ATG.A.Network.charge_nonneg
#print ATG.A.Network.charge_nonneg
#print axioms ATG.A.Network.charge_nonneg

#check ATG.A.Network.transpose
#print ATG.A.Network.transpose
#print axioms ATG.A.Network.transpose

#check ATG.A.Network.shift_one
#print ATG.A.Network.shift_one
#print axioms ATG.A.Network.shift_one

#check ATG.A.Network.shift_both
#print ATG.A.Network.shift_both
#print axioms ATG.A.Network.shift_both

#check ATG.A.Network.reweight
#print ATG.A.Network.reweight
#print axioms ATG.A.Network.reweight

#check ATG.A.Network.plain
#print ATG.A.Network.plain
#print axioms ATG.A.Network.plain

#check ATG.A.Network.upper
#print ATG.A.Network.upper
#print axioms ATG.A.Network.upper

#check ATG.A.Network.crossing
#print ATG.A.Network.crossing
#print axioms ATG.A.Network.crossing

#check ATG.A.Network.unit_walsh
#print ATG.A.Network.unit_walsh
#print axioms ATG.A.Network.unit_walsh

#check ATG.A.Network.contraction
#print ATG.A.Network.contraction
#print axioms ATG.A.Network.contraction

#check ATG.A.Network.swapMap
#print ATG.A.Network.swapMap
#print axioms ATG.A.Network.swapMap

#check ATG.A.Network.local_swap
#print ATG.A.Network.local_swap
#print axioms ATG.A.Network.local_swap

#check ATG.A.Network.swapped
#print ATG.A.Network.swapped
#print axioms ATG.A.Network.swapped

#check ATG.A.Network.swap_bound
#print ATG.A.Network.swap_bound
#print axioms ATG.A.Network.swap_bound

#check ATG.A.Network.ray
#print ATG.A.Network.ray
#print axioms ATG.A.Network.ray

#check ATG.A.Network.top
#print ATG.A.Network.top
#print axioms ATG.A.Network.top

#check ATG.A.Network.origin
#print ATG.A.Network.origin
#print axioms ATG.A.Network.origin

#check ATG.A.Network.center
#print ATG.A.Network.center
#print axioms ATG.A.Network.center

#check ATG.A.Network.along
#print ATG.A.Network.along
#print axioms ATG.A.Network.along

#check ATG.A.Network.radius
#print ATG.A.Network.radius
#print axioms ATG.A.Network.radius

#check ATG.A.Network.diameter
#print ATG.A.Network.diameter
#print axioms ATG.A.Network.diameter

#check ATG.A.Network.vertical
#print ATG.A.Network.vertical
#print axioms ATG.A.Network.vertical

#check ATG.A.Network.unit_triangle
#print ATG.A.Network.unit_triangle
#print axioms ATG.A.Network.unit_triangle

#check ATG.A.Network.moveRoot
#print ATG.A.Network.moveRoot
#print axioms ATG.A.Network.moveRoot

#check ATG.A.Network.closeRoot
#print ATG.A.Network.closeRoot
#print axioms ATG.A.Network.closeRoot

#check ATG.A.Network.move_cost
#print ATG.A.Network.move_cost
#print axioms ATG.A.Network.move_cost

#check ATG.A.Network.close_cost
#print ATG.A.Network.close_cost
#print axioms ATG.A.Network.close_cost

#check ATG.A.Network.root_error
#print ATG.A.Network.root_error
#print axioms ATG.A.Network.root_error

#check ATG.A.Network.rectangleCharge
#print ATG.A.Network.rectangleCharge
#print axioms ATG.A.Network.rectangleCharge

#check ATG.A.Network.sandwich
#print ATG.A.Network.sandwich
#print axioms ATG.A.Network.sandwich

#check ATG.A.Network.rectangle_exact
#print ATG.A.Network.rectangle_exact
#print axioms ATG.A.Network.rectangle_exact

#check ATG.A.Network.triShape
#print ATG.A.Network.triShape
#print axioms ATG.A.Network.triShape

#check ATG.A.Network.unpack
#print ATG.A.Network.unpack
#print axioms ATG.A.Network.unpack

#check ATG.A.Network.triangle
#print ATG.A.Network.triangle
#print axioms ATG.A.Network.triangle

#check ATG.A.Network.local_triangle
#print ATG.A.Network.local_triangle
#print axioms ATG.A.Network.local_triangle

#check ATG.A.Network.product_triangle
#print ATG.A.Network.product_triangle
#print axioms ATG.A.Network.product_triangle

#check ATG.A.Network.wire_triangle
#print ATG.A.Network.wire_triangle
#print axioms ATG.A.Network.wire_triangle

#check ATG.A.Network.triangle_rules
#print ATG.A.Network.triangle_rules
#print axioms ATG.A.Network.triangle_rules

#check ATG.A.Network.unnormalize
#print ATG.A.Network.unnormalize
#print axioms ATG.A.Network.unnormalize

#check ATG.A.Network.left
#print ATG.A.Network.left
#print axioms ATG.A.Network.left

#check ATG.A.Network.right
#print ATG.A.Network.right
#print axioms ATG.A.Network.right

#check ATG.A.Network.rectShape
#print ATG.A.Network.rectShape
#print axioms ATG.A.Network.rectShape

#check ATG.A.Network.pack
#print ATG.A.Network.pack
#print axioms ATG.A.Network.pack

#check ATG.A.Network.rect
#print ATG.A.Network.rect
#print axioms ATG.A.Network.rect

#check ATG.A.Network.blocks
#print ATG.A.Network.blocks
#print axioms ATG.A.Network.blocks

#check ATG.A.Network.Spectral
#print ATG.A.Network.Spectral
#print axioms ATG.A.Network.Spectral

#check ATG.A.Network.rect_walsh
#print ATG.A.Network.rect_walsh
#print axioms ATG.A.Network.rect_walsh

#check ATG.A.Network.rect_mono
#print ATG.A.Network.rect_mono
#print axioms ATG.A.Network.rect_mono

#check ATG.A.Network.rect_relabel
#print ATG.A.Network.rect_relabel
#print axioms ATG.A.Network.rect_relabel

#check ATG.A.Network.shared
#print ATG.A.Network.shared
#print axioms ATG.A.Network.shared

#check ATG.A.Network.rect_one
#print ATG.A.Network.rect_one
#print axioms ATG.A.Network.rect_one

#check ATG.A.Network.rect_shared
#print ATG.A.Network.rect_shared
#print axioms ATG.A.Network.rect_shared

#check ATG.A.Network.rect_scale
#print ATG.A.Network.rect_scale
#print axioms ATG.A.Network.rect_scale

#check ATG.A.Network.rect_rules
#print ATG.A.Network.rect_rules
#print axioms ATG.A.Network.rect_rules

#check ATG.A.Network.mix
#print ATG.A.Network.mix
#print axioms ATG.A.Network.mix

#check ATG.A.Network.mix_eval
#print ATG.A.Network.mix_eval
#print axioms ATG.A.Network.mix_eval

#check ATG.A.Network.mix_inverse
#print ATG.A.Network.mix_inverse
#print axioms ATG.A.Network.mix_inverse

#check ATG.A.Network.rect_basis
#print ATG.A.Network.rect_basis
#print axioms ATG.A.Network.rect_basis

#check ATG.A.Network.rect_code
#print ATG.A.Network.rect_code
#print axioms ATG.A.Network.rect_code

#check ATG.A.Network.calibrated_code
#print ATG.A.Network.calibrated_code
#print axioms ATG.A.Network.calibrated_code

#check ATG.A.Network.calibration
#print ATG.A.Network.calibration
#print axioms ATG.A.Network.calibration

#check ATG.A.Network.calibration_law
#print ATG.A.Network.calibration_law
#print axioms ATG.A.Network.calibration_law

#check ATG.A.Network.calibrated_codes
#print ATG.A.Network.calibrated_codes
#print axioms ATG.A.Network.calibrated_codes

#check ATG.A.Network.raw_pair
#print ATG.A.Network.raw_pair
#print axioms ATG.A.Network.raw_pair

#check ATG.A.Network.paired
#print ATG.A.Network.paired
#print axioms ATG.A.Network.paired

#check ATG.A.Network.ordinary_excess
#print ATG.A.Network.ordinary_excess
#print axioms ATG.A.Network.ordinary_excess

#check ATG.A.Network.Ordinary
#print ATG.A.Network.Ordinary
#print axioms ATG.A.Network.Ordinary

#check ATG.A.Network.ordinary_rules
#print ATG.A.Network.ordinary_rules
#print axioms ATG.A.Network.ordinary_rules

#check ATG.A.Network.ordinary_excess_of
#print ATG.A.Network.ordinary_excess_of
#print axioms ATG.A.Network.ordinary_excess_of

#check ATG.A.Network.ordinary_high_direction
#print ATG.A.Network.ordinary_high_direction
#print axioms ATG.A.Network.ordinary_high_direction

#check ATG.A.Network.ordinary_band
#print ATG.A.Network.ordinary_band
#print axioms ATG.A.Network.ordinary_band

#check ATG.A.Network.OrdinarySeparation
#print ATG.A.Network.OrdinarySeparation
#print axioms ATG.A.Network.OrdinarySeparation

#check ATG.A.Network.ordinary_gap
#print ATG.A.Network.ordinary_gap
#print axioms ATG.A.Network.ordinary_gap

#check ATG.A.Network.ordinary_unbounded
#print ATG.A.Network.ordinary_unbounded
#print axioms ATG.A.Network.ordinary_unbounded

#check ATG.A.Network.ordinary_five_bits
#print ATG.A.Network.ordinary_five_bits
#print axioms ATG.A.Network.ordinary_five_bits

#check ATG.A.Network.no_ordinary_extension
#print ATG.A.Network.no_ordinary_extension
#print axioms ATG.A.Network.no_ordinary_extension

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

#check ATG.A.quantum_no_gap
#print ATG.A.quantum_no_gap
#print axioms ATG.A.quantum_no_gap

#check ATG.A.two_bases_dimension
#print ATG.A.two_bases_dimension
#print axioms ATG.A.two_bases_dimension

#check ATG.A.quantum_two_bases
#print ATG.A.quantum_two_bases
#print axioms ATG.A.quantum_two_bases

#check ATG.A.no_planar_extension
#print ATG.A.no_planar_extension
#print axioms ATG.A.no_planar_extension

#check ATG.A.Reads
#print ATG.A.Reads
#print axioms ATG.A.Reads

#check ATG.A.ColumnBasis
#print ATG.A.ColumnBasis
#print axioms ATG.A.ColumnBasis

#check ATG.A.some_basis
#print ATG.A.some_basis
#print axioms ATG.A.some_basis

#check ATG.A.add_column
#print ATG.A.add_column
#print axioms ATG.A.add_column

#check ATG.A.pivot_basis
#print ATG.A.pivot_basis
#print axioms ATG.A.pivot_basis

#check ATG.A.recover_columns
#print ATG.A.recover_columns
#print axioms ATG.A.recover_columns

#check ATG.A.Distribution
#print ATG.A.Distribution
#print axioms ATG.A.Distribution

#check ATG.A.loadAt
#print ATG.A.loadAt
#print axioms ATG.A.loadAt

#check ATG.A.basePolytope
#print ATG.A.basePolytope
#print axioms ATG.A.basePolytope

#check ATG.A.objective
#print ATG.A.objective
#print axioms ATG.A.objective

#check ATG.A.OptimalMix
#print ATG.A.OptimalMix
#print axioms ATG.A.OptimalMix

#check ATG.A.active_basis
#print ATG.A.active_basis
#print axioms ATG.A.active_basis

#check ATG.A.positive_load
#print ATG.A.positive_load
#print axioms ATG.A.positive_load

#check ATG.A.load_nonneg
#print ATG.A.load_nonneg
#print axioms ATG.A.load_nonneg

#check ATG.A.optimal_exists
#print ATG.A.optimal_exists
#print axioms ATG.A.optimal_exists

#check ATG.A.transfer_strict
#print ATG.A.transfer_strict
#print axioms ATG.A.transfer_strict

#check ATG.A.optimal_exchange
#print ATG.A.optimal_exchange
#print axioms ATG.A.optimal_exchange

#check ATG.A.triangular
#print ATG.A.triangular
#print axioms ATG.A.triangular

#check ATG.A.colRank
#print ATG.A.colRank
#print axioms ATG.A.colRank

#check ATG.A.levelSet
#print ATG.A.levelSet
#print axioms ATG.A.levelSet

#check ATG.A.belowSet
#print ATG.A.belowSet
#print axioms ATG.A.belowSet

#check ATG.A.throughSet
#print ATG.A.throughSet
#print axioms ATG.A.throughSet

#check ATG.A.levelRank
#print ATG.A.levelRank
#print axioms ATG.A.levelRank

#check ATG.A.coeff_recovery
#print ATG.A.coeff_recovery
#print axioms ATG.A.coeff_recovery

#check ATG.A.rank_lower
#print ATG.A.rank_lower
#print axioms ATG.A.rank_lower

#check ATG.A.saturated
#print ATG.A.saturated
#print axioms ATG.A.saturated

#check ATG.A.prefix_load
#print ATG.A.prefix_load
#print axioms ATG.A.prefix_load

#check ATG.A.level_size
#print ATG.A.level_size
#print axioms ATG.A.level_size

#check ATG.A.principal_value
#print ATG.A.principal_value
#print axioms ATG.A.principal_value

#check ATG.A.coords
#print ATG.A.coords
#print axioms ATG.A.coords

#check ATG.A.graded
#print ATG.A.graded
#print axioms ATG.A.graded

#check ATG.A.coords_value
#print ATG.A.coords_value
#print axioms ATG.A.coords_value

#check ATG.A.coords_support
#print ATG.A.coords_support
#print axioms ATG.A.coords_support

#check ATG.A.read_level
#print ATG.A.read_level
#print axioms ATG.A.read_level

#check ATG.A.grade_bound
#print ATG.A.grade_bound
#print axioms ATG.A.grade_bound

#check ATG.A.splitLeg
#print ATG.A.splitLeg
#print axioms ATG.A.splitLeg

#check ATG.A.grade_add
#print ATG.A.grade_add
#print axioms ATG.A.grade_add

#check ATG.A.total_grade
#print ATG.A.total_grade
#print axioms ATG.A.total_grade

#check ATG.A.markList
#print ATG.A.markList
#print axioms ATG.A.markList

#check ATG.A.mark_restrict
#print ATG.A.mark_restrict
#print axioms ATG.A.mark_restrict

#check ATG.A.decode_marked
#print ATG.A.decode_marked
#print axioms ATG.A.decode_marked

#check ATG.A.repeatedList
#print ATG.A.repeatedList
#print axioms ATG.A.repeatedList

#check ATG.A.repeat_restrict
#print ATG.A.repeat_restrict
#print axioms ATG.A.repeat_restrict

#check ATG.A.cover_bound
#print ATG.A.cover_bound
#print axioms ATG.A.cover_bound

#check ATG.A.round_bases
#print ATG.A.round_bases
#print axioms ATG.A.round_bases

#check ATG.A.round_limit
#print ATG.A.round_limit
#print axioms ATG.A.round_limit

#check ATG.A.lower_level
#print ATG.A.lower_level
#print axioms ATG.A.lower_level

#check ATG.A.weighted_lower
#print ATG.A.weighted_lower
#print axioms ATG.A.weighted_lower

#check ATG.A.entropyNat
#print ATG.A.entropyNat
#print axioms ATG.A.entropyNat

#check ATG.A.rowSum
#print ATG.A.rowSum
#print axioms ATG.A.rowSum

#check ATG.A.colSum
#print ATG.A.colSum
#print axioms ATG.A.colSum

#check ATG.A.SingletonData
#print ATG.A.SingletonData
#print axioms ATG.A.SingletonData

#check ATG.A.SingletonExistence
#print ATG.A.SingletonExistence
#print axioms ATG.A.SingletonExistence

#check ATG.A.singleton_weighted
#print ATG.A.singleton_weighted
#print axioms ATG.A.singleton_weighted

#check ATG.A.gibbs_term
#print ATG.A.gibbs_term
#print axioms ATG.A.gibbs_term

#check ATG.A.gibbs
#print ATG.A.gibbs
#print axioms ATG.A.gibbs

#check ATG.A.support_entropy
#print ATG.A.support_entropy
#print axioms ATG.A.support_entropy

#check ATG.A.rowWeight
#print ATG.A.rowWeight
#print axioms ATG.A.rowWeight

#check ATG.A.row_total
#print ATG.A.row_total
#print axioms ATG.A.row_total

#check ATG.A.weighted_upper
#print ATG.A.weighted_upper
#print axioms ATG.A.weighted_upper

#check ATG.A.zero_load
#print ATG.A.zero_load
#print axioms ATG.A.zero_load

#check ATG.A.density_step
#print ATG.A.density_step
#print axioms ATG.A.density_step

#check ATG.A.DenseList
#print ATG.A.DenseList
#print axioms ATG.A.DenseList

#check ATG.A.dense_iff
#print ATG.A.dense_iff
#print axioms ATG.A.dense_iff

#check ATG.A.dense_dimension
#print ATG.A.dense_dimension
#print axioms ATG.A.dense_dimension

#check ATG.A.weightedRange
#print ATG.A.weightedRange
#print axioms ATG.A.weightedRange

#check ATG.A.column_minimum
#print ATG.A.column_minimum
#print axioms ATG.A.column_minimum

#check ATG.A.CVZ.Prob
#print ATG.A.CVZ.Prob
#print axioms ATG.A.CVZ.Prob

#check ATG.A.CVZ.Prob.nonempty
#print ATG.A.CVZ.Prob.nonempty
#print axioms ATG.A.CVZ.Prob.nonempty

#check ATG.A.CVZ.Prob.one
#print ATG.A.CVZ.Prob.one
#print axioms ATG.A.CVZ.Prob.one

#check ATG.A.CVZ.Prob.entropy_nonneg
#print ATG.A.CVZ.Prob.entropy_nonneg
#print axioms ATG.A.CVZ.Prob.entropy_nonneg

#check ATG.A.CVZ.Prob.entropy_le
#print ATG.A.CVZ.Prob.entropy_le
#print axioms ATG.A.CVZ.Prob.entropy_le

#check ATG.A.CVZ.independent
#print ATG.A.CVZ.independent
#print axioms ATG.A.CVZ.independent

#check ATG.A.CVZ.Prob.independent
#print ATG.A.CVZ.Prob.independent
#print axioms ATG.A.CVZ.Prob.independent

#check ATG.A.CVZ.log_term
#print ATG.A.CVZ.log_term
#print axioms ATG.A.CVZ.log_term

#check ATG.A.CVZ.entropy_independent
#print ATG.A.CVZ.entropy_independent
#print axioms ATG.A.CVZ.entropy_independent

#check ATG.A.CVZ.mixture
#print ATG.A.CVZ.mixture
#print axioms ATG.A.CVZ.mixture

#check ATG.A.CVZ.Prob.mixture
#print ATG.A.CVZ.Prob.mixture
#print axioms ATG.A.CVZ.Prob.mixture

#check ATG.A.CVZ.entropy_mixture
#print ATG.A.CVZ.entropy_mixture
#print axioms ATG.A.CVZ.entropy_mixture

#check ATG.A.CVZ.entropy_uniform
#print ATG.A.CVZ.entropy_uniform
#print axioms ATG.A.CVZ.entropy_uniform

#check ATG.A.CVZ.cycle
#print ATG.A.CVZ.cycle
#print axioms ATG.A.CVZ.cycle

#check ATG.A.CVZ.rowGram
#print ATG.A.CVZ.rowGram
#print axioms ATG.A.CVZ.rowGram

#check ATG.A.CVZ.Rows
#print ATG.A.CVZ.Rows
#print axioms ATG.A.CVZ.Rows

#check ATG.A.CVZ.State
#print ATG.A.CVZ.State
#print axioms ATG.A.CVZ.State

#check ATG.A.CVZ.State.cycle
#print ATG.A.CVZ.State.cycle
#print axioms ATG.A.CVZ.State.cycle

#check ATG.A.CVZ.State.nonzero
#print ATG.A.CVZ.State.nonzero
#print axioms ATG.A.CVZ.State.nonzero

#check ATG.A.CVZ.reach
#print ATG.A.CVZ.reach
#print axioms ATG.A.CVZ.reach

#check ATG.A.CVZ.reach.refl
#print ATG.A.CVZ.reach.refl
#print axioms ATG.A.CVZ.reach.refl

#check ATG.A.CVZ.compose_sum
#print ATG.A.CVZ.compose_sum
#print axioms ATG.A.CVZ.compose_sum

#check ATG.A.CVZ.interchange
#print ATG.A.CVZ.interchange
#print axioms ATG.A.CVZ.interchange

#check ATG.A.CVZ.local_comp
#print ATG.A.CVZ.local_comp
#print axioms ATG.A.CVZ.local_comp

#check ATG.A.CVZ.reach.trans
#print ATG.A.CVZ.reach.trans
#print axioms ATG.A.CVZ.reach.trans

#check ATG.A.CVZ.reach.scale
#print ATG.A.CVZ.reach.scale
#print axioms ATG.A.CVZ.reach.scale

#check ATG.A.CVZ.sum_product
#print ATG.A.CVZ.sum_product
#print axioms ATG.A.CVZ.sum_product

#check ATG.A.CVZ.contract_product
#print ATG.A.CVZ.contract_product
#print axioms ATG.A.CVZ.contract_product

#check ATG.A.CVZ.reach.product
#print ATG.A.CVZ.reach.product
#print axioms ATG.A.CVZ.reach.product

#check ATG.A.CVZ.rowGram_product
#print ATG.A.CVZ.rowGram_product
#print axioms ATG.A.CVZ.rowGram_product

#check ATG.A.CVZ.Rows.product
#print ATG.A.CVZ.Rows.product
#print axioms ATG.A.CVZ.Rows.product

#check ATG.A.CVZ.State.product
#print ATG.A.CVZ.State.product
#print axioms ATG.A.CVZ.State.product

#check ATG.A.CVZ.blocks
#print ATG.A.CVZ.blocks
#print axioms ATG.A.CVZ.blocks

#check ATG.A.CVZ.reach.direct
#print ATG.A.CVZ.reach.direct
#print axioms ATG.A.CVZ.reach.direct

#check ATG.A.CVZ.blend
#print ATG.A.CVZ.blend
#print axioms ATG.A.CVZ.blend

#check ATG.A.CVZ.cycle_blend
#print ATG.A.CVZ.cycle_blend
#print axioms ATG.A.CVZ.cycle_blend

#check ATG.A.CVZ.rowGram_scale
#print ATG.A.CVZ.rowGram_scale
#print axioms ATG.A.CVZ.rowGram_scale

#check ATG.A.CVZ.Rows.blend
#print ATG.A.CVZ.Rows.blend
#print axioms ATG.A.CVZ.Rows.blend

#check ATG.A.CVZ.State.blend
#print ATG.A.CVZ.State.blend
#print axioms ATG.A.CVZ.State.blend

#check ATG.A.CVZ.score
#print ATG.A.CVZ.score
#print axioms ATG.A.CVZ.score

#check ATG.A.CVZ.samples
#print ATG.A.CVZ.samples
#print axioms ATG.A.CVZ.samples

#check ATG.A.CVZ.quantum
#print ATG.A.CVZ.quantum
#print axioms ATG.A.CVZ.quantum

#check ATG.A.CVZ.sample
#print ATG.A.CVZ.sample
#print axioms ATG.A.CVZ.sample

#check ATG.A.CVZ.sample_zero
#print ATG.A.CVZ.sample_zero
#print axioms ATG.A.CVZ.sample_zero

#check ATG.A.CVZ.sample_nonneg
#print ATG.A.CVZ.sample_nonneg
#print axioms ATG.A.CVZ.sample_nonneg

#check ATG.A.CVZ.sample_le
#print ATG.A.CVZ.sample_le
#print axioms ATG.A.CVZ.sample_le

#check ATG.A.CVZ.samples_zero
#print ATG.A.CVZ.samples_zero
#print axioms ATG.A.CVZ.samples_zero

#check ATG.A.CVZ.quantum_zero
#print ATG.A.CVZ.quantum_zero
#print axioms ATG.A.CVZ.quantum_zero

#check ATG.A.CVZ.sample_mul
#print ATG.A.CVZ.sample_mul
#print axioms ATG.A.CVZ.sample_mul

#check ATG.A.CVZ.sample_inl
#print ATG.A.CVZ.sample_inl
#print axioms ATG.A.CVZ.sample_inl

#check ATG.A.CVZ.sample_inr
#print ATG.A.CVZ.sample_inr
#print axioms ATG.A.CVZ.sample_inr

#check ATG.A.CVZ.sample_add
#print ATG.A.CVZ.sample_add
#print axioms ATG.A.CVZ.sample_add

#check ATG.A.CVZ.extend
#print ATG.A.CVZ.extend
#print axioms ATG.A.CVZ.extend

#check ATG.A.CVZ.Prob.extend
#print ATG.A.CVZ.Prob.extend
#print axioms ATG.A.CVZ.Prob.extend

#check ATG.A.CVZ.Isometric
#print ATG.A.CVZ.Isometric
#print axioms ATG.A.CVZ.Isometric

#check ATG.A.CVZ.weights
#print ATG.A.CVZ.weights
#print axioms ATG.A.CVZ.weights

#check ATG.A.CVZ.weights_nonneg
#print ATG.A.CVZ.weights_nonneg
#print axioms ATG.A.CVZ.weights_nonneg

#check ATG.A.CVZ.weights_total
#print ATG.A.CVZ.weights_total
#print axioms ATG.A.CVZ.weights_total

#check ATG.A.CVZ.frame
#print ATG.A.CVZ.frame
#print axioms ATG.A.CVZ.frame

#check ATG.A.CVZ.frame_isometric
#print ATG.A.CVZ.frame_isometric
#print axioms ATG.A.CVZ.frame_isometric

#check ATG.A.CVZ.frame_row
#print ATG.A.CVZ.frame_row
#print axioms ATG.A.CVZ.frame_row

#check ATG.A.CVZ.compose
#print ATG.A.CVZ.compose
#print axioms ATG.A.CVZ.compose

#check ATG.A.CVZ.weighted_qr
#print ATG.A.CVZ.weighted_qr
#print axioms ATG.A.CVZ.weighted_qr

#check ATG.A.CVZ.push
#print ATG.A.CVZ.push
#print axioms ATG.A.CVZ.push

#check ATG.A.CVZ.Prob.push
#print ATG.A.CVZ.Prob.push
#print axioms ATG.A.CVZ.Prob.push

#check ATG.A.CVZ.push_entropy
#print ATG.A.CVZ.push_entropy
#print axioms ATG.A.CVZ.push_entropy

#check ATG.A.CVZ.move
#print ATG.A.CVZ.move
#print axioms ATG.A.CVZ.move

#check ATG.A.CVZ.diag
#print ATG.A.CVZ.diag
#print axioms ATG.A.CVZ.diag

#check ATG.A.CVZ.diag_eq
#print ATG.A.CVZ.diag_eq
#print axioms ATG.A.CVZ.diag_eq

#check ATG.A.CVZ.inner_move
#print ATG.A.CVZ.inner_move
#print axioms ATG.A.CVZ.inner_move

#check ATG.A.CVZ.Rows.diag
#print ATG.A.CVZ.Rows.diag
#print axioms ATG.A.CVZ.Rows.diag

#check ATG.A.CVZ.Isometric.dot
#print ATG.A.CVZ.Isometric.dot
#print axioms ATG.A.CVZ.Isometric.dot

#check ATG.A.CVZ.preserve_second
#print ATG.A.CVZ.preserve_second
#print axioms ATG.A.CVZ.preserve_second

#check ATG.A.CVZ.preserve_third
#print ATG.A.CVZ.preserve_third
#print axioms ATG.A.CVZ.preserve_third

#check ATG.A.CVZ.local_cycle
#print ATG.A.CVZ.local_cycle
#print axioms ATG.A.CVZ.local_cycle

#check ATG.A.CVZ.diag_local
#print ATG.A.CVZ.diag_local
#print axioms ATG.A.CVZ.diag_local

#check ATG.A.CVZ.Cover
#print ATG.A.CVZ.Cover
#print axioms ATG.A.CVZ.Cover

#check ATG.A.CVZ.Cover.rotate
#print ATG.A.CVZ.Cover.rotate
#print axioms ATG.A.CVZ.Cover.rotate

#check ATG.A.CVZ.Cover.map
#print ATG.A.CVZ.Cover.map
#print axioms ATG.A.CVZ.Cover.map

#check ATG.A.CVZ.Cover.gibbs
#print ATG.A.CVZ.Cover.gibbs
#print axioms ATG.A.CVZ.Cover.gibbs

#check ATG.A.CVZ.Cover.score_le
#print ATG.A.CVZ.Cover.score_le
#print axioms ATG.A.CVZ.Cover.score_le

#check ATG.A.CVZ.Cover.sample_le
#print ATG.A.CVZ.Cover.sample_le
#print axioms ATG.A.CVZ.Cover.sample_le

#check ATG.A.CVZ.Cover.quantum_le
#print ATG.A.CVZ.Cover.quantum_le
#print axioms ATG.A.CVZ.Cover.quantum_le

#check ATG.A.CVZ.uniform
#print ATG.A.CVZ.uniform
#print axioms ATG.A.CVZ.uniform

#check ATG.A.CVZ.prob_uniform
#print ATG.A.CVZ.prob_uniform
#print axioms ATG.A.CVZ.prob_uniform

#check ATG.A.CVZ.dimension_cover
#print ATG.A.CVZ.dimension_cover
#print axioms ATG.A.CVZ.dimension_cover

#check ATG.A.CVZ.nonempty_of_ne
#print ATG.A.CVZ.nonempty_of_ne
#print axioms ATG.A.CVZ.nonempty_of_ne

#check ATG.A.CVZ.samples_bdd
#print ATG.A.CVZ.samples_bdd
#print axioms ATG.A.CVZ.samples_bdd

#check ATG.A.CVZ.quantum_lub
#print ATG.A.CVZ.quantum_lub
#print axioms ATG.A.CVZ.quantum_lub

#check ATG.A.CVZ.quantum_nonneg
#print ATG.A.CVZ.quantum_nonneg
#print axioms ATG.A.CVZ.quantum_nonneg

#check ATG.A.CVZ.quantum_mono
#print ATG.A.CVZ.quantum_mono
#print axioms ATG.A.CVZ.quantum_mono

#check ATG.A.CVZ.quantum_monotone
#print ATG.A.CVZ.quantum_monotone
#print axioms ATG.A.CVZ.quantum_monotone

#check ATG.A.CVZ.quantum_product_le
#print ATG.A.CVZ.quantum_product_le
#print axioms ATG.A.CVZ.quantum_product_le

#check ATG.A.CVZ.quantum_sum_le
#print ATG.A.CVZ.quantum_sum_le
#print axioms ATG.A.CVZ.quantum_sum_le

#check ATG.A.CVZ.quantum_dimension
#print ATG.A.CVZ.quantum_dimension
#print axioms ATG.A.CVZ.quantum_dimension

#check ATG.A.CVZ.mass
#print ATG.A.CVZ.mass
#print axioms ATG.A.CVZ.mass

#check ATG.A.CVZ.mass_cycle
#print ATG.A.CVZ.mass_cycle
#print axioms ATG.A.CVZ.mass_cycle

#check ATG.A.CVZ.scalar_mass
#print ATG.A.CVZ.scalar_mass
#print axioms ATG.A.CVZ.scalar_mass

#check ATG.A.CVZ.scalar_state
#print ATG.A.CVZ.scalar_state
#print axioms ATG.A.CVZ.scalar_state

#check ATG.A.CVZ.quantum_mixed
#print ATG.A.CVZ.quantum_mixed
#print axioms ATG.A.CVZ.quantum_mixed

#check ATG.A.CVZ.Subprob
#print ATG.A.CVZ.Subprob
#print axioms ATG.A.CVZ.Subprob

#check ATG.A.CVZ.Prob.sub
#print ATG.A.CVZ.Prob.sub
#print axioms ATG.A.CVZ.Prob.sub

#check ATG.A.CVZ.Subprob.one
#print ATG.A.CVZ.Subprob.one
#print axioms ATG.A.CVZ.Subprob.one

#check ATG.A.CVZ.root
#print ATG.A.CVZ.root
#print axioms ATG.A.CVZ.root

#check ATG.A.CVZ.root_nonneg
#print ATG.A.CVZ.root_nonneg
#print axioms ATG.A.CVZ.root_nonneg

#check ATG.A.CVZ.root_pow
#print ATG.A.CVZ.root_pow
#print axioms ATG.A.CVZ.root_pow

#check ATG.A.CVZ.root_pow'
#print ATG.A.CVZ.root_pow'
#print axioms ATG.A.CVZ.root_pow'

#check ATG.A.CVZ.root_bound
#print ATG.A.CVZ.root_bound
#print axioms ATG.A.CVZ.root_bound

#check ATG.A.CVZ.row_balance
#print ATG.A.CVZ.row_balance
#print axioms ATG.A.CVZ.row_balance

#check ATG.A.CVZ.stretch
#print ATG.A.CVZ.stretch
#print axioms ATG.A.CVZ.stretch

#check ATG.A.CVZ.move_comp
#print ATG.A.CVZ.move_comp
#print axioms ATG.A.CVZ.move_comp

#check ATG.A.CVZ.move_identity
#print ATG.A.CVZ.move_identity
#print axioms ATG.A.CVZ.move_identity

#check ATG.A.CVZ.diag_nonneg
#print ATG.A.CVZ.diag_nonneg
#print axioms ATG.A.CVZ.diag_nonneg

#check ATG.A.CVZ.mass_nonneg
#print ATG.A.CVZ.mass_nonneg
#print axioms ATG.A.CVZ.mass_nonneg

#check ATG.A.CVZ.normSq_le_diag
#print ATG.A.CVZ.normSq_le_diag
#print axioms ATG.A.CVZ.normSq_le_diag

#check ATG.A.CVZ.normSq_le_mass
#print ATG.A.CVZ.normSq_le_mass
#print axioms ATG.A.CVZ.normSq_le_mass

#check ATG.A.CVZ.row_vanish
#print ATG.A.CVZ.row_vanish
#print axioms ATG.A.CVZ.row_vanish

#check ATG.A.CVZ.mass_pos
#print ATG.A.CVZ.mass_pos
#print axioms ATG.A.CVZ.mass_pos

#check ATG.A.CVZ.rowGram_stretch
#print ATG.A.CVZ.rowGram_stretch
#print axioms ATG.A.CVZ.rowGram_stretch

#check ATG.A.CVZ.diag_stretch
#print ATG.A.CVZ.diag_stretch
#print axioms ATG.A.CVZ.diag_stretch

#check ATG.A.CVZ.unitary_columns
#print ATG.A.CVZ.unitary_columns
#print axioms ATG.A.CVZ.unitary_columns

#check ATG.A.CVZ.unitary_rows
#print ATG.A.CVZ.unitary_rows
#print axioms ATG.A.CVZ.unitary_rows

#check ATG.A.CVZ.unitary_weights
#print ATG.A.CVZ.unitary_weights
#print axioms ATG.A.CVZ.unitary_weights

#check ATG.A.CVZ.move_mul
#print ATG.A.CVZ.move_mul
#print axioms ATG.A.CVZ.move_mul

#check ATG.A.CVZ.move_one
#print ATG.A.CVZ.move_one
#print axioms ATG.A.CVZ.move_one

#check ATG.A.CVZ.move_inv
#print ATG.A.CVZ.move_inv
#print axioms ATG.A.CVZ.move_inv

#check ATG.A.CVZ.compact_rotations
#print ATG.A.CVZ.compact_rotations
#print axioms ATG.A.CVZ.compact_rotations

#check ATG.A.CVZ.rotationCompact
#print ATG.A.CVZ.rotationCompact
#print axioms ATG.A.CVZ.rotationCompact

#check ATG.A.CVZ.plane
#print ATG.A.CVZ.plane
#print axioms ATG.A.CVZ.plane

#check ATG.A.CVZ.plane_dot
#print ATG.A.CVZ.plane_dot
#print axioms ATG.A.CVZ.plane_dot

#check ATG.A.CVZ.plane_unitary
#print ATG.A.CVZ.plane_unitary
#print axioms ATG.A.CVZ.plane_unitary

#check ATG.A.CVZ.plane_away
#print ATG.A.CVZ.plane_away
#print axioms ATG.A.CVZ.plane_away

#check ATG.A.CVZ.plane_improve
#print ATG.A.CVZ.plane_improve
#print axioms ATG.A.CVZ.plane_improve

#check ATG.A.CVZ.plane_exists
#print ATG.A.CVZ.plane_exists
#print axioms ATG.A.CVZ.plane_exists

#check ATG.A.CVZ.move_mass
#print ATG.A.CVZ.move_mass
#print axioms ATG.A.CVZ.move_mass

#check ATG.A.CVZ.concentration
#print ATG.A.CVZ.concentration
#print axioms ATG.A.CVZ.concentration

#check ATG.A.CVZ.strict_concentration
#print ATG.A.CVZ.strict_concentration
#print axioms ATG.A.CVZ.strict_concentration

#check ATG.A.CVZ.continuous_entry
#print ATG.A.CVZ.continuous_entry
#print axioms ATG.A.CVZ.continuous_entry

#check ATG.A.CVZ.diagonalize
#print ATG.A.CVZ.diagonalize
#print axioms ATG.A.CVZ.diagonalize

#check ATG.A.CVZ.Simplex
#print ATG.A.CVZ.Simplex
#print axioms ATG.A.CVZ.Simplex

#check ATG.A.CVZ.compact_subprob
#print ATG.A.CVZ.compact_subprob
#print axioms ATG.A.CVZ.compact_subprob

#check ATG.A.CVZ.simplexCompact
#print ATG.A.CVZ.simplexCompact
#print axioms ATG.A.CVZ.simplexCompact

#check ATG.A.CVZ.continuous_mass
#print ATG.A.CVZ.continuous_mass
#print axioms ATG.A.CVZ.continuous_mass

#check ATG.A.CVZ.compact_mass
#print ATG.A.CVZ.compact_mass
#print axioms ATG.A.CVZ.compact_mass

#check ATG.A.CVZ.dilate
#print ATG.A.CVZ.dilate
#print axioms ATG.A.CVZ.dilate

#check ATG.A.CVZ.Frame
#print ATG.A.CVZ.Frame
#print axioms ATG.A.CVZ.Frame

#check ATG.A.CVZ.Parameters
#print ATG.A.CVZ.Parameters
#print axioms ATG.A.CVZ.Parameters

#check ATG.A.CVZ.Matches
#print ATG.A.CVZ.Matches
#print axioms ATG.A.CVZ.Matches

#check ATG.A.CVZ.closed_matches
#print ATG.A.CVZ.closed_matches
#print axioms ATG.A.CVZ.closed_matches

#check ATG.A.CVZ.initial_match
#print ATG.A.CVZ.initial_match
#print axioms ATG.A.CVZ.initial_match

#check ATG.A.CVZ.minimum_match
#print ATG.A.CVZ.minimum_match
#print axioms ATG.A.CVZ.minimum_match

#check ATG.A.CVZ.factor_axis
#print ATG.A.CVZ.factor_axis
#print axioms ATG.A.CVZ.factor_axis

#check ATG.A.CVZ.MinimalAxis
#print ATG.A.CVZ.MinimalAxis
#print axioms ATG.A.CVZ.MinimalAxis

#check ATG.A.CVZ.spectral_row
#print ATG.A.CVZ.spectral_row
#print axioms ATG.A.CVZ.spectral_row

#check ATG.A.CVZ.spectral_cross
#print ATG.A.CVZ.spectral_cross
#print axioms ATG.A.CVZ.spectral_cross

#check ATG.A.CVZ.minimal_axis_state
#print ATG.A.CVZ.minimal_axis_state
#print axioms ATG.A.CVZ.minimal_axis_state

#check ATG.A.CVZ.dilate_cycle
#print ATG.A.CVZ.dilate_cycle
#print axioms ATG.A.CVZ.dilate_cycle

#check ATG.A.CVZ.dilate_scale
#print ATG.A.CVZ.dilate_scale
#print axioms ATG.A.CVZ.dilate_scale

#check ATG.A.CVZ.mass_scale
#print ATG.A.CVZ.mass_scale
#print axioms ATG.A.CVZ.mass_scale

#check ATG.A.CVZ.local_scale
#print ATG.A.CVZ.local_scale
#print axioms ATG.A.CVZ.local_scale

#check ATG.A.CVZ.local_mul
#print ATG.A.CVZ.local_mul
#print axioms ATG.A.CVZ.local_mul

#check ATG.A.CVZ.local_one
#print ATG.A.CVZ.local_one
#print axioms ATG.A.CVZ.local_one

#check ATG.A.CVZ.unitary_inverse
#print ATG.A.CVZ.unitary_inverse
#print axioms ATG.A.CVZ.unitary_inverse

#check ATG.A.CVZ.Optimal
#print ATG.A.CVZ.Optimal
#print axioms ATG.A.CVZ.Optimal

#check ATG.A.CVZ.Optimal.rotate
#print ATG.A.CVZ.Optimal.rotate
#print axioms ATG.A.CVZ.Optimal.rotate

#check ATG.A.CVZ.Optimal.normalize
#print ATG.A.CVZ.Optimal.normalize
#print axioms ATG.A.CVZ.Optimal.normalize

#check ATG.A.CVZ.Optimal.axis
#print ATG.A.CVZ.Optimal.axis
#print axioms ATG.A.CVZ.Optimal.axis

#check ATG.A.CVZ.Optimal.state
#print ATG.A.CVZ.Optimal.state
#print axioms ATG.A.CVZ.Optimal.state

#check ATG.A.CVZ.exists_optimal
#print ATG.A.CVZ.exists_optimal
#print axioms ATG.A.CVZ.exists_optimal

#check ATG.A.CVZ.Rows.diag_eq
#print ATG.A.CVZ.Rows.diag_eq
#print axioms ATG.A.CVZ.Rows.diag_eq

#check ATG.A.CVZ.State.mass_eq
#print ATG.A.CVZ.State.mass_eq
#print axioms ATG.A.CVZ.State.mass_eq

#check ATG.A.CVZ.State.support
#print ATG.A.CVZ.State.support
#print axioms ATG.A.CVZ.State.support

#check ATG.A.CVZ.State.restore
#print ATG.A.CVZ.State.restore
#print axioms ATG.A.CVZ.State.restore

#check ATG.A.CVZ.scaled_normSq
#print ATG.A.CVZ.scaled_normSq
#print axioms ATG.A.CVZ.scaled_normSq

#check ATG.A.CVZ.local_mass
#print ATG.A.CVZ.local_mass
#print axioms ATG.A.CVZ.local_mass

#check ATG.A.CVZ.entropy_mass
#print ATG.A.CVZ.entropy_mass
#print axioms ATG.A.CVZ.entropy_mass

#check ATG.A.CVZ.Orbit
#print ATG.A.CVZ.Orbit
#print axioms ATG.A.CVZ.Orbit

#check ATG.A.CVZ.Orbit.reach
#print ATG.A.CVZ.Orbit.reach
#print axioms ATG.A.CVZ.Orbit.reach

#check ATG.A.CVZ.undo
#print ATG.A.CVZ.undo
#print axioms ATG.A.CVZ.undo

#check ATG.A.CVZ.undo_unit
#print ATG.A.CVZ.undo_unit
#print axioms ATG.A.CVZ.undo_unit

#check ATG.A.CVZ.State.orbit
#print ATG.A.CVZ.State.orbit
#print axioms ATG.A.CVZ.State.orbit

#check ATG.A.CVZ.orbitSamples
#print ATG.A.CVZ.orbitSamples
#print axioms ATG.A.CVZ.orbitSamples

#check ATG.A.CVZ.orbitValue
#print ATG.A.CVZ.orbitValue
#print axioms ATG.A.CVZ.orbitValue

#check ATG.A.CVZ.orbit_subset
#print ATG.A.CVZ.orbit_subset
#print axioms ATG.A.CVZ.orbit_subset

#check ATG.A.CVZ.orbit_le
#print ATG.A.CVZ.orbit_le
#print axioms ATG.A.CVZ.orbit_le

#check ATG.A.CVZ.le_orbit
#print ATG.A.CVZ.le_orbit
#print axioms ATG.A.CVZ.le_orbit

#check ATG.A.CVZ.orbit_pos
#print ATG.A.CVZ.orbit_pos
#print axioms ATG.A.CVZ.orbit_pos

#check ATG.A.CVZ.compact_power
#print ATG.A.CVZ.compact_power
#print axioms ATG.A.CVZ.compact_power

#check ATG.A.CVZ.formatFactor
#print ATG.A.CVZ.formatFactor
#print axioms ATG.A.CVZ.formatFactor

#check ATG.A.CVZ.format_le
#print ATG.A.CVZ.format_le
#print axioms ATG.A.CVZ.format_le

#check ATG.A.CVZ.score_scale
#print ATG.A.CVZ.score_scale
#print axioms ATG.A.CVZ.score_scale

#check ATG.A.CVZ.tilt_bound
#print ATG.A.CVZ.tilt_bound
#print axioms ATG.A.CVZ.tilt_bound

#check ATG.A.CVZ.power_witness
#print ATG.A.CVZ.power_witness
#print axioms ATG.A.CVZ.power_witness

#check ATG.A.CVZ.Distribution
#print ATG.A.CVZ.Distribution
#print axioms ATG.A.CVZ.Distribution

#check ATG.A.CVZ.distributionCompact
#print ATG.A.CVZ.distributionCompact
#print axioms ATG.A.CVZ.distributionCompact

#check ATG.A.CVZ.active
#print ATG.A.CVZ.active
#print axioms ATG.A.CVZ.active

#check ATG.A.CVZ.Prob.active
#print ATG.A.CVZ.Prob.active
#print axioms ATG.A.CVZ.Prob.active

#check ATG.A.CVZ.active_eq
#print ATG.A.CVZ.active_eq
#print axioms ATG.A.CVZ.active_eq

#check ATG.A.CVZ.active_positive
#print ATG.A.CVZ.active_positive
#print axioms ATG.A.CVZ.active_positive

#check ATG.A.CVZ.quantum_pos
#print ATG.A.CVZ.quantum_pos
#print axioms ATG.A.CVZ.quantum_pos

#check ATG.A.CVZ.Probe
#print ATG.A.CVZ.Probe
#print axioms ATG.A.CVZ.Probe

#check ATG.A.CVZ.limiting_basis
#print ATG.A.CVZ.limiting_basis
#print axioms ATG.A.CVZ.limiting_basis

#check ATG.A.CVZ.orbit_cover
#print ATG.A.CVZ.orbit_cover
#print axioms ATG.A.CVZ.orbit_cover

#check ATG.A.CVZ.orbit_value_eq
#print ATG.A.CVZ.orbit_value_eq
#print axioms ATG.A.CVZ.orbit_value_eq

#check ATG.A.CVZ.duality
#print ATG.A.CVZ.duality
#print axioms ATG.A.CVZ.duality

#check ATG.A.CVZ.Marginal
#print ATG.A.CVZ.Marginal
#print axioms ATG.A.CVZ.Marginal

#check ATG.A.CVZ.marginal_exists
#print ATG.A.CVZ.marginal_exists
#print axioms ATG.A.CVZ.marginal_exists

#check ATG.A.CVZ.rowGram_local
#print ATG.A.CVZ.rowGram_local
#print axioms ATG.A.CVZ.rowGram_local

#check ATG.A.CVZ.normalize_rows
#print ATG.A.CVZ.normalize_rows
#print axioms ATG.A.CVZ.normalize_rows

#check ATG.A.CVZ.normalize_marginals
#print ATG.A.CVZ.normalize_marginals
#print axioms ATG.A.CVZ.normalize_marginals

#check ATG.A.CVZ.unit_marginal
#print ATG.A.CVZ.unit_marginal
#print axioms ATG.A.CVZ.unit_marginal

#check ATG.A.CVZ.orbitEntropies
#print ATG.A.CVZ.orbitEntropies
#print axioms ATG.A.CVZ.orbitEntropies

#check ATG.A.CVZ.quantum_formula
#print ATG.A.CVZ.quantum_formula
#print axioms ATG.A.CVZ.quantum_formula

#check ATG.A.CVZ.Cover.product
#print ATG.A.CVZ.Cover.product
#print axioms ATG.A.CVZ.Cover.product

#check ATG.A.CVZ.Cover.direct
#print ATG.A.CVZ.Cover.direct
#print axioms ATG.A.CVZ.Cover.direct

#check ATG.A.CVZ.quantum_multiplicative
#print ATG.A.CVZ.quantum_multiplicative
#print axioms ATG.A.CVZ.quantum_multiplicative

#check ATG.A.CVZ.reach_zero_left
#print ATG.A.CVZ.reach_zero_left
#print axioms ATG.A.CVZ.reach_zero_left

#check ATG.A.CVZ.reach_zero_right
#print ATG.A.CVZ.reach_zero_right
#print axioms ATG.A.CVZ.reach_zero_right

#check ATG.A.CVZ.quantum_additive
#print ATG.A.CVZ.quantum_additive
#print axioms ATG.A.CVZ.quantum_additive

#check ATG.A.CVZ.equal_weight_bound
#print ATG.A.CVZ.equal_weight_bound
#print axioms ATG.A.CVZ.equal_weight_bound

#check ATG.A.CVZ.equal_weight_data
#print ATG.A.CVZ.equal_weight_data
#print axioms ATG.A.CVZ.equal_weight_data

#check ATG.A.CVZ.cost
#print ATG.A.CVZ.cost
#print axioms ATG.A.CVZ.cost

#check ATG.A.CVZ.segment
#print ATG.A.CVZ.segment
#print axioms ATG.A.CVZ.segment

#check ATG.A.CVZ.minorant
#print ATG.A.CVZ.minorant
#print axioms ATG.A.CVZ.minorant

#check ATG.A.CVZ.minorant_zero
#print ATG.A.CVZ.minorant_zero
#print axioms ATG.A.CVZ.minorant_zero

#check ATG.A.CVZ.minorant_deriv
#print ATG.A.CVZ.minorant_deriv
#print axioms ATG.A.CVZ.minorant_deriv

#check ATG.A.CVZ.minorant_le
#print ATG.A.CVZ.minorant_le
#print axioms ATG.A.CVZ.minorant_le

#check ATG.A.CVZ.point
#print ATG.A.CVZ.point
#print axioms ATG.A.CVZ.point

#check ATG.A.CVZ.towards
#print ATG.A.CVZ.towards
#print axioms ATG.A.CVZ.towards

#check ATG.A.CVZ.test
#print ATG.A.CVZ.test
#print axioms ATG.A.CVZ.test

#check ATG.A.CVZ.test_zero
#print ATG.A.CVZ.test_zero
#print axioms ATG.A.CVZ.test_zero

#check ATG.A.CVZ.test_le
#print ATG.A.CVZ.test_le
#print axioms ATG.A.CVZ.test_le

#check ATG.A.CVZ.test_deriv
#print ATG.A.CVZ.test_deriv
#print axioms ATG.A.CVZ.test_deriv

#check ATG.A.CVZ.nonpos_right
#print ATG.A.CVZ.nonpos_right
#print axioms ATG.A.CVZ.nonpos_right

#check ATG.A.CVZ.OnList
#print ATG.A.CVZ.OnList
#print axioms ATG.A.CVZ.OnList

#check ATG.A.CVZ.OnList.rows
#print ATG.A.CVZ.OnList.rows
#print axioms ATG.A.CVZ.OnList.rows

#check ATG.A.CVZ.OnList.cols
#print ATG.A.CVZ.OnList.cols
#print axioms ATG.A.CVZ.OnList.cols

#check ATG.A.CVZ.OnList.one
#print ATG.A.CVZ.OnList.one
#print axioms ATG.A.CVZ.OnList.one

#check ATG.A.CVZ.compact_onList
#print ATG.A.CVZ.compact_onList
#print axioms ATG.A.CVZ.compact_onList

#check ATG.A.CVZ.atom_law
#print ATG.A.CVZ.atom_law
#print axioms ATG.A.CVZ.atom_law

#check ATG.A.CVZ.transfer
#print ATG.A.CVZ.transfer
#print axioms ATG.A.CVZ.transfer

#check ATG.A.CVZ.row_transfer
#print ATG.A.CVZ.row_transfer
#print axioms ATG.A.CVZ.row_transfer

#check ATG.A.CVZ.col_transfer
#print ATG.A.CVZ.col_transfer
#print axioms ATG.A.CVZ.col_transfer

#check ATG.A.CVZ.transfer_law
#print ATG.A.CVZ.transfer_law
#print axioms ATG.A.CVZ.transfer_law

#check ATG.A.CVZ.listScore
#print ATG.A.CVZ.listScore
#print axioms ATG.A.CVZ.listScore

#check ATG.A.CVZ.best_law
#print ATG.A.CVZ.best_law
#print axioms ATG.A.CVZ.best_law

#check ATG.A.CVZ.support_variation
#print ATG.A.CVZ.support_variation
#print axioms ATG.A.CVZ.support_variation

#check ATG.A.CVZ.cost_nonneg
#print ATG.A.CVZ.cost_nonneg
#print axioms ATG.A.CVZ.cost_nonneg

#check ATG.A.CVZ.optimal_cover
#print ATG.A.CVZ.optimal_cover
#print axioms ATG.A.CVZ.optimal_cover

#check ATG.A.CVZ.singleton_data
#print ATG.A.CVZ.singleton_data
#print axioms ATG.A.CVZ.singleton_data

#check ATG.A.CVZ.singleton_existence
#print ATG.A.CVZ.singleton_existence
#print axioms ATG.A.CVZ.singleton_existence

#check ATG.A.tensor_minimum
#print ATG.A.tensor_minimum
#print axioms ATG.A.tensor_minimum

#check ATG.A.tensor_minimum_bits
#print ATG.A.tensor_minimum_bits
#print axioms ATG.A.tensor_minimum_bits

#check ATG.A.singleton_obstruction
#print ATG.A.singleton_obstruction
#print axioms ATG.A.singleton_obstruction

#check ATG.A.no_singleton_plane
#print ATG.A.no_singleton_plane
#print axioms ATG.A.no_singleton_plane

#check ATG.A.quantum_not_ordinary
#print ATG.A.quantum_not_ordinary
#print axioms ATG.A.quantum_not_ordinary

#check ATG.A.quantum_uniform
#print ATG.A.quantum_uniform
#print axioms ATG.A.quantum_uniform

#check ATG.A.quantum_uniform_no_gap
#print ATG.A.quantum_uniform_no_gap
#print axioms ATG.A.quantum_uniform_no_gap

#check ATG.A.minimum_attained
#print ATG.A.minimum_attained
#print axioms ATG.A.minimum_attained

#check ATG.A.same_bases
#print ATG.A.same_bases
#print axioms ATG.A.same_bases

#check ATG.A.minimum_bits
#print ATG.A.minimum_bits
#print axioms ATG.A.minimum_bits

#check ATG.A.parallelExample
#print ATG.A.parallelExample
#print axioms ATG.A.parallelExample

#check ATG.A.parallel_value
#print ATG.A.parallel_value
#print axioms ATG.A.parallel_value

#check ATG.A.optimal_load
#print ATG.A.optimal_load
#print axioms ATG.A.optimal_load

#check ATG.A.valueCurve
#print ATG.A.valueCurve
#print axioms ATG.A.valueCurve

#check ATG.A.curve_load
#print ATG.A.curve_load
#print axioms ATG.A.curve_load

#check ATG.A.positiveLevels
#print ATG.A.positiveLevels
#print axioms ATG.A.positiveLevels

#check ATG.A.level_expansion
#print ATG.A.level_expansion
#print axioms ATG.A.level_expansion

#check ATG.A.moments_unique
#print ATG.A.moments_unique
#print axioms ATG.A.moments_unique

#check ATG.A.curve_recovery
#print ATG.A.curve_recovery
#print axioms ATG.A.curve_recovery

#check ATG.A.sample_count
#print ATG.A.sample_count
#print axioms ATG.A.sample_count

#check ATG.A.full_curve
#print ATG.A.full_curve
#print axioms ATG.A.full_curve

#check ATG.A.no_singleton_extension
#print ATG.A.no_singleton_extension
#print axioms ATG.A.no_singleton_extension

#check ATG.A.labelSupport
#print ATG.A.labelSupport
#print axioms ATG.A.labelSupport

#check ATG.A.mem_labelSupport
#print ATG.A.mem_labelSupport
#print axioms ATG.A.mem_labelSupport

#check ATG.A.onLabels
#print ATG.A.onLabels
#print axioms ATG.A.onLabels

#check ATG.A.onLabels_iff
#print ATG.A.onLabels_iff
#print axioms ATG.A.onLabels_iff

#check ATG.A.support_onLabels
#print ATG.A.support_onLabels
#print axioms ATG.A.support_onLabels

#check ATG.A.dim_onLabels
#print ATG.A.dim_onLabels
#print axioms ATG.A.dim_onLabels

#check ATG.A.columnSpace
#print ATG.A.columnSpace
#print axioms ATG.A.columnSpace

#check ATG.A.arrowSpan
#print ATG.A.arrowSpan
#print axioms ATG.A.arrowSpan

#check ATG.A.arrowSpan_eq
#print ATG.A.arrowSpan_eq
#print axioms ATG.A.arrowSpan_eq

#check ATG.A.columnSpace_dim
#print ATG.A.columnSpace_dim
#print axioms ATG.A.columnSpace_dim

#check ATG.A.imageRank
#print ATG.A.imageRank
#print axioms ATG.A.imageRank

#check ATG.A.imageRank_add
#print ATG.A.imageRank_add
#print axioms ATG.A.imageRank_add

#check ATG.A.label_arrow
#print ATG.A.label_arrow
#print axioms ATG.A.label_arrow

#check ATG.A.remaining_rank
#print ATG.A.remaining_rank
#print axioms ATG.A.remaining_rank

#check ATG.A.level_pair
#print ATG.A.level_pair
#print axioms ATG.A.level_pair

#check ATG.A.largest_equal_subspace
#print ATG.A.largest_equal_subspace
#print axioms ATG.A.largest_equal_subspace

#check ATG.A.level_slope
#print ATG.A.level_slope
#print axioms ATG.A.level_slope

#check ATG.A.decreasing_slopes
#print ATG.A.decreasing_slopes
#print axioms ATG.A.decreasing_slopes

#check ATG.A.coordinate_images
#print ATG.A.coordinate_images
#print axioms ATG.A.coordinate_images

#check ATG.A.semistable_level
#print ATG.A.semistable_level
#print axioms ATG.A.semistable_level

#check ATG.A.interlace_zeros
#print ATG.A.interlace_zeros
#print axioms ATG.A.interlace_zeros

#check ATG.A.distinct_zeros
#print ATG.A.distinct_zeros
#print axioms ATG.A.distinct_zeros

#check ATG.A.probe
#print ATG.A.probe
#print axioms ATG.A.probe

#check ATG.A.probe_sum
#print ATG.A.probe_sum
#print axioms ATG.A.probe_sum

#check ATG.A.probe_continuous
#print ATG.A.probe_continuous
#print axioms ATG.A.probe_continuous

#check ATG.A.probe_value
#print ATG.A.probe_value
#print axioms ATG.A.probe_value

#check ATG.A.probe_zero
#print ATG.A.probe_zero
#print axioms ATG.A.probe_zero

#check ATG.A.probe_one
#print ATG.A.probe_one
#print axioms ATG.A.probe_one

#check ATG.A.SameProfile
#print ATG.A.SameProfile
#print axioms ATG.A.SameProfile

#check ATG.A.sizeDiff
#print ATG.A.sizeDiff
#print axioms ATG.A.sizeDiff

#check ATG.A.disagreements
#print ATG.A.disagreements
#print axioms ATG.A.disagreements

#check ATG.A.disagreement_iff
#print ATG.A.disagreement_iff
#print axioms ATG.A.disagreement_iff

#check ATG.A.level_bounds
#print ATG.A.level_bounds
#print axioms ATG.A.level_bounds

#check ATG.A.disagreement_data
#print ATG.A.disagreement_data
#print axioms ATG.A.disagreement_data

#check ATG.A.probe_difference
#print ATG.A.probe_difference
#print axioms ATG.A.probe_difference

#check ATG.A.arbitrary_recovery
#print ATG.A.arbitrary_recovery
#print axioms ATG.A.arbitrary_recovery

#check ATG.A.any_sample_count
#print ATG.A.any_sample_count
#print axioms ATG.A.any_sample_count

#check ATG.A.rational_uniform
#print ATG.A.rational_uniform
#print axioms ATG.A.rational_uniform

#check ATG.A.read_uniform
#print ATG.A.read_uniform
#print axioms ATG.A.read_uniform

#check ATG.A.Labels
#print ATG.A.Labels
#print axioms ATG.A.Labels

#check ATG.A.part
#print ATG.A.part
#print axioms ATG.A.part

#check ATG.A.sum_parts
#print ATG.A.sum_parts
#print axioms ATG.A.sum_parts

#check ATG.A.part_bound
#print ATG.A.part_bound
#print axioms ATG.A.part_bound

#check ATG.A.read_parts
#print ATG.A.read_parts
#print axioms ATG.A.read_parts

#check ATG.A.basis_parts
#print ATG.A.basis_parts
#print axioms ATG.A.basis_parts

#check ATG.A.block_exchange
#print ATG.A.block_exchange
#print axioms ATG.A.block_exchange

#check ATG.A.block_load
#print ATG.A.block_load
#print axioms ATG.A.block_load

#check ATG.A.realize_blocks
#print ATG.A.realize_blocks
#print axioms ATG.A.realize_blocks

#check ATG.A.probeCoeff
#print ATG.A.probeCoeff
#print axioms ATG.A.probeCoeff

#check ATG.A.probeCoeff_zero
#print ATG.A.probeCoeff_zero
#print axioms ATG.A.probeCoeff_zero

#check ATG.A.probeCoeff_range
#print ATG.A.probeCoeff_range
#print axioms ATG.A.probeCoeff_range

#check ATG.A.probe_product
#print ATG.A.probe_product
#print axioms ATG.A.probe_product

#check ATG.A.parity_sum
#print ATG.A.parity_sum
#print axioms ATG.A.parity_sum

#check ATG.A.common_denominator
#print ATG.A.common_denominator
#print axioms ATG.A.common_denominator

#check ATG.A.prescribed_polynomial
#print ATG.A.prescribed_polynomial
#print axioms ATG.A.prescribed_polynomial

#check ATG.A.realize_levels
#print ATG.A.realize_levels
#print axioms ATG.A.realize_levels

#check ATG.A.geometric_blocks
#print ATG.A.geometric_blocks
#print axioms ATG.A.geometric_blocks

#check ATG.A.rational_collision
#print ATG.A.rational_collision
#print axioms ATG.A.rational_collision

#check ATG.A.loopless_probe
#print ATG.A.loopless_probe
#print axioms ATG.A.loopless_probe

#check ATG.A.collision_endpoints
#print ATG.A.collision_endpoints
#print axioms ATG.A.collision_endpoints

#check ATG.A.roundUp
#print ATG.A.roundUp
#print axioms ATG.A.roundUp

#check ATG.A.roundUp_le
#print ATG.A.roundUp_le
#print axioms ATG.A.roundUp_le

#check ATG.A.le_mul_roundUp
#print ATG.A.le_mul_roundUp
#print axioms ATG.A.le_mul_roundUp

#check ATG.A.sizeThreshold
#print ATG.A.sizeThreshold
#print axioms ATG.A.sizeThreshold

#check ATG.A.third_threshold
#print ATG.A.third_threshold
#print axioms ATG.A.third_threshold

#check ATG.A.padded_block
#print ATG.A.padded_block
#print axioms ATG.A.padded_block

#check ATG.A.matching_powers
#print ATG.A.matching_powers
#print axioms ATG.A.matching_powers

#check ATG.A.threshold_pairs
#print ATG.A.threshold_pairs
#print axioms ATG.A.threshold_pairs

#check ATG.A.threshold_collision
#print ATG.A.threshold_collision
#print axioms ATG.A.threshold_collision

#check ATG.A.eight_columns
#print ATG.A.eight_columns
#print axioms ATG.A.eight_columns

#check ATG.A.radical_field
#print ATG.A.radical_field
#print axioms ATG.A.radical_field

#check ATG.A.integral_norm_floor
#print ATG.A.integral_norm_floor
#print axioms ATG.A.integral_norm_floor

#check ATG.A.norm_product_floor
#print ATG.A.norm_product_floor
#print axioms ATG.A.norm_product_floor

#check ATG.A.radical_norm_bound
#print ATG.A.radical_norm_bound
#print axioms ATG.A.radical_norm_bound

#check ATG.A.rational_norm_bound
#print ATG.A.rational_norm_bound
#print axioms ATG.A.rational_norm_bound

#check ATG.A.rational_radical_power
#print ATG.A.rational_radical_power
#print axioms ATG.A.rational_radical_power

#check ATG.A.irrational_radical_trace
#print ATG.A.irrational_radical_trace
#print axioms ATG.A.irrational_radical_trace

#check ATG.A.radical_cancel
#print ATG.A.radical_cancel
#print axioms ATG.A.radical_cancel

#check ATG.A.LevelData
#print ATG.A.LevelData
#print axioms ATG.A.LevelData

#check ATG.A.natAbs_real
#print ATG.A.natAbs_real
#print axioms ATG.A.natAbs_real

#check ATG.A.level_fraction
#print ATG.A.level_fraction
#print axioms ATG.A.level_fraction

#check ATG.A.reduced_ratio
#print ATG.A.reduced_ratio
#print axioms ATG.A.reduced_ratio

#check ATG.A.small_ratio
#print ATG.A.small_ratio
#print axioms ATG.A.small_ratio

#check ATG.A.cancelling_pair
#print ATG.A.cancelling_pair
#print axioms ATG.A.cancelling_pair

#check ATG.A.no_small_group
#print ATG.A.no_small_group
#print axioms ATG.A.no_small_group

#check ATG.A.bounded_probe
#print ATG.A.bounded_probe
#print axioms ATG.A.bounded_probe

#check ATG.A.bounded_recovery
#print ATG.A.bounded_recovery
#print axioms ATG.A.bounded_recovery

#check ATG.A.probeDen
#print ATG.A.probeDen
#print axioms ATG.A.probeDen

#check ATG.A.probeTerm
#print ATG.A.probeTerm
#print axioms ATG.A.probeTerm

#check ATG.A.probePartial
#print ATG.A.probePartial
#print axioms ATG.A.probePartial

#check ATG.A.explicitProbe
#print ATG.A.explicitProbe
#print axioms ATG.A.explicitProbe

#check ATG.A.probe_den_pos
#print ATG.A.probe_den_pos
#print axioms ATG.A.probe_den_pos

#check ATG.A.probe_den_dvd
#print ATG.A.probe_den_dvd
#print axioms ATG.A.probe_den_dvd

#check ATG.A.probe_den_growth
#print ATG.A.probe_den_growth
#print axioms ATG.A.probe_den_growth

#check ATG.A.probe_den_mono
#print ATG.A.probe_den_mono
#print axioms ATG.A.probe_den_mono

#check ATG.A.probe_term_pos
#print ATG.A.probe_term_pos
#print axioms ATG.A.probe_term_pos

#check ATG.A.probe_term_half
#print ATG.A.probe_term_half
#print axioms ATG.A.probe_term_half

#check ATG.A.probe_summable
#print ATG.A.probe_summable
#print axioms ATG.A.probe_summable

#check ATG.A.probe_tail
#print ATG.A.probe_tail
#print axioms ATG.A.probe_tail

#check ATG.A.explicit_probe_mem
#print ATG.A.explicit_probe_mem
#print axioms ATG.A.explicit_probe_mem

#check ATG.A.partial_bounds
#print ATG.A.partial_bounds
#print axioms ATG.A.partial_bounds

#check ATG.A.partial_mono
#print ATG.A.partial_mono
#print axioms ATG.A.partial_mono

#check ATG.A.partial_numerator
#print ATG.A.partial_numerator
#print axioms ATG.A.partial_numerator

#check ATG.A.probe_lipschitz
#print ATG.A.probe_lipschitz
#print axioms ATG.A.probe_lipschitz

#check ATG.A.exponential_dominates
#print ATG.A.exponential_dominates
#print axioms ATG.A.exponential_dominates

#check ATG.A.explicit_probe
#print ATG.A.explicit_probe
#print axioms ATG.A.explicit_probe

#check ATG.A.separatesProfiles
#print ATG.A.separatesProfiles
#print axioms ATG.A.separatesProfiles

#check ATG.A.exceptional_probes
#print ATG.A.exceptional_probes
#print axioms ATG.A.exceptional_probes

#check ATG.A.ae_separates
#print ATG.A.ae_separates
#print axioms ATG.A.ae_separates

#check ATG.A.universal_recovery
#print ATG.A.universal_recovery
#print axioms ATG.A.universal_recovery

#check ATG.A.explicit_recovery
#print ATG.A.explicit_recovery
#print axioms ATG.A.explicit_recovery

#check ATG.A.profile_levels
#print ATG.A.profile_levels
#print axioms ATG.A.profile_levels

#check ATG.A.explicit_irrational
#print ATG.A.explicit_irrational
#print axioms ATG.A.explicit_irrational

#check ATG.A.Identifies
#print ATG.A.Identifies
#print axioms ATG.A.Identifies

#check ATG.A.real_positions
#print ATG.A.real_positions
#print axioms ATG.A.real_positions

#check ATG.A.rational_positions
#print ATG.A.rational_positions
#print axioms ATG.A.rational_positions

#check ATG.A.real_endpoints
#print ATG.A.real_endpoints
#print axioms ATG.A.real_endpoints

#check ATG.A.rational_endpoints
#print ATG.A.rational_endpoints
#print axioms ATG.A.rational_endpoints

#check ATG.A.sharp_size
#print ATG.A.sharp_size
#print axioms ATG.A.sharp_size

#check ATG.A.third_probe
#print ATG.A.third_probe
#print axioms ATG.A.third_probe

#check ATG.A.single_position
#print ATG.A.single_position
#print axioms ATG.A.single_position

#check ATG.A.exact_tensor_samples
#print ATG.A.exact_tensor_samples
#print axioms ATG.A.exact_tensor_samples

#check ATG.A.uniform_bases
#print ATG.A.uniform_bases
#print axioms ATG.A.uniform_bases

#check ATG.A.uniform_curves
#print ATG.A.uniform_curves
#print axioms ATG.A.uniform_curves

