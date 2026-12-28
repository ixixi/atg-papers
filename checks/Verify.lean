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
import all ATG.A.Weighted
import all ATG.A.Slices
import all ATG.A.Copying
import all ATG.A.Bridge
import all ATG.A.ColumnBasis
import all ATG.A.Principal
import all ATG.A.Flag
import all ATG.A.Graded
import all ATG.A.Cover
import all ATG.A.Lower
import all ATG.A.Entropy
import all ATG.A.Density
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
import all ATG.B.Crown
import all ATG.B.Nine
import all ATG.B.Johnson
import all ATG.B.Tags
import all ATG.B.Orders
import all ATG.B.Atoms
import all ATG.B.Lengths
import all ATG.B.Achieve
import all ATG.B.Success
import all ATG.B.Budget
import all ATG.B.Refinements
import all ATG.B.Observers
import all ATG.B.ObserversMix
import all ATG.B.ObserversBranches
import all ATG.B.ObserversDual
import all ATG.B.ObserversProduct
import all ATG.B.Attainment
import all ATG.B.Central
import all ATG.B.Chain
import all ATG.B.ChainBound
import all ATG.B.ChainLimit
import all ATG.B.Complete
import all ATG.B.Covers
import all ATG.B.Decay
import all ATG.B.Dense
import all ATG.B.Density
import all ATG.B.Dimension
import all ATG.B.Disjointness
import all ATG.B.Fold
import all ATG.B.Itinerary
import all ATG.B.Leading
import all ATG.B.Mass
import all ATG.B.Odd
import all ATG.B.Oscillation
import all ATG.B.PathBound
import all ATG.B.Penalty
import all ATG.B.Portals
import all ATG.B.Potential
import all ATG.B.Scaling
import all ATG.B.SecondTerm
import all ATG.B.Segments
import all ATG.B.Sharp
import all ATG.B.SharpLower
import all ATG.B.SharpOptimum
import all ATG.B.SharpSamples
import all ATG.B.SharpTilt
import all ATG.B.Shift
import all ATG.B.Spacing
import all ATG.B.Transit
import all ATG.B.Visits
import all ATG.B.Weights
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
import all ATG.E.Depth
import all ATG.E.LineSplit
import all ATG.E.Short2
import all ATG.E.Short3
import all ATG.E.Short4
import all ATG.E.StageWeight
import all ATG.E.Time2
import all ATG.E.Time3
import all ATG.E.Time4
import all ATG.E.LineRates
import all ATG.E.ManyTerms
import all ATG.E.ShortWords
import all ATG.E.Interpolation
import all ATG.E.GeneralSplit
import all ATG.E.Endpoint
import all ATG.E.Eliminate
import all ATG.E.Clocked
import all ATG.E.LineFamily
import all ATG.E.RateDual
import all ATG.E.Scheduling
import all ATG.E.Stationary
import all ATG.E.StaticBalance
import all ATG.E.GridFamily
import all ATG.E.SmallBatch
import all ATG.E.Small2
import all ATG.E.Small3
import all ATG.E.AllLabels
import all ATG.E.LossFlow
import all ATG.E.IntegralMatching
import all ATG.E.IntegralFlow
import all ATG.E.GridFlow
import all ATG.E.SmallFlow
import all ATG.E.FixedInput
import all ATG.E.LabelCounts
import all ATG.E.Coverability
import all ATG.E.Multiplicity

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

#check ATG.B.Crown.Law
#print ATG.B.Crown.Law
#print axioms ATG.B.Crown.Law

#check ATG.B.Crown.Win
#print ATG.B.Crown.Win
#print axioms ATG.B.Crown.Win

#check ATG.B.Crown.sizes
#print ATG.B.Crown.sizes
#print axioms ATG.B.Crown.sizes

#check ATG.B.Crown.best
#print ATG.B.Crown.best
#print axioms ATG.B.Crown.best

#check ATG.B.Crown.mass
#print ATG.B.Crown.mass
#print axioms ATG.B.Crown.mass

#check ATG.B.Crown.mass_pos
#print ATG.B.Crown.mass_pos
#print axioms ATG.B.Crown.mass_pos

#check ATG.B.Crown.mass_eq
#print ATG.B.Crown.mass_eq
#print axioms ATG.B.Crown.mass_eq

#check ATG.B.Crown.Inc
#print ATG.B.Crown.Inc
#print axioms ATG.B.Crown.Inc

#check ATG.B.Crown.Design
#print ATG.B.Crown.Design
#print axioms ATG.B.Crown.Design

#check ATG.B.Crown.left_le
#print ATG.B.Crown.left_le
#print axioms ATG.B.Crown.left_le

#check ATG.B.Crown.right_le
#print ATG.B.Crown.right_le
#print axioms ATG.B.Crown.right_le

#check ATG.B.Crown.reverse_false
#print ATG.B.Crown.reverse_false
#print axioms ATG.B.Crown.reverse_false

#check ATG.B.Crown.strict_inc
#print ATG.B.Crown.strict_inc
#print axioms ATG.B.Crown.strict_inc

#check ATG.B.Crown.two_levels
#print ATG.B.Crown.two_levels
#print axioms ATG.B.Crown.two_levels

#check ATG.B.Crown.target_apply
#print ATG.B.Crown.target_apply
#print axioms ATG.B.Crown.target_apply

#check ATG.B.Crown.win_bounds
#print ATG.B.Crown.win_bounds
#print axioms ATG.B.Crown.win_bounds

#check ATG.B.Crown.win_upper
#print ATG.B.Crown.win_upper
#print axioms ATG.B.Crown.win_upper

#check ATG.B.Crown.design_filter
#print ATG.B.Crown.design_filter
#print axioms ATG.B.Crown.design_filter

#check ATG.B.Crown.realize
#print ATG.B.Crown.realize
#print axioms ATG.B.Crown.realize

#check ATG.B.Crown.win_le_best
#print ATG.B.Crown.win_le_best
#print axioms ATG.B.Crown.win_le_best

#check ATG.B.Crown.win_sizes
#print ATG.B.Crown.win_sizes
#print axioms ATG.B.Crown.win_sizes

#check ATG.B.Crown.rot
#print ATG.B.Crown.rot
#print axioms ATG.B.Crown.rot

#check ATG.B.Crown.mask
#print ATG.B.Crown.mask
#print axioms ATG.B.Crown.mask

#check ATG.B.Crown.unionMask
#print ATG.B.Crown.unionMask
#print axioms ATG.B.Crown.unionMask

#check ATG.B.Crown.bits
#print ATG.B.Crown.bits
#print axioms ATG.B.Crown.bits

#check ATG.B.Crown.bits_sub
#print ATG.B.Crown.bits_sub
#print axioms ATG.B.Crown.bits_sub

#check ATG.B.Crown.masks_checked
#print ATG.B.Crown.masks_checked
#print axioms ATG.B.Crown.masks_checked

#check ATG.B.Crown.nine_design
#print ATG.B.Crown.nine_design
#print axioms ATG.B.Crown.nine_design

#check ATG.B.Crown.nine_works
#print ATG.B.Crown.nine_works
#print axioms ATG.B.Crown.nine_works

#check ATG.B.Crown.min_nine
#print ATG.B.Crown.min_nine
#print axioms ATG.B.Crown.min_nine

#check ATG.B.Crown.golden
#print ATG.B.Crown.golden
#print axioms ATG.B.Crown.golden

#check ATG.B.Crown.golden_upper
#print ATG.B.Crown.golden_upper
#print axioms ATG.B.Crown.golden_upper

#check ATG.B.Crown.golden_nine
#print ATG.B.Crown.golden_nine
#print axioms ATG.B.Crown.golden_nine

#check ATG.B.Johnson.Path
#print ATG.B.Johnson.Path
#print axioms ATG.B.Johnson.Path

#check ATG.B.Johnson.complete
#print ATG.B.Johnson.complete
#print axioms ATG.B.Johnson.complete

#check ATG.B.Johnson.lift
#print ATG.B.Johnson.lift
#print axioms ATG.B.Johnson.lift

#check ATG.B.Johnson.join
#print ATG.B.Johnson.join
#print axioms ATG.B.Johnson.join

#check ATG.B.Johnson.plus_one
#print ATG.B.Johnson.plus_one
#print axioms ATG.B.Johnson.plus_one

#check ATG.B.Johnson.split_size
#print ATG.B.Johnson.split_size
#print axioms ATG.B.Johnson.split_size

#check ATG.B.Johnson.capacity
#print ATG.B.Johnson.capacity
#print axioms ATG.B.Johnson.capacity

#check ATG.B.Johnson.route
#print ATG.B.Johnson.route
#print axioms ATG.B.Johnson.route

#check ATG.B.Johnson.cycle
#print ATG.B.Johnson.cycle
#print axioms ATG.B.Johnson.cycle

#check ATG.B.Tags.color
#print ATG.B.Tags.color
#print axioms ATG.B.Tags.color

#check ATG.B.Tags.proper
#print ATG.B.Tags.proper
#print axioms ATG.B.Tags.proper

#check ATG.B.Tags.Bits
#print ATG.B.Tags.Bits
#print axioms ATG.B.Tags.Bits

#check ATG.B.Tags.tag
#print ATG.B.Tags.tag
#print axioms ATG.B.Tags.tag

#check ATG.B.Tags.tag_mem
#print ATG.B.Tags.tag_mem
#print axioms ATG.B.Tags.tag_mem

#check ATG.B.Tags.tag_card
#print ATG.B.Tags.tag_card
#print axioms ATG.B.Tags.tag_card

#check ATG.B.Tags.tag_disjoint
#print ATG.B.Tags.tag_disjoint
#print axioms ATG.B.Tags.tag_disjoint

#check ATG.B.Tags.tag_union
#print ATG.B.Tags.tag_union
#print axioms ATG.B.Tags.tag_union

#check ATG.B.Tags.residue
#print ATG.B.Tags.residue
#print axioms ATG.B.Tags.residue

#check ATG.B.Tags.both
#print ATG.B.Tags.both
#print axioms ATG.B.Tags.both

#check ATG.B.Tags.design
#print ATG.B.Tags.design
#print axioms ATG.B.Tags.design

#check ATG.B.Orders.event
#print ATG.B.Orders.event
#print axioms ATG.B.Orders.event

#check ATG.B.Orders.mem_event
#print ATG.B.Orders.mem_event
#print axioms ATG.B.Orders.mem_event

#check ATG.B.Orders.arrange
#print ATG.B.Orders.arrange
#print axioms ATG.B.Orders.arrange

#check ATG.B.Orders.compare
#print ATG.B.Orders.compare
#print axioms ATG.B.Orders.compare

#check ATG.B.Orders.cover
#print ATG.B.Orders.cover
#print axioms ATG.B.Orders.cover

#check ATG.B.Orders.pairs
#print ATG.B.Orders.pairs
#print axioms ATG.B.Orders.pairs

#check ATG.B.Orders.large
#print ATG.B.Orders.large
#print axioms ATG.B.Orders.large

#check ATG.B.Orders.witness
#print ATG.B.Orders.witness
#print axioms ATG.B.Orders.witness

#check ATG.B.Atoms.low
#print ATG.B.Atoms.low
#print axioms ATG.B.Atoms.low

#check ATG.B.Atoms.high
#print ATG.B.Atoms.high
#print axioms ATG.B.Atoms.high

#check ATG.B.Atoms.fact_le
#print ATG.B.Atoms.fact_le
#print axioms ATG.B.Atoms.fact_le

#check ATG.B.Atoms.log_choose
#print ATG.B.Atoms.log_choose
#print axioms ATG.B.Atoms.log_choose

#check ATG.B.Atoms.tangent
#print ATG.B.Atoms.tangent
#print axioms ATG.B.Atoms.tangent

#check ATG.B.Atoms.shifted
#print ATG.B.Atoms.shifted
#print axioms ATG.B.Atoms.shifted

#check ATG.B.Atoms.atomConst
#print ATG.B.Atoms.atomConst
#print axioms ATG.B.Atoms.atomConst

#check ATG.B.Atoms.atom_le
#print ATG.B.Atoms.atom_le
#print axioms ATG.B.Atoms.atom_le

#check ATG.B.Atoms.close_le
#print ATG.B.Atoms.close_le
#print axioms ATG.B.Atoms.close_le

#check ATG.B.Atoms.loss
#print ATG.B.Atoms.loss
#print axioms ATG.B.Atoms.loss

#check ATG.B.Atoms.entropy
#print ATG.B.Atoms.entropy
#print axioms ATG.B.Atoms.entropy

#check ATG.B.Atoms.binom_ge
#print ATG.B.Atoms.binom_ge
#print axioms ATG.B.Atoms.binom_ge

#check ATG.B.Scale.L
#print ATG.B.Scale.L
#print axioms ATG.B.Scale.L

#check ATG.B.Scale.R
#print ATG.B.Scale.R
#print axioms ATG.B.Scale.R

#check ATG.B.Scale.largeL
#print ATG.B.Scale.largeL
#print axioms ATG.B.Scale.largeL

#check ATG.B.Scale.largeR
#print ATG.B.Scale.largeR
#print axioms ATG.B.Scale.largeR

#check ATG.B.Scale.small
#print ATG.B.Scale.small
#print axioms ATG.B.Scale.small

#check ATG.B.Scale.blocks
#print ATG.B.Scale.blocks
#print axioms ATG.B.Scale.blocks

#check ATG.B.Scale.weight
#print ATG.B.Scale.weight
#print axioms ATG.B.Scale.weight

#check ATG.B.Scale.extra
#print ATG.B.Scale.extra
#print axioms ATG.B.Scale.extra

#check ATG.B.Scale.M
#print ATG.B.Scale.M
#print axioms ATG.B.Scale.M

#check ATG.B.Scale.D
#print ATG.B.Scale.D
#print axioms ATG.B.Scale.D

#check ATG.B.Scale.ceil_bounds
#print ATG.B.Scale.ceil_bounds
#print axioms ATG.B.Scale.ceil_bounds

#check ATG.B.Scale.growth
#print ATG.B.Scale.growth
#print axioms ATG.B.Scale.growth

#check ATG.B.Scale.extra_le
#print ATG.B.Scale.extra_le
#print axioms ATG.B.Scale.extra_le

#check ATG.B.Scale.packing
#print ATG.B.Scale.packing
#print axioms ATG.B.Scale.packing

#check ATG.B.Scale.construction
#print ATG.B.Scale.construction
#print axioms ATG.B.Scale.construction

#check ATG.B.Scale.choose_scale
#print ATG.B.Scale.choose_scale
#print axioms ATG.B.Scale.choose_scale

#check ATG.B.Scale.corr
#print ATG.B.Scale.corr
#print axioms ATG.B.Scale.corr

#check ATG.B.Scale.correction
#print ATG.B.Scale.correction
#print axioms ATG.B.Scale.correction

#check ATG.B.Scale.sample_lower
#print ATG.B.Scale.sample_lower
#print axioms ATG.B.Scale.sample_lower

#check ATG.B.Scale.px
#print ATG.B.Scale.px
#print axioms ATG.B.Scale.px

#check ATG.B.Scale.py
#print ATG.B.Scale.py
#print axioms ATG.B.Scale.py

#check ATG.B.Scale.pz
#print ATG.B.Scale.pz
#print axioms ATG.B.Scale.pz

#check ATG.B.Scale.cost
#print ATG.B.Scale.cost
#print axioms ATG.B.Scale.cost

#check ATG.B.Scale.power
#print ATG.B.Scale.power
#print axioms ATG.B.Scale.power

#check ATG.B.Scale.extraCost
#print ATG.B.Scale.extraCost
#print axioms ATG.B.Scale.extraCost

#check ATG.B.Scale.K
#print ATG.B.Scale.K
#print axioms ATG.B.Scale.K

#check ATG.B.Scale.width
#print ATG.B.Scale.width
#print axioms ATG.B.Scale.width

#check ATG.B.Scale.posD
#print ATG.B.Scale.posD
#print axioms ATG.B.Scale.posD

#check ATG.B.Scale.posM
#print ATG.B.Scale.posM
#print axioms ATG.B.Scale.posM

#check ATG.B.Scale.cost_neg
#print ATG.B.Scale.cost_neg
#print axioms ATG.B.Scale.cost_neg

#check ATG.B.Scale.extraCost_neg
#print ATG.B.Scale.extraCost_neg
#print axioms ATG.B.Scale.extraCost_neg

#check ATG.B.Scale.posK
#print ATG.B.Scale.posK
#print axioms ATG.B.Scale.posK

#check ATG.B.Scale.log_mass
#print ATG.B.Scale.log_mass
#print axioms ATG.B.Scale.log_mass

#check ATG.B.Scale.estimate
#print ATG.B.Scale.estimate
#print axioms ATG.B.Scale.estimate

#check ATG.B.Scale.achieve
#print ATG.B.Scale.achieve
#print axioms ATG.B.Scale.achieve

#check ATG.B.Scale.minimum
#print ATG.B.Scale.minimum
#print axioms ATG.B.Scale.minimum

#check ATG.B.Scale.samples
#print ATG.B.Scale.samples
#print axioms ATG.B.Scale.samples

#check ATG.B.Scale.capped
#print ATG.B.Scale.capped
#print axioms ATG.B.Scale.capped

#check ATG.B.Scale.lower
#print ATG.B.Scale.lower
#print axioms ATG.B.Scale.lower

#check ATG.B.Scale.near
#print ATG.B.Scale.near
#print axioms ATG.B.Scale.near

#check ATG.B.Scale.Z
#print ATG.B.Scale.Z
#print axioms ATG.B.Scale.Z

#check ATG.B.Scale.tilt
#print ATG.B.Scale.tilt
#print axioms ATG.B.Scale.tilt

#check ATG.B.Scale.Zpos
#print ATG.B.Scale.Zpos
#print axioms ATG.B.Scale.Zpos

#check ATG.B.Scale.Zanti
#print ATG.B.Scale.Zanti
#print axioms ATG.B.Scale.Zanti

#check ATG.B.Scale.Zcont
#print ATG.B.Scale.Zcont
#print axioms ATG.B.Scale.Zcont

#check ATG.B.Scale.exists_root
#print ATG.B.Scale.exists_root
#print axioms ATG.B.Scale.exists_root

#check ATG.B.Scale.rho
#print ATG.B.Scale.rho
#print axioms ATG.B.Scale.rho

#check ATG.B.Scale.root
#print ATG.B.Scale.root
#print axioms ATG.B.Scale.root

#check ATG.B.Scale.tilt_pos
#print ATG.B.Scale.tilt_pos
#print axioms ATG.B.Scale.tilt_pos

#check ATG.B.Scale.tilt_lt
#print ATG.B.Scale.tilt_lt
#print axioms ATG.B.Scale.tilt_lt

#check ATG.B.Scale.log_tilt
#print ATG.B.Scale.log_tilt
#print axioms ATG.B.Scale.log_tilt

#check ATG.B.Scale.duality
#print ATG.B.Scale.duality
#print axioms ATG.B.Scale.duality

#check ATG.B.Scale.exponent
#print ATG.B.Scale.exponent
#print axioms ATG.B.Scale.exponent

#check ATG.B.Scale.constant
#print ATG.B.Scale.constant
#print axioms ATG.B.Scale.constant

#check ATG.B.Scale.scaled
#print ATG.B.Scale.scaled
#print axioms ATG.B.Scale.scaled

#check ATG.B.Scale.upper_win
#print ATG.B.Scale.upper_win
#print axioms ATG.B.Scale.upper_win

#check ATG.B.Scale.upper_sup
#print ATG.B.Scale.upper_sup
#print axioms ATG.B.Scale.upper_sup

#check ATG.B.Scale.rate
#print ATG.B.Scale.rate
#print axioms ATG.B.Scale.rate

#check ATG.B.Scale.rho_power
#print ATG.B.Scale.rho_power
#print axioms ATG.B.Scale.rho_power

#check ATG.B.Scale.bounds
#print ATG.B.Scale.bounds
#print axioms ATG.B.Scale.bounds

#check ATG.B.Scale.limit
#print ATG.B.Scale.limit
#print axioms ATG.B.Scale.limit

#check ATG.B.Scale.admissible
#print ATG.B.Scale.admissible
#print axioms ATG.B.Scale.admissible

#check ATG.B.Scale.tight
#print ATG.B.Scale.tight
#print axioms ATG.B.Scale.tight

#check ATG.B.Scale.tight_exists
#print ATG.B.Scale.tight_exists
#print axioms ATG.B.Scale.tight_exists

#check ATG.B.Scale.tangent_entropy
#print ATG.B.Scale.tangent_entropy
#print axioms ATG.B.Scale.tangent_entropy

#check ATG.B.Scale.dual_le
#print ATG.B.Scale.dual_le
#print axioms ATG.B.Scale.dual_le

#check ATG.B.Scale.dual_eq
#print ATG.B.Scale.dual_eq
#print axioms ATG.B.Scale.dual_eq

#check ATG.B.Scale.maximizer
#print ATG.B.Scale.maximizer
#print axioms ATG.B.Scale.maximizer

#check ATG.B.Scale.interior
#print ATG.B.Scale.interior
#print axioms ATG.B.Scale.interior

#check ATG.B.Scale.capped_lower
#print ATG.B.Scale.capped_lower
#print axioms ATG.B.Scale.capped_lower

#check ATG.B.Scale.constrained
#print ATG.B.Scale.constrained
#print axioms ATG.B.Scale.constrained

#check ATG.B.Scale.power_bounds
#print ATG.B.Scale.power_bounds
#print axioms ATG.B.Scale.power_bounds

#check ATG.B.Scale.symmetric_win
#print ATG.B.Scale.symmetric_win
#print axioms ATG.B.Scale.symmetric_win

#check ATG.B.Scale.symmetric_nine
#print ATG.B.Scale.symmetric_nine
#print axioms ATG.B.Scale.symmetric_nine

#check ATG.B.Scale.sym_rate
#print ATG.B.Scale.sym_rate
#print axioms ATG.B.Scale.sym_rate

#check ATG.B.Scale.golden_rate
#print ATG.B.Scale.golden_rate
#print axioms ATG.B.Scale.golden_rate

#check ATG.B.Scale.numeric
#print ATG.B.Scale.numeric
#print axioms ATG.B.Scale.numeric

#check ATG.B.Scale.compare_unit
#print ATG.B.Scale.compare_unit
#print axioms ATG.B.Scale.compare_unit

#check ATG.B.Scale.per_sample
#print ATG.B.Scale.per_sample
#print axioms ATG.B.Scale.per_sample

#check ATG.B.Scale.width_pos
#print ATG.B.Scale.width_pos
#print axioms ATG.B.Scale.width_pos

#check ATG.B.Scale.phase
#print ATG.B.Scale.phase
#print axioms ATG.B.Scale.phase

#check ATG.B.Scale.count_bounds
#print ATG.B.Scale.count_bounds
#print axioms ATG.B.Scale.count_bounds

#check ATG.B.Observers.feasible
#print ATG.B.Observers.feasible
#print axioms ATG.B.Observers.feasible

#check ATG.B.Observers.value
#print ATG.B.Observers.value
#print axioms ATG.B.Observers.value

#check ATG.B.Observers.feasible_compact
#print ATG.B.Observers.feasible_compact
#print axioms ATG.B.Observers.feasible_compact

#check ATG.B.Observers.test_bounds
#print ATG.B.Observers.test_bounds
#print axioms ATG.B.Observers.test_bounds

#check ATG.B.Observers.zero_feasible
#print ATG.B.Observers.zero_feasible
#print axioms ATG.B.Observers.zero_feasible

#check ATG.B.Observers.optimum
#print ATG.B.Observers.optimum
#print axioms ATG.B.Observers.optimum

#check ATG.B.Observers.value_self
#print ATG.B.Observers.value_self
#print axioms ATG.B.Observers.value_self

#check ATG.B.Observers.mass_bound
#print ATG.B.Observers.mass_bound
#print axioms ATG.B.Observers.mass_bound

#check ATG.B.Observers.transfer_subset
#print ATG.B.Observers.transfer_subset
#print axioms ATG.B.Observers.transfer_subset

#check ATG.B.Observers.transfer
#print ATG.B.Observers.transfer
#print axioms ATG.B.Observers.transfer

#check ATG.B.Observers.branch_ratio
#print ATG.B.Observers.branch_ratio
#print axioms ATG.B.Observers.branch_ratio

#check ATG.B.Observers.weighted_branch
#print ATG.B.Observers.weighted_branch
#print axioms ATG.B.Observers.weighted_branch

#check ATG.B.Observers.geometric_bound
#print ATG.B.Observers.geometric_bound
#print axioms ATG.B.Observers.geometric_bound

#check ATG.B.Observers.factor_powers
#print ATG.B.Observers.factor_powers
#print axioms ATG.B.Observers.factor_powers

#check ATG.B.Observers.feasible_mix
#print ATG.B.Observers.feasible_mix
#print axioms ATG.B.Observers.feasible_mix

#check ATG.B.Observers.Tree
#print ATG.B.Observers.Tree
#print axioms ATG.B.Observers.Tree

#check ATG.B.Observers.tree_iff
#print ATG.B.Observers.tree_iff
#print axioms ATG.B.Observers.tree_iff

#check ATG.B.Observers.concave
#print ATG.B.Observers.concave
#print axioms ATG.B.Observers.concave

#check ATG.B.Observers.sharp_coefficient
#print ATG.B.Observers.sharp_coefficient
#print axioms ATG.B.Observers.sharp_coefficient

#check ATG.B.Observers.variational
#print ATG.B.Observers.variational
#print axioms ATG.B.Observers.variational

#check ATG.B.Observers.least_majorant
#print ATG.B.Observers.least_majorant
#print axioms ATG.B.Observers.least_majorant

#check ATG.B.Observers.group_compatible
#print ATG.B.Observers.group_compatible
#print axioms ATG.B.Observers.group_compatible

#check ATG.B.Observers.finite_mix
#print ATG.B.Observers.finite_mix
#print axioms ATG.B.Observers.finite_mix

#check ATG.B.Observers.FiniteTree
#print ATG.B.Observers.FiniteTree
#print axioms ATG.B.Observers.FiniteTree

#check ATG.B.Observers.finite_tree_iff
#print ATG.B.Observers.finite_tree_iff
#print axioms ATG.B.Observers.finite_tree_iff

#check ATG.B.Observers.Dual
#print ATG.B.Observers.Dual
#print axioms ATG.B.Observers.Dual

#check ATG.B.Observers.cost
#print ATG.B.Observers.cost
#print axioms ATG.B.Observers.cost

#check ATG.B.Observers.total
#print ATG.B.Observers.total
#print axioms ATG.B.Observers.total

#check ATG.B.Observers.log_identity
#print ATG.B.Observers.log_identity
#print axioms ATG.B.Observers.log_identity

#check ATG.B.Observers.dual_total
#print ATG.B.Observers.dual_total
#print axioms ATG.B.Observers.dual_total

#check ATG.B.Observers.dual_bound
#print ATG.B.Observers.dual_bound
#print axioms ATG.B.Observers.dual_bound

#check ATG.B.Observers.small_step
#print ATG.B.Observers.small_step
#print axioms ATG.B.Observers.small_step

#check ATG.B.Observers.no_improvement
#print ATG.B.Observers.no_improvement
#print axioms ATG.B.Observers.no_improvement

#check ATG.B.Observers.profiles
#print ATG.B.Observers.profiles
#print axioms ATG.B.Observers.profiles

#check ATG.B.Observers.directions
#print ATG.B.Observers.directions
#print axioms ATG.B.Observers.directions

#check ATG.B.Observers.constants
#print ATG.B.Observers.constants
#print axioms ATG.B.Observers.constants

#check ATG.B.Observers.shift
#print ATG.B.Observers.shift
#print axioms ATG.B.Observers.shift

#check ATG.B.Observers.positive_edge
#print ATG.B.Observers.positive_edge
#print axioms ATG.B.Observers.positive_edge

#check ATG.B.Observers.supporting
#print ATG.B.Observers.supporting
#print axioms ATG.B.Observers.supporting

#check ATG.B.Observers.optimal_dual
#print ATG.B.Observers.optimal_dual
#print axioms ATG.B.Observers.optimal_dual

#check ATG.B.Observers.duality
#print ATG.B.Observers.duality
#print axioms ATG.B.Observers.duality

#check ATG.B.Observers.average
#print ATG.B.Observers.average
#print axioms ATG.B.Observers.average

#check ATG.B.Observers.representation
#print ATG.B.Observers.representation
#print axioms ATG.B.Observers.representation

#check ATG.B.Observers.signed_iff
#print ATG.B.Observers.signed_iff
#print axioms ATG.B.Observers.signed_iff

#check ATG.B.Observers.signed_max
#print ATG.B.Observers.signed_max
#print axioms ATG.B.Observers.signed_max

#check ATG.B.Observers.pair
#print ATG.B.Observers.pair
#print axioms ATG.B.Observers.pair

#check ATG.B.Observers.independent
#print ATG.B.Observers.independent
#print axioms ATG.B.Observers.independent

#check ATG.B.Observers.tensor
#print ATG.B.Observers.tensor
#print axioms ATG.B.Observers.tensor

#check ATG.B.Observers.dual_tensor
#print ATG.B.Observers.dual_tensor
#print axioms ATG.B.Observers.dual_tensor

#check ATG.B.Observers.tensor_sum
#print ATG.B.Observers.tensor_sum
#print axioms ATG.B.Observers.tensor_sum

#check ATG.B.Observers.independent_law
#print ATG.B.Observers.independent_law
#print axioms ATG.B.Observers.independent_law

#check ATG.B.Observers.feasible_product
#print ATG.B.Observers.feasible_product
#print axioms ATG.B.Observers.feasible_product

#check ATG.B.Observers.support_source
#print ATG.B.Observers.support_source
#print axioms ATG.B.Observers.support_source

#check ATG.B.Observers.tensor_cost
#print ATG.B.Observers.tensor_cost
#print axioms ATG.B.Observers.tensor_cost

#check ATG.B.Observers.freeze
#print ATG.B.Observers.freeze
#print axioms ATG.B.Observers.freeze

#check ATG.B.Observers.product_positive
#print ATG.B.Observers.product_positive
#print axioms ATG.B.Observers.product_positive

#check ATG.B.Observers.multiplicative
#print ATG.B.Observers.multiplicative
#print axioms ATG.B.Observers.multiplicative

#check ATG.B.Observers.catalyst
#print ATG.B.Observers.catalyst
#print axioms ATG.B.Observers.catalyst

#check ATG.B.Peaks.decay
#print ATG.B.Peaks.decay
#print axioms ATG.B.Peaks.decay

#check ATG.B.Peaks.attained
#print ATG.B.Peaks.attained
#print axioms ATG.B.Peaks.attained

#check ATG.B.Peaks.maximum
#print ATG.B.Peaks.maximum
#print axioms ATG.B.Peaks.maximum

#check ATG.B.Peaks.optimal
#print ATG.B.Peaks.optimal
#print axioms ATG.B.Peaks.optimal

#check ATG.B.Dense.Central.paid
#print ATG.B.Dense.Central.paid
#print axioms ATG.B.Dense.Central.paid

#check ATG.B.Dense.Central.recurrence
#print ATG.B.Dense.Central.recurrence
#print axioms ATG.B.Dense.Central.recurrence

#check ATG.B.Dense.Central.middle_reward
#print ATG.B.Dense.Central.middle_reward
#print axioms ATG.B.Dense.Central.middle_reward

#check ATG.B.Dense.Central.middle
#print ATG.B.Dense.Central.middle
#print axioms ATG.B.Dense.Central.middle

#check ATG.B.Chain.hit
#print ATG.B.Chain.hit
#print axioms ATG.B.Chain.hit

#check ATG.B.Chain.nested
#print ATG.B.Chain.nested
#print axioms ATG.B.Chain.nested

#check ATG.B.Chain.compare_hits
#print ATG.B.Chain.compare_hits
#print axioms ATG.B.Chain.compare_hits

#check ATG.B.Chain.conditional
#print ATG.B.Chain.conditional
#print axioms ATG.B.Chain.conditional

#check ATG.B.Chain.hit_count
#print ATG.B.Chain.hit_count
#print axioms ATG.B.Chain.hit_count

#check ATG.B.Chain.reverse_hits
#print ATG.B.Chain.reverse_hits
#print axioms ATG.B.Chain.reverse_hits

#check ATG.B.Chain.increasing
#print ATG.B.Chain.increasing
#print axioms ATG.B.Chain.increasing

#check ATG.B.Chain.interior
#print ATG.B.Chain.interior
#print axioms ATG.B.Chain.interior

#check ATG.B.Chain.overlap
#print ATG.B.Chain.overlap
#print axioms ATG.B.Chain.overlap

#check ATG.B.Chain.ends
#print ATG.B.Chain.ends
#print axioms ATG.B.Chain.ends

#check ATG.B.Chain.disjoint_hits
#print ATG.B.Chain.disjoint_hits
#print axioms ATG.B.Chain.disjoint_hits

#check ATG.B.Chain.joint
#print ATG.B.Chain.joint
#print axioms ATG.B.Chain.joint

#check ATG.B.Chain.level
#print ATG.B.Chain.level
#print axioms ATG.B.Chain.level

#check ATG.B.Chain.counting
#print ATG.B.Chain.counting
#print axioms ATG.B.Chain.counting

#check ATG.B.Chain.unrestricted
#print ATG.B.Chain.unrestricted
#print axioms ATG.B.Chain.unrestricted

#check ATG.B.Chain.adjacent
#print ATG.B.Chain.adjacent
#print axioms ATG.B.Chain.adjacent

#check ATG.B.Chain.even
#print ATG.B.Chain.even
#print axioms ATG.B.Chain.even

#check ATG.B.Chain.middle
#print ATG.B.Chain.middle
#print axioms ATG.B.Chain.middle

#check ATG.B.Chain.crowns
#print ATG.B.Chain.crowns
#print axioms ATG.B.Chain.crowns

#check ATG.B.Chain.dimension
#print ATG.B.Chain.dimension
#print axioms ATG.B.Chain.dimension

#check ATG.B.Chain.least_dimension
#print ATG.B.Chain.least_dimension
#print axioms ATG.B.Chain.least_dimension

#check ATG.B.Chain.dimension_eq
#print ATG.B.Chain.dimension_eq
#print axioms ATG.B.Chain.dimension_eq

#check ATG.B.Chain.levels
#print ATG.B.Chain.levels
#print axioms ATG.B.Chain.levels

#check ATG.B.Chain.sample_floor
#print ATG.B.Chain.sample_floor
#print axioms ATG.B.Chain.sample_floor

#check ATG.B.Chain.overhead
#print ATG.B.Chain.overhead
#print axioms ATG.B.Chain.overhead

#check ATG.B.Chain.density
#print ATG.B.Chain.density
#print axioms ATG.B.Chain.density

#check ATG.B.Covers.shorten
#print ATG.B.Covers.shorten
#print axioms ATG.B.Covers.shorten

#check ATG.B.Covers.close
#print ATG.B.Covers.close
#print axioms ATG.B.Covers.close

#check ATG.B.Covers.upper
#print ATG.B.Covers.upper
#print axioms ATG.B.Covers.upper

#check ATG.B.Covers.lower
#print ATG.B.Covers.lower
#print axioms ATG.B.Covers.lower

#check ATG.B.Covers.least
#print ATG.B.Covers.least
#print axioms ATG.B.Covers.least

#check ATG.B.Covers.compare_all
#print ATG.B.Covers.compare_all
#print axioms ATG.B.Covers.compare_all

#check ATG.B.Covers.Near
#print ATG.B.Covers.Near
#print axioms ATG.B.Covers.Near

#check ATG.B.Covers.Cover
#print ATG.B.Covers.Cover
#print axioms ATG.B.Covers.Cover

#check ATG.B.Covers.Cliques
#print ATG.B.Covers.Cliques
#print axioms ATG.B.Covers.Cliques

#check ATG.B.Covers.cc
#print ATG.B.Covers.cc
#print axioms ATG.B.Covers.cc

#check ATG.B.Covers.transpose_of_relation
#print ATG.B.Covers.transpose_of_relation
#print axioms ATG.B.Covers.transpose_of_relation

#check ATG.B.Covers.transpose
#print ATG.B.Covers.transpose
#print axioms ATG.B.Covers.transpose

#check ATG.B.Covers.cross
#print ATG.B.Covers.cross
#print axioms ATG.B.Covers.cross

#check ATG.B.Covers.extract
#print ATG.B.Covers.extract
#print axioms ATG.B.Covers.extract

#check ATG.B.Covers.even
#print ATG.B.Covers.even
#print axioms ATG.B.Covers.even

#check ATG.B.Covers.compare
#print ATG.B.Covers.compare
#print axioms ATG.B.Covers.compare

#check ATG.B.Dense.Central.avoid
#print ATG.B.Dense.Central.avoid
#print axioms ATG.B.Dense.Central.avoid

#check ATG.B.Dense.Central.exponential
#print ATG.B.Dense.Central.exponential
#print axioms ATG.B.Dense.Central.exponential

#check ATG.B.Dense.Central.omitted
#print ATG.B.Dense.Central.omitted
#print axioms ATG.B.Dense.Central.omitted

#check ATG.B.Dense.Central.charge
#print ATG.B.Dense.Central.charge
#print axioms ATG.B.Dense.Central.charge

#check ATG.B.Dense.Central.value
#print ATG.B.Dense.Central.value
#print axioms ATG.B.Dense.Central.value

#check ATG.B.Dense.Central.reward
#print ATG.B.Dense.Central.reward
#print axioms ATG.B.Dense.Central.reward

#check ATG.B.Dense.Central.large
#print ATG.B.Dense.Central.large
#print axioms ATG.B.Dense.Central.large

#check ATG.B.Dense.Central.active
#print ATG.B.Dense.Central.active
#print axioms ATG.B.Dense.Central.active

#check ATG.B.Dense.Layers
#print ATG.B.Dense.Layers
#print axioms ATG.B.Dense.Layers

#check ATG.B.Dense.shift
#print ATG.B.Dense.shift
#print axioms ATG.B.Dense.shift

#check ATG.B.Dense.abundant
#print ATG.B.Dense.abundant
#print axioms ATG.B.Dense.abundant

#check ATG.B.Dense.layers
#print ATG.B.Dense.layers
#print axioms ATG.B.Dense.layers

#check ATG.B.Chain.extract
#print ATG.B.Chain.extract
#print axioms ATG.B.Chain.extract

#check ATG.B.Chain.compare
#print ATG.B.Chain.compare
#print axioms ATG.B.Chain.compare

#check ATG.B.Chain.compare_all
#print ATG.B.Chain.compare_all
#print axioms ATG.B.Chain.compare_all

#check ATG.B.Chain.dimension_log
#print ATG.B.Chain.dimension_log
#print axioms ATG.B.Chain.dimension_log

#check ATG.B.Chain.dimension_bits
#print ATG.B.Chain.dimension_bits
#print axioms ATG.B.Chain.dimension_bits

#check ATG.B.Chain.clique_counts
#print ATG.B.Chain.clique_counts
#print axioms ATG.B.Chain.clique_counts

#check ATG.B.Chain.dimension_liminf
#print ATG.B.Chain.dimension_liminf
#print axioms ATG.B.Chain.dimension_liminf

#check ATG.B.Dense.Arc
#print ATG.B.Dense.Arc
#print axioms ATG.B.Dense.Arc

#check ATG.B.Dense.Long
#print ATG.B.Dense.Long
#print axioms ATG.B.Dense.Long

#check ATG.B.Dense.w
#print ATG.B.Dense.w
#print axioms ATG.B.Dense.w

#check ATG.B.Dense.adjacent
#print ATG.B.Dense.adjacent
#print axioms ATG.B.Dense.adjacent

#check ATG.B.Dense.cut_cycle
#print ATG.B.Dense.cut_cycle
#print axioms ATG.B.Dense.cut_cycle

#check ATG.B.Dense.long_path
#print ATG.B.Dense.long_path
#print axioms ATG.B.Dense.long_path

#check ATG.B.Dense.long_le
#print ATG.B.Dense.long_le
#print axioms ATG.B.Dense.long_le

#check ATG.B.Dense.max_length
#print ATG.B.Dense.max_length
#print axioms ATG.B.Dense.max_length

#check ATG.B.Dense.middle
#print ATG.B.Dense.middle
#print axioms ATG.B.Dense.middle

#check ATG.B.Dense.dense_paths
#print ATG.B.Dense.dense_paths
#print axioms ATG.B.Dense.dense_paths

#check ATG.B.Dense.w_bounds
#print ATG.B.Dense.w_bounds
#print axioms ATG.B.Dense.w_bounds

#check ATG.B.Dense.doubles
#print ATG.B.Dense.doubles
#print axioms ATG.B.Dense.doubles

#check ATG.B.Dense.constant_shift
#print ATG.B.Dense.constant_shift
#print axioms ATG.B.Dense.constant_shift

#check ATG.B.Dense.mark
#print ATG.B.Dense.mark
#print axioms ATG.B.Dense.mark

#check ATG.B.Dense.Edge
#print ATG.B.Dense.Edge
#print axioms ATG.B.Dense.Edge

#check ATG.B.Dense.flip
#print ATG.B.Dense.flip
#print axioms ATG.B.Dense.flip

#check ATG.B.Dense.lift_edge
#print ATG.B.Dense.lift_edge
#print axioms ATG.B.Dense.lift_edge

#check ATG.B.Dense.switch_edge
#print ATG.B.Dense.switch_edge
#print axioms ATG.B.Dense.switch_edge

#check ATG.B.Dense.path
#print ATG.B.Dense.path
#print axioms ATG.B.Dense.path

#check ATG.B.Dense.turn
#print ATG.B.Dense.turn
#print axioms ATG.B.Dense.turn

#check ATG.B.Dense.copy
#print ATG.B.Dense.copy
#print axioms ATG.B.Dense.copy

#check ATG.B.Dense.turn_lt
#print ATG.B.Dense.turn_lt
#print axioms ATG.B.Dense.turn_lt

#check ATG.B.Dense.unfold_turn
#print ATG.B.Dense.unfold_turn
#print axioms ATG.B.Dense.unfold_turn

#check ATG.B.Dense.next
#print ATG.B.Dense.next
#print axioms ATG.B.Dense.next

#check ATG.B.Dense.fold_cycle
#print ATG.B.Dense.fold_cycle
#print axioms ATG.B.Dense.fold_cycle

#check ATG.B.Dense.Slot
#print ATG.B.Dense.Slot
#print axioms ATG.B.Dense.Slot

#check ATG.B.Dense.areas
#print ATG.B.Dense.areas
#print axioms ATG.B.Dense.areas

#check ATG.B.Dense.Sorted
#print ATG.B.Dense.Sorted
#print axioms ATG.B.Dense.Sorted

#check ATG.B.Dense.union_paths
#print ATG.B.Dense.union_paths
#print axioms ATG.B.Dense.union_paths

#check ATG.B.Dense.unit_path
#print ATG.B.Dense.unit_path
#print axioms ATG.B.Dense.unit_path

#check ATG.B.Dense.link
#print ATG.B.Dense.link
#print axioms ATG.B.Dense.link

#check ATG.B.Dense.connect
#print ATG.B.Dense.connect
#print axioms ATG.B.Dense.connect

#check ATG.B.Dense.used
#print ATG.B.Dense.used
#print axioms ATG.B.Dense.used

#check ATG.B.Dense.tour
#print ATG.B.Dense.tour
#print axioms ATG.B.Dense.tour

#check ATG.B.Peaks.free
#print ATG.B.Peaks.free
#print axioms ATG.B.Peaks.free

#check ATG.B.Peaks.budgeted
#print ATG.B.Peaks.budgeted
#print axioms ATG.B.Peaks.budgeted

#check ATG.B.Peaks.free_gap
#print ATG.B.Peaks.free_gap
#print axioms ATG.B.Peaks.free_gap

#check ATG.B.Peaks.capped_gap
#print ATG.B.Peaks.capped_gap
#print axioms ATG.B.Peaks.capped_gap

#check ATG.B.Peaks.rational_free
#print ATG.B.Peaks.rational_free
#print axioms ATG.B.Peaks.rational_free

#check ATG.B.Peaks.rational_budget
#print ATG.B.Peaks.rational_budget
#print axioms ATG.B.Peaks.rational_budget

#check ATG.B.Peaks.binding
#print ATG.B.Peaks.binding
#print axioms ATG.B.Peaks.binding

#check ATG.B.Peaks.mesh
#print ATG.B.Peaks.mesh
#print axioms ATG.B.Peaks.mesh

#check ATG.B.Peaks.lattice_law
#print ATG.B.Peaks.lattice_law
#print axioms ATG.B.Peaks.lattice_law

#check ATG.B.Peaks.equal
#print ATG.B.Peaks.equal
#print axioms ATG.B.Peaks.equal

#check ATG.B.Peaks.examples
#print ATG.B.Peaks.examples
#print axioms ATG.B.Peaks.examples

#check ATG.B.Dense.sum_pair
#print ATG.B.Dense.sum_pair
#print axioms ATG.B.Dense.sum_pair

#check ATG.B.Dense.sum_amount
#print ATG.B.Dense.sum_amount
#print axioms ATG.B.Dense.sum_amount

#check ATG.B.Dense.rebate
#print ATG.B.Dense.rebate
#print axioms ATG.B.Dense.rebate

#check ATG.B.Dense.recurrence
#print ATG.B.Dense.recurrence
#print axioms ATG.B.Dense.recurrence

#check ATG.B.Dense.longest
#print ATG.B.Dense.longest
#print axioms ATG.B.Dense.longest

#check ATG.B.Dense.OddCycle
#print ATG.B.Dense.OddCycle
#print axioms ATG.B.Dense.OddCycle

#check ATG.B.Dense.odd_of_middle
#print ATG.B.Dense.odd_of_middle
#print axioms ATG.B.Dense.odd_of_middle

#check ATG.B.Dense.odd_size
#print ATG.B.Dense.odd_size
#print axioms ATG.B.Dense.odd_size

#check ATG.B.Dense.odd_cycles
#print ATG.B.Dense.odd_cycles
#print axioms ATG.B.Dense.odd_cycles

#check ATG.B.Peaks.normalized
#print ATG.B.Peaks.normalized
#print axioms ATG.B.Peaks.normalized

#check ATG.B.Peaks.oscillates
#print ATG.B.Peaks.oscillates
#print axioms ATG.B.Peaks.oscillates

#check ATG.B.Peaks.falling
#print ATG.B.Peaks.falling
#print axioms ATG.B.Peaks.falling

#check ATG.B.Peaks.log_normalized
#print ATG.B.Peaks.log_normalized
#print axioms ATG.B.Peaks.log_normalized

#check ATG.B.Peaks.jumps
#print ATG.B.Peaks.jumps
#print axioms ATG.B.Peaks.jumps

#check ATG.B.Peaks.spread
#print ATG.B.Peaks.spread
#print axioms ATG.B.Peaks.spread

#check ATG.B.Peaks.recurrent
#print ATG.B.Peaks.recurrent
#print axioms ATG.B.Peaks.recurrent

#check ATG.B.Dense.path_bound
#print ATG.B.Dense.path_bound
#print axioms ATG.B.Dense.path_bound

#check ATG.B.Peaks.match_factor
#print ATG.B.Peaks.match_factor
#print axioms ATG.B.Peaks.match_factor

#check ATG.B.Peaks.penalty
#print ATG.B.Peaks.penalty
#print axioms ATG.B.Peaks.penalty

#check ATG.B.Peaks.radius
#print ATG.B.Peaks.radius
#print axioms ATG.B.Peaks.radius

#check ATG.B.Peaks.code
#print ATG.B.Peaks.code
#print axioms ATG.B.Peaks.code

#check ATG.B.Peaks.encoded
#print ATG.B.Peaks.encoded
#print axioms ATG.B.Peaks.encoded

#check ATG.B.Peaks.bounded_shift
#print ATG.B.Peaks.bounded_shift
#print axioms ATG.B.Peaks.bounded_shift

#check ATG.B.Peaks.free_codes
#print ATG.B.Peaks.free_codes
#print axioms ATG.B.Peaks.free_codes

#check ATG.B.Peaks.capped_codes
#print ATG.B.Peaks.capped_codes
#print axioms ATG.B.Peaks.capped_codes

#check ATG.B.Dense.Good
#print ATG.B.Dense.Good
#print axioms ATG.B.Dense.Good

#check ATG.B.Dense.extend
#print ATG.B.Dense.extend
#print axioms ATG.B.Dense.extend

#check ATG.B.Dense.attach
#print ATG.B.Dense.attach
#print axioms ATG.B.Dense.attach

#check ATG.B.Dense.bit
#print ATG.B.Dense.bit
#print axioms ATG.B.Dense.bit

#check ATG.B.Dense.tint
#print ATG.B.Dense.tint
#print axioms ATG.B.Dense.tint

#check ATG.B.Dense.top
#print ATG.B.Dense.top
#print axioms ATG.B.Dense.top

#check ATG.B.Dense.below
#print ATG.B.Dense.below
#print axioms ATG.B.Dense.below

#check ATG.B.Dense.top_good
#print ATG.B.Dense.top_good
#print axioms ATG.B.Dense.top_good

#check ATG.B.Dense.below_good
#print ATG.B.Dense.below_good
#print axioms ATG.B.Dense.below_good

#check ATG.B.Dense.descend
#print ATG.B.Dense.descend
#print axioms ATG.B.Dense.descend

#check ATG.B.Dense.near
#print ATG.B.Dense.near
#print axioms ATG.B.Dense.near

#check ATG.B.Dense.separate
#print ATG.B.Dense.separate
#print axioms ATG.B.Dense.separate

#check ATG.B.Dense.distinct
#print ATG.B.Dense.distinct
#print axioms ATG.B.Dense.distinct

#check ATG.B.Dense.reverse_distinct
#print ATG.B.Dense.reverse_distinct
#print axioms ATG.B.Dense.reverse_distinct

#check ATG.B.Dense.pair
#print ATG.B.Dense.pair
#print axioms ATG.B.Dense.pair

#check ATG.B.Dense.reserve
#print ATG.B.Dense.reserve
#print axioms ATG.B.Dense.reserve

#check ATG.B.Dense.tax
#print ATG.B.Dense.tax
#print axioms ATG.B.Dense.tax

#check ATG.B.Dense.cut
#print ATG.B.Dense.cut
#print axioms ATG.B.Dense.cut

#check ATG.B.Dense.base
#print ATG.B.Dense.base
#print axioms ATG.B.Dense.base

#check ATG.B.Dense.amount
#print ATG.B.Dense.amount
#print axioms ATG.B.Dense.amount

#check ATG.B.Dense.gain
#print ATG.B.Dense.gain
#print axioms ATG.B.Dense.gain

#check ATG.B.Dense.base_pos
#print ATG.B.Dense.base_pos
#print axioms ATG.B.Dense.base_pos

#check ATG.B.Dense.pair_cases
#print ATG.B.Dense.pair_cases
#print axioms ATG.B.Dense.pair_cases

#check ATG.B.Dense.pair_le
#print ATG.B.Dense.pair_le
#print axioms ATG.B.Dense.pair_le

#check ATG.B.Dense.pair_eq
#print ATG.B.Dense.pair_eq
#print axioms ATG.B.Dense.pair_eq

#check ATG.B.Dense.small
#print ATG.B.Dense.small
#print axioms ATG.B.Dense.small

#check ATG.B.Dense.active
#print ATG.B.Dense.active
#print axioms ATG.B.Dense.active

#check ATG.B.Crown.leftFactor
#print ATG.B.Crown.leftFactor
#print axioms ATG.B.Crown.leftFactor

#check ATG.B.Crown.rightFactor
#print ATG.B.Crown.rightFactor
#print axioms ATG.B.Crown.rightFactor

#check ATG.B.Crown.left_pos
#print ATG.B.Crown.left_pos
#print axioms ATG.B.Crown.left_pos

#check ATG.B.Crown.right_pos
#print ATG.B.Crown.right_pos
#print axioms ATG.B.Crown.right_pos

#check ATG.B.Crown.factorize
#print ATG.B.Crown.factorize
#print axioms ATG.B.Crown.factorize

#check ATG.B.Crown.tied
#print ATG.B.Crown.tied
#print axioms ATG.B.Crown.tied

#check ATG.B.Crown.exact_scaling
#print ATG.B.Crown.exact_scaling
#print axioms ATG.B.Crown.exact_scaling

#check ATG.B.Crown.possible
#print ATG.B.Crown.possible
#print axioms ATG.B.Crown.possible

#check ATG.B.Covers.half
#print ATG.B.Covers.half
#print axioms ATG.B.Covers.half

#check ATG.B.Covers.log_bounds
#print ATG.B.Covers.log_bounds
#print axioms ATG.B.Covers.log_bounds

#check ATG.B.Covers.lg
#print ATG.B.Covers.lg
#print axioms ATG.B.Covers.lg

#check ATG.B.Covers.binary_bound
#print ATG.B.Covers.binary_bound
#print axioms ATG.B.Covers.binary_bound

#check ATG.B.Covers.coefficient
#print ATG.B.Covers.coefficient
#print axioms ATG.B.Covers.coefficient

#check ATG.B.Covers.clique_counts
#print ATG.B.Covers.clique_counts
#print axioms ATG.B.Covers.clique_counts

#check ATG.B.Covers.sample_counts
#print ATG.B.Covers.sample_counts
#print axioms ATG.B.Covers.sample_counts

#check ATG.B.Dense.F
#print ATG.B.Dense.F
#print axioms ATG.B.Dense.F

#check ATG.B.Dense.M
#print ATG.B.Dense.M
#print axioms ATG.B.Dense.M

#check ATG.B.Dense.Region
#print ATG.B.Dense.Region
#print axioms ATG.B.Dense.Region

#check ATG.B.Dense.Walk
#print ATG.B.Dense.Walk
#print axioms ATG.B.Dense.Walk

#check ATG.B.Dense.Piece
#print ATG.B.Dense.Piece
#print axioms ATG.B.Dense.Piece

#check ATG.B.Dense.Avoid
#print ATG.B.Dense.Avoid
#print axioms ATG.B.Dense.Avoid

#check ATG.B.Dense.mono
#print ATG.B.Dense.mono
#print axioms ATG.B.Dense.mono

#check ATG.B.Dense.glue
#print ATG.B.Dense.glue
#print axioms ATG.B.Dense.glue

#check ATG.B.Dense.single
#print ATG.B.Dense.single
#print axioms ATG.B.Dense.single

#check ATG.B.Dense.trace
#print ATG.B.Dense.trace
#print axioms ATG.B.Dense.trace

#check ATG.B.Sharp.upTo
#print ATG.B.Sharp.upTo
#print axioms ATG.B.Sharp.upTo

#check ATG.B.Sharp.comparison
#print ATG.B.Sharp.comparison
#print axioms ATG.B.Sharp.comparison

#check ATG.B.Sharp.upper
#print ATG.B.Sharp.upper
#print axioms ATG.B.Sharp.upper

#check ATG.B.Sharp.compare
#print ATG.B.Sharp.compare
#print axioms ATG.B.Sharp.compare

#check ATG.B.Sharp.model_log
#print ATG.B.Sharp.model_log
#print axioms ATG.B.Sharp.model_log

#check ATG.B.Sharp.sample_count
#print ATG.B.Sharp.sample_count
#print axioms ATG.B.Sharp.sample_count

#check ATG.B.Sharp.unrestricted
#print ATG.B.Sharp.unrestricted
#print axioms ATG.B.Sharp.unrestricted

#check ATG.B.Sharp.window
#print ATG.B.Sharp.window
#print axioms ATG.B.Sharp.window

#check ATG.B.Sharp.budget
#print ATG.B.Sharp.budget
#print axioms ATG.B.Sharp.budget

#check ATG.B.Sharp.selected
#print ATG.B.Sharp.selected
#print axioms ATG.B.Sharp.selected

#check ATG.B.Sharp.rounding
#print ATG.B.Sharp.rounding
#print axioms ATG.B.Sharp.rounding

#check ATG.B.Sharp.rounded
#print ATG.B.Sharp.rounded
#print axioms ATG.B.Sharp.rounded

#check ATG.B.Sharp.deterministic
#print ATG.B.Sharp.deterministic
#print axioms ATG.B.Sharp.deterministic

#check ATG.B.Sharp.score
#print ATG.B.Sharp.score
#print axioms ATG.B.Sharp.score

#check ATG.B.Sharp.adjusted_cost
#print ATG.B.Sharp.adjusted_cost
#print axioms ATG.B.Sharp.adjusted_cost

#check ATG.B.Sharp.balance
#print ATG.B.Sharp.balance
#print axioms ATG.B.Sharp.balance

#check ATG.B.Sharp.window_lower
#print ATG.B.Sharp.window_lower
#print axioms ATG.B.Sharp.window_lower

#check ATG.B.Sharp.fixed_lower
#print ATG.B.Sharp.fixed_lower
#print axioms ATG.B.Sharp.fixed_lower

#check ATG.B.Sharp.slack_size
#print ATG.B.Sharp.slack_size
#print axioms ATG.B.Sharp.slack_size

#check ATG.B.Sharp.floor_window
#print ATG.B.Sharp.floor_window
#print axioms ATG.B.Sharp.floor_window

#check ATG.B.Sharp.budget_lower
#print ATG.B.Sharp.budget_lower
#print axioms ATG.B.Sharp.budget_lower

#check ATG.B.Sharp.strict_tangent
#print ATG.B.Sharp.strict_tangent
#print axioms ATG.B.Sharp.strict_tangent

#check ATG.B.Sharp.optimal_iff
#print ATG.B.Sharp.optimal_iff
#print axioms ATG.B.Sharp.optimal_iff

#check ATG.B.Sharp.tight_unique
#print ATG.B.Sharp.tight_unique
#print axioms ATG.B.Sharp.tight_unique

#check ATG.B.Sharp.transition
#print ATG.B.Sharp.transition
#print axioms ATG.B.Sharp.transition

#check ATG.B.Sharp.strict_loss
#print ATG.B.Sharp.strict_loss
#print axioms ATG.B.Sharp.strict_loss

#check ATG.B.Sharp.floor_cap
#print ATG.B.Sharp.floor_cap
#print axioms ATG.B.Sharp.floor_cap

#check ATG.B.Sharp.budget_limit
#print ATG.B.Sharp.budget_limit
#print axioms ATG.B.Sharp.budget_limit

#check ATG.B.Sharp.compact
#print ATG.B.Sharp.compact
#print axioms ATG.B.Sharp.compact

#check ATG.B.Sharp.fixed
#print ATG.B.Sharp.fixed
#print axioms ATG.B.Sharp.fixed

#check ATG.B.Sharp.samples_upper
#print ATG.B.Sharp.samples_upper
#print axioms ATG.B.Sharp.samples_upper

#check ATG.B.Sharp.samples
#print ATG.B.Sharp.samples
#print axioms ATG.B.Sharp.samples

#check ATG.B.Sharp.slope
#print ATG.B.Sharp.slope
#print axioms ATG.B.Sharp.slope

#check ATG.B.Sharp.slope_ne
#print ATG.B.Sharp.slope_ne
#print axioms ATG.B.Sharp.slope_ne

#check ATG.B.Sharp.log_gap
#print ATG.B.Sharp.log_gap
#print axioms ATG.B.Sharp.log_gap

#check ATG.B.Sharp.gap_identity
#print ATG.B.Sharp.gap_identity
#print axioms ATG.B.Sharp.gap_identity

#check ATG.B.Sharp.entropy_gap
#print ATG.B.Sharp.entropy_gap
#print axioms ATG.B.Sharp.entropy_gap

#check ATG.B.Sharp.square_small
#print ATG.B.Sharp.square_small
#print axioms ATG.B.Sharp.square_small

#check ATG.B.Sharp.window_scale
#print ATG.B.Sharp.window_scale
#print axioms ATG.B.Sharp.window_scale

#check ATG.B.Sharp.moved
#print ATG.B.Sharp.moved
#print axioms ATG.B.Sharp.moved

#check ATG.B.Dense.Central.combine_le
#print ATG.B.Dense.Central.combine_le
#print axioms ATG.B.Dense.Central.combine_le

#check ATG.B.Dense.Central.combine
#print ATG.B.Dense.Central.combine
#print axioms ATG.B.Dense.Central.combine

#check ATG.B.Dense.Central.big_ratio
#print ATG.B.Dense.Central.big_ratio
#print axioms ATG.B.Dense.Central.big_ratio

#check ATG.B.Dense.Central.numeric_cycles
#print ATG.B.Dense.Central.numeric_cycles
#print axioms ATG.B.Dense.Central.numeric_cycles
#check ATG.B.Dense.Central.numeric_shift
#print ATG.B.Dense.Central.numeric_shift
#print axioms ATG.B.Dense.Central.numeric_shift

#check ATG.B.Dense.Central.eventual_cycles
#print ATG.B.Dense.Central.eventual_cycles
#print axioms ATG.B.Dense.Central.eventual_cycles
#check ATG.B.Dense.Central.eventual_shift
#print ATG.B.Dense.Central.eventual_shift
#print axioms ATG.B.Dense.Central.eventual_shift

#check ATG.B.Peaks.gap
#print ATG.B.Peaks.gap
#print axioms ATG.B.Peaks.gap

#check ATG.B.Peaks.spaced
#print ATG.B.Peaks.spaced
#print axioms ATG.B.Peaks.spaced

#check ATG.B.Peaks.shifts
#print ATG.B.Peaks.shifts
#print axioms ATG.B.Peaks.shifts

#check ATG.B.Peaks.deltaL
#print ATG.B.Peaks.deltaL
#print axioms ATG.B.Peaks.deltaL

#check ATG.B.Peaks.deltaR
#print ATG.B.Peaks.deltaR
#print axioms ATG.B.Peaks.deltaR

#check ATG.B.Peaks.commensurable
#print ATG.B.Peaks.commensurable
#print axioms ATG.B.Peaks.commensurable

#check ATG.B.Peaks.lattice
#print ATG.B.Peaks.lattice
#print axioms ATG.B.Peaks.lattice

#check ATG.B.Peaks.rational_gap
#print ATG.B.Peaks.rational_gap
#print axioms ATG.B.Peaks.rational_gap

#check ATG.B.Peaks.binding_gap
#print ATG.B.Peaks.binding_gap
#print axioms ATG.B.Peaks.binding_gap

#check ATG.B.Dense.portal
#print ATG.B.Dense.portal
#print axioms ATG.B.Dense.portal

#check ATG.B.Dense.Label
#print ATG.B.Dense.Label
#print axioms ATG.B.Dense.Label

#check ATG.B.Dense.encode
#print ATG.B.Dense.encode
#print axioms ATG.B.Dense.encode

#check ATG.B.Dense.portal_good
#print ATG.B.Dense.portal_good
#print axioms ATG.B.Dense.portal_good

#check ATG.B.Dense.sorted
#print ATG.B.Dense.sorted
#print axioms ATG.B.Dense.sorted

#check ATG.B.Dense.dock
#print ATG.B.Dense.dock
#print axioms ATG.B.Dense.dock

#check ATG.B.Dense.transit
#print ATG.B.Dense.transit
#print axioms ATG.B.Dense.transit

#check ATG.B.Dense.options
#print ATG.B.Dense.options
#print axioms ATG.B.Dense.options

#check ATG.B.Dense.Recurs
#print ATG.B.Dense.Recurs
#print axioms ATG.B.Dense.Recurs

#check ATG.B.Dense.Family
#print ATG.B.Dense.Family
#print axioms ATG.B.Dense.Family

#check ATG.B.Dense.fallback
#print ATG.B.Dense.fallback
#print axioms ATG.B.Dense.fallback

#check ATG.B.Dense.build
#print ATG.B.Dense.build
#print axioms ATG.B.Dense.build

#check ATG.B.Dense.traversal
#print ATG.B.Dense.traversal
#print axioms ATG.B.Dense.traversal

#check ATG.B.Dense.vandermonde
#print ATG.B.Dense.vandermonde
#print axioms ATG.B.Dense.vandermonde

#check ATG.B.Dense.layer
#print ATG.B.Dense.layer
#print axioms ATG.B.Dense.layer

#check ATG.B.Dense.bad_weight
#print ATG.B.Dense.bad_weight
#print axioms ATG.B.Dense.bad_weight

#check ATG.B.Dense.down
#print ATG.B.Dense.down
#print axioms ATG.B.Dense.down

#check ATG.B.Dense.low_mass
#print ATG.B.Dense.low_mass
#print axioms ATG.B.Dense.low_mass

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

#check ATG.Projective.singular_product_bound
#print ATG.Projective.singular_product_bound
#print axioms ATG.Projective.singular_product_bound

#check ATG.Projective.singular_product
#print ATG.Projective.singular_product
#print axioms ATG.Projective.singular_product

#check ATG.Projective.singular_count_ratio
#print ATG.Projective.singular_count_ratio
#print axioms ATG.Projective.singular_count_ratio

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

#check ATG.Projective.alphabet_losses
#print ATG.Projective.alphabet_losses
#print axioms ATG.Projective.alphabet_losses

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

#check ATG.Projective.realizes_thin
#print ATG.Projective.realizes_thin
#print axioms ATG.Projective.realizes_thin

#check ATG.Projective.Routine.thin
#print ATG.Projective.Routine.thin
#print axioms ATG.Projective.Routine.thin

#check ATG.Projective.Layer
#print ATG.Projective.Layer
#print axioms ATG.Projective.Layer

#check ATG.Projective.Layer.routine
#print ATG.Projective.Layer.routine
#print axioms ATG.Projective.Layer.routine

#check ATG.Projective.layer_sum
#print ATG.Projective.layer_sum
#print axioms ATG.Projective.layer_sum

#check ATG.Projective.batch_layer
#print ATG.Projective.batch_layer
#print axioms ATG.Projective.batch_layer

#check ATG.Projective.Layer.cover
#print ATG.Projective.Layer.cover
#print axioms ATG.Projective.Layer.cover

#check ATG.Projective.cycle_layer
#print ATG.Projective.cycle_layer
#print axioms ATG.Projective.cycle_layer

#check ATG.Projective.Depth
#print ATG.Projective.Depth
#print axioms ATG.Projective.Depth

#check ATG.Projective.Depth.routine
#print ATG.Projective.Depth.routine
#print axioms ATG.Projective.Depth.routine

#check ATG.Projective.Depth.weaken
#print ATG.Projective.Depth.weaken
#print axioms ATG.Projective.Depth.weaken

#check ATG.Projective.Depth.discard
#print ATG.Projective.Depth.discard
#print axioms ATG.Projective.Depth.discard

#check ATG.Projective.eight_depth
#print ATG.Projective.eight_depth
#print axioms ATG.Projective.eight_depth

#check ATG.Projective.gain_depth
#print ATG.Projective.gain_depth
#print axioms ATG.Projective.gain_depth

#check ATG.Projective.signMove
#print ATG.Projective.signMove
#print axioms ATG.Projective.signMove

#check ATG.Projective.Elementary
#print ATG.Projective.Elementary
#print axioms ATG.Projective.Elementary

#check ATG.Projective.elementaryDec
#print ATG.Projective.elementaryDec
#print axioms ATG.Projective.elementaryDec

#check ATG.Projective.signMove_valid
#print ATG.Projective.signMove_valid
#print axioms ATG.Projective.signMove_valid

#check ATG.Projective.Remains
#print ATG.Projective.Remains
#print axioms ATG.Projective.Remains

#check ATG.Projective.carry_digit
#print ATG.Projective.carry_digit
#print axioms ATG.Projective.carry_digit

#check ATG.Projective.carry_sum
#print ATG.Projective.carry_sum
#print axioms ATG.Projective.carry_sum

#check ATG.Projective.peel_move
#print ATG.Projective.peel_move
#print axioms ATG.Projective.peel_move

#check ATG.Projective.Split
#print ATG.Projective.Split
#print axioms ATG.Projective.Split

#check ATG.Projective.line_decompose
#print ATG.Projective.line_decompose
#print axioms ATG.Projective.line_decompose

#check ATG.Projective.Split.realizes
#print ATG.Projective.Split.realizes
#print axioms ATG.Projective.Split.realizes

#check ATG.Projective.line_iff
#print ATG.Projective.line_iff
#print axioms ATG.Projective.line_iff

#check ATG.Projective.short2Batch1
#print ATG.Projective.short2Batch1
#print axioms ATG.Projective.short2Batch1

#check ATG.Projective.short2State1
#print ATG.Projective.short2State1
#print axioms ATG.Projective.short2State1

#check ATG.Projective.short2Stage1
#print ATG.Projective.short2Stage1
#print axioms ATG.Projective.short2Stage1

#check ATG.Projective.short2Patterns1
#print ATG.Projective.short2Patterns1
#print axioms ATG.Projective.short2Patterns1

#check ATG.Projective.short2Compression1
#print ATG.Projective.short2Compression1
#print axioms ATG.Projective.short2Compression1

#check ATG.Projective.short2Batch2
#print ATG.Projective.short2Batch2
#print axioms ATG.Projective.short2Batch2

#check ATG.Projective.short2State2
#print ATG.Projective.short2State2
#print axioms ATG.Projective.short2State2

#check ATG.Projective.short2Stage2
#print ATG.Projective.short2Stage2
#print axioms ATG.Projective.short2Stage2

#check ATG.Projective.short2Patterns2
#print ATG.Projective.short2Patterns2
#print axioms ATG.Projective.short2Patterns2

#check ATG.Projective.short2Compression2
#print ATG.Projective.short2Compression2
#print axioms ATG.Projective.short2Compression2

#check ATG.Projective.short2Volumes
#print ATG.Projective.short2Volumes
#print axioms ATG.Projective.short2Volumes

#check ATG.Projective.short2Enough
#print ATG.Projective.short2Enough
#print axioms ATG.Projective.short2Enough

#check ATG.Projective.short2Depth
#print ATG.Projective.short2Depth
#print axioms ATG.Projective.short2Depth

#check ATG.Projective.short3Batch1
#print ATG.Projective.short3Batch1
#print axioms ATG.Projective.short3Batch1

#check ATG.Projective.short3State1
#print ATG.Projective.short3State1
#print axioms ATG.Projective.short3State1

#check ATG.Projective.short3Stage1
#print ATG.Projective.short3Stage1
#print axioms ATG.Projective.short3Stage1

#check ATG.Projective.short3Patterns1
#print ATG.Projective.short3Patterns1
#print axioms ATG.Projective.short3Patterns1

#check ATG.Projective.short3Compression1
#print ATG.Projective.short3Compression1
#print axioms ATG.Projective.short3Compression1

#check ATG.Projective.short3Batch2
#print ATG.Projective.short3Batch2
#print axioms ATG.Projective.short3Batch2

#check ATG.Projective.short3State2
#print ATG.Projective.short3State2
#print axioms ATG.Projective.short3State2

#check ATG.Projective.short3Stage2
#print ATG.Projective.short3Stage2
#print axioms ATG.Projective.short3Stage2

#check ATG.Projective.short3Patterns2
#print ATG.Projective.short3Patterns2
#print axioms ATG.Projective.short3Patterns2

#check ATG.Projective.short3Compression2
#print ATG.Projective.short3Compression2
#print axioms ATG.Projective.short3Compression2

#check ATG.Projective.short3Batch3
#print ATG.Projective.short3Batch3
#print axioms ATG.Projective.short3Batch3

#check ATG.Projective.short3State3
#print ATG.Projective.short3State3
#print axioms ATG.Projective.short3State3

#check ATG.Projective.short3Stage3
#print ATG.Projective.short3Stage3
#print axioms ATG.Projective.short3Stage3

#check ATG.Projective.short3Patterns3
#print ATG.Projective.short3Patterns3
#print axioms ATG.Projective.short3Patterns3

#check ATG.Projective.short3Compression3
#print ATG.Projective.short3Compression3
#print axioms ATG.Projective.short3Compression3

#check ATG.Projective.short3Volumes
#print ATG.Projective.short3Volumes
#print axioms ATG.Projective.short3Volumes

#check ATG.Projective.short3Enough
#print ATG.Projective.short3Enough
#print axioms ATG.Projective.short3Enough

#check ATG.Projective.short3Depth
#print ATG.Projective.short3Depth
#print axioms ATG.Projective.short3Depth

#check ATG.Projective.short4Batch1
#print ATG.Projective.short4Batch1
#print axioms ATG.Projective.short4Batch1

#check ATG.Projective.short4State1
#print ATG.Projective.short4State1
#print axioms ATG.Projective.short4State1

#check ATG.Projective.short4Stage1
#print ATG.Projective.short4Stage1
#print axioms ATG.Projective.short4Stage1

#check ATG.Projective.short4Patterns1
#print ATG.Projective.short4Patterns1
#print axioms ATG.Projective.short4Patterns1

#check ATG.Projective.short4Compression1
#print ATG.Projective.short4Compression1
#print axioms ATG.Projective.short4Compression1

#check ATG.Projective.short4Batch2
#print ATG.Projective.short4Batch2
#print axioms ATG.Projective.short4Batch2

#check ATG.Projective.short4State2
#print ATG.Projective.short4State2
#print axioms ATG.Projective.short4State2

#check ATG.Projective.short4Stage2
#print ATG.Projective.short4Stage2
#print axioms ATG.Projective.short4Stage2

#check ATG.Projective.short4Patterns2
#print ATG.Projective.short4Patterns2
#print axioms ATG.Projective.short4Patterns2

#check ATG.Projective.short4Compression2
#print ATG.Projective.short4Compression2
#print axioms ATG.Projective.short4Compression2

#check ATG.Projective.short4Batch3
#print ATG.Projective.short4Batch3
#print axioms ATG.Projective.short4Batch3

#check ATG.Projective.short4State3
#print ATG.Projective.short4State3
#print axioms ATG.Projective.short4State3

#check ATG.Projective.short4Stage3
#print ATG.Projective.short4Stage3
#print axioms ATG.Projective.short4Stage3

#check ATG.Projective.short4Patterns3
#print ATG.Projective.short4Patterns3
#print axioms ATG.Projective.short4Patterns3

#check ATG.Projective.short4Compression3
#print ATG.Projective.short4Compression3
#print axioms ATG.Projective.short4Compression3

#check ATG.Projective.short4Batch4
#print ATG.Projective.short4Batch4
#print axioms ATG.Projective.short4Batch4

#check ATG.Projective.short4State4
#print ATG.Projective.short4State4
#print axioms ATG.Projective.short4State4

#check ATG.Projective.short4Stage4
#print ATG.Projective.short4Stage4
#print axioms ATG.Projective.short4Stage4

#check ATG.Projective.short4Patterns4
#print ATG.Projective.short4Patterns4
#print axioms ATG.Projective.short4Patterns4

#check ATG.Projective.short4Compression4
#print ATG.Projective.short4Compression4
#print axioms ATG.Projective.short4Compression4

#check ATG.Projective.short4Volumes
#print ATG.Projective.short4Volumes
#print axioms ATG.Projective.short4Volumes

#check ATG.Projective.short4Enough
#print ATG.Projective.short4Enough
#print axioms ATG.Projective.short4Enough

#check ATG.Projective.short4Depth
#print ATG.Projective.short4Depth
#print axioms ATG.Projective.short4Depth

#check ATG.Projective.score
#print ATG.Projective.score
#print axioms ATG.Projective.score

#check ATG.Projective.clamped
#print ATG.Projective.clamped
#print axioms ATG.Projective.clamped

#check ATG.Projective.Bridge
#print ATG.Projective.Bridge
#print axioms ATG.Projective.Bridge

#check ATG.Projective.bridgeDec
#print ATG.Projective.bridgeDec
#print axioms ATG.Projective.bridgeDec

#check ATG.Projective.score_line
#print ATG.Projective.score_line
#print axioms ATG.Projective.score_line

#check ATG.Projective.score_add
#print ATG.Projective.score_add
#print axioms ATG.Projective.score_add

#check ATG.Projective.score_mono
#print ATG.Projective.score_mono
#print axioms ATG.Projective.score_mono

#check ATG.Projective.score_volume
#print ATG.Projective.score_volume
#print axioms ATG.Projective.score_volume

#check ATG.Projective.score_launch
#print ATG.Projective.score_launch
#print axioms ATG.Projective.score_launch

#check ATG.Projective.score_goal
#print ATG.Projective.score_goal
#print axioms ATG.Projective.score_goal

#check ATG.Projective.Layer.score_le
#print ATG.Projective.Layer.score_le
#print axioms ATG.Projective.Layer.score_le

#check ATG.Projective.WeightPath
#print ATG.Projective.WeightPath
#print axioms ATG.Projective.WeightPath

#check ATG.Projective.Depth.score_le
#print ATG.Projective.Depth.score_le
#print axioms ATG.Projective.Depth.score_le

#check ATG.Projective.Depth.ratio
#print ATG.Projective.Depth.ratio
#print axioms ATG.Projective.Depth.ratio

#check ATG.Projective.holeStart
#print ATG.Projective.holeStart
#print axioms ATG.Projective.holeStart

#check ATG.Projective.holeEnd
#print ATG.Projective.holeEnd
#print axioms ATG.Projective.holeEnd

#check ATG.Projective.holeCenter
#print ATG.Projective.holeCenter
#print axioms ATG.Projective.holeCenter

#check ATG.Projective.hole_bridge
#print ATG.Projective.hole_bridge
#print axioms ATG.Projective.hole_bridge

#check ATG.Projective.hole_totals
#print ATG.Projective.hole_totals
#print axioms ATG.Projective.hole_totals

#check ATG.Projective.no_one_stage
#print ATG.Projective.no_one_stage
#print axioms ATG.Projective.no_one_stage

#check ATG.Projective.time2w0
#print ATG.Projective.time2w0
#print axioms ATG.Projective.time2w0

#check ATG.Projective.time2w1
#print ATG.Projective.time2w1
#print axioms ATG.Projective.time2w1

#check ATG.Projective.time2w2
#print ATG.Projective.time2w2
#print axioms ATG.Projective.time2w2

#check ATG.Projective.time2c0
#print ATG.Projective.time2c0
#print axioms ATG.Projective.time2c0

#check ATG.Projective.time2bridge0
#print ATG.Projective.time2bridge0
#print axioms ATG.Projective.time2bridge0

#check ATG.Projective.time2c1
#print ATG.Projective.time2c1
#print axioms ATG.Projective.time2c1

#check ATG.Projective.time2bridge1
#print ATG.Projective.time2bridge1
#print axioms ATG.Projective.time2bridge1

#check ATG.Projective.time2totals
#print ATG.Projective.time2totals
#print axioms ATG.Projective.time2totals

#check ATG.Projective.time2path
#print ATG.Projective.time2path
#print axioms ATG.Projective.time2path

#check ATG.Projective.time3w0
#print ATG.Projective.time3w0
#print axioms ATG.Projective.time3w0

#check ATG.Projective.time3w1
#print ATG.Projective.time3w1
#print axioms ATG.Projective.time3w1

#check ATG.Projective.time3w2
#print ATG.Projective.time3w2
#print axioms ATG.Projective.time3w2

#check ATG.Projective.time3w3
#print ATG.Projective.time3w3
#print axioms ATG.Projective.time3w3

#check ATG.Projective.time3c0
#print ATG.Projective.time3c0
#print axioms ATG.Projective.time3c0

#check ATG.Projective.time3bridge0
#print ATG.Projective.time3bridge0
#print axioms ATG.Projective.time3bridge0

#check ATG.Projective.time3c1
#print ATG.Projective.time3c1
#print axioms ATG.Projective.time3c1

#check ATG.Projective.time3bridge1
#print ATG.Projective.time3bridge1
#print axioms ATG.Projective.time3bridge1

#check ATG.Projective.time3c2
#print ATG.Projective.time3c2
#print axioms ATG.Projective.time3c2

#check ATG.Projective.time3bridge2
#print ATG.Projective.time3bridge2
#print axioms ATG.Projective.time3bridge2

#check ATG.Projective.time3totals
#print ATG.Projective.time3totals
#print axioms ATG.Projective.time3totals

#check ATG.Projective.time3path
#print ATG.Projective.time3path
#print axioms ATG.Projective.time3path

#check ATG.Projective.time4w0
#print ATG.Projective.time4w0
#print axioms ATG.Projective.time4w0

#check ATG.Projective.time4w1
#print ATG.Projective.time4w1
#print axioms ATG.Projective.time4w1

#check ATG.Projective.time4w2
#print ATG.Projective.time4w2
#print axioms ATG.Projective.time4w2

#check ATG.Projective.time4w3
#print ATG.Projective.time4w3
#print axioms ATG.Projective.time4w3

#check ATG.Projective.time4w4
#print ATG.Projective.time4w4
#print axioms ATG.Projective.time4w4

#check ATG.Projective.time4c0
#print ATG.Projective.time4c0
#print axioms ATG.Projective.time4c0

#check ATG.Projective.time4bridge0
#print ATG.Projective.time4bridge0
#print axioms ATG.Projective.time4bridge0

#check ATG.Projective.time4c1
#print ATG.Projective.time4c1
#print axioms ATG.Projective.time4c1

#check ATG.Projective.time4bridge1
#print ATG.Projective.time4bridge1
#print axioms ATG.Projective.time4bridge1

#check ATG.Projective.time4c2
#print ATG.Projective.time4c2
#print axioms ATG.Projective.time4c2

#check ATG.Projective.time4bridge2
#print ATG.Projective.time4bridge2
#print axioms ATG.Projective.time4bridge2

#check ATG.Projective.time4c3
#print ATG.Projective.time4c3
#print axioms ATG.Projective.time4c3

#check ATG.Projective.time4bridge3
#print ATG.Projective.time4bridge3
#print axioms ATG.Projective.time4bridge3

#check ATG.Projective.time4totals
#print ATG.Projective.time4totals
#print axioms ATG.Projective.time4totals

#check ATG.Projective.time4path
#print ATG.Projective.time4path
#print axioms ATG.Projective.time4path

#check ATG.Projective.MaximumRate
#print ATG.Projective.MaximumRate
#print axioms ATG.Projective.MaximumRate

#check ATG.Projective.depth_zero_or_one
#print ATG.Projective.depth_zero_or_one
#print axioms ATG.Projective.depth_zero_or_one

#check ATG.Projective.depth_two
#print ATG.Projective.depth_two
#print axioms ATG.Projective.depth_two

#check ATG.Projective.depth_three
#print ATG.Projective.depth_three
#print axioms ATG.Projective.depth_three

#check ATG.Projective.depth_four
#print ATG.Projective.depth_four
#print axioms ATG.Projective.depth_four

#check ATG.Projective.depth_five_plus
#print ATG.Projective.depth_five_plus
#print axioms ATG.Projective.depth_five_plus

#check ATG.Projective.sharp_rates
#print ATG.Projective.sharp_rates
#print axioms ATG.Projective.sharp_rates

#check ATG.Projective.unit_depth
#print ATG.Projective.unit_depth
#print axioms ATG.Projective.unit_depth

#check ATG.Projective.best_depth
#print ATG.Projective.best_depth
#print axioms ATG.Projective.best_depth

#check ATG.Projective.stationary_limit
#print ATG.Projective.stationary_limit
#print axioms ATG.Projective.stationary_limit

#check ATG.Projective.depth_numbers
#print ATG.Projective.depth_numbers
#print axioms ATG.Projective.depth_numbers

#check ATG.Projective.weight_examples
#print ATG.Projective.weight_examples
#print axioms ATG.Projective.weight_examples

#check ATG.Projective.bridge_example
#print ATG.Projective.bridge_example
#print axioms ATG.Projective.bridge_example

#check ATG.Projective.short_exact
#print ATG.Projective.short_exact
#print axioms ATG.Projective.short_exact

#check ATG.Projective.equal_groups
#print ATG.Projective.equal_groups
#print axioms ATG.Projective.equal_groups

#check ATG.Projective.term_count
#print ATG.Projective.term_count
#print axioms ATG.Projective.term_count

#check ATG.Projective.log_terms
#print ATG.Projective.log_terms
#print axioms ATG.Projective.log_terms

#check ATG.Projective.invertible_terms
#print ATG.Projective.invertible_terms
#print axioms ATG.Projective.invertible_terms

#check ATG.Projective.invertible_returns
#print ATG.Projective.invertible_returns
#print axioms ATG.Projective.invertible_returns

#check ATG.Projective.oneLetter
#print ATG.Projective.oneLetter
#print axioms ATG.Projective.oneLetter

#check ATG.Projective.twoLetters
#print ATG.Projective.twoLetters
#print axioms ATG.Projective.twoLetters

#check ATG.Projective.firstPairs
#print ATG.Projective.firstPairs
#print axioms ATG.Projective.firstPairs

#check ATG.Projective.lastPairs
#print ATG.Projective.lastPairs
#print axioms ATG.Projective.lastPairs

#check ATG.Projective.shortSource
#print ATG.Projective.shortSource
#print axioms ATG.Projective.shortSource

#check ATG.Projective.shortTarget
#print ATG.Projective.shortTarget
#print axioms ATG.Projective.shortTarget

#check ATG.Projective.middlePair
#print ATG.Projective.middlePair
#print axioms ATG.Projective.middlePair

#check ATG.Projective.afterPair
#print ATG.Projective.afterPair
#print axioms ATG.Projective.afterPair

#check ATG.Projective.one_cover
#print ATG.Projective.one_cover
#print axioms ATG.Projective.one_cover

#check ATG.Projective.two_cover
#print ATG.Projective.two_cover
#print axioms ATG.Projective.two_cover

#check ATG.Projective.trim_words
#print ATG.Projective.trim_words
#print axioms ATG.Projective.trim_words

#check ATG.Projective.short_exact_from
#print ATG.Projective.short_exact_from
#print axioms ATG.Projective.short_exact_from

#check ATG.Projective.letterProject
#print ATG.Projective.letterProject
#print axioms ATG.Projective.letterProject

#check ATG.Projective.pairProject
#print ATG.Projective.pairProject
#print axioms ATG.Projective.pairProject

#check ATG.Projective.one_exact
#print ATG.Projective.one_exact
#print axioms ATG.Projective.one_exact

#check ATG.Projective.two_exact
#print ATG.Projective.two_exact
#print axioms ATG.Projective.two_exact

#check ATG.Projective.pencilBasis
#print ATG.Projective.pencilBasis
#print axioms ATG.Projective.pencilBasis

#check ATG.Projective.basis_drop
#print ATG.Projective.basis_drop
#print axioms ATG.Projective.basis_drop

#check ATG.Projective.basis_interpolate
#print ATG.Projective.basis_interpolate
#print axioms ATG.Projective.basis_interpolate

#check ATG.Projective.basis_matrices
#print ATG.Projective.basis_matrices
#print axioms ATG.Projective.basis_matrices

#check ATG.Projective.unitList
#print ATG.Projective.unitList
#print axioms ATG.Projective.unitList

#check ATG.Projective.unitList_census
#print ATG.Projective.unitList_census
#print axioms ATG.Projective.unitList_census

#check ATG.Projective.interpolate_move
#print ATG.Projective.interpolate_move
#print axioms ATG.Projective.interpolate_move

#check ATG.Projective.carry_alphabet
#print ATG.Projective.carry_alphabet
#print axioms ATG.Projective.carry_alphabet

#check ATG.Projective.peel_letters
#print ATG.Projective.peel_letters
#print axioms ATG.Projective.peel_letters

#check ATG.Projective.Pieces
#print ATG.Projective.Pieces
#print axioms ATG.Projective.Pieces

#check ATG.Projective.alphabet_split
#print ATG.Projective.alphabet_split
#print axioms ATG.Projective.alphabet_split

#check ATG.Projective.Pieces.realizes
#print ATG.Projective.Pieces.realizes
#print axioms ATG.Projective.Pieces.realizes

#check ATG.Projective.alphabet_iff
#print ATG.Projective.alphabet_iff
#print axioms ATG.Projective.alphabet_iff

#check ATG.Projective.mass
#print ATG.Projective.mass
#print axioms ATG.Projective.mass

#check ATG.Projective.endpoint
#print ATG.Projective.endpoint
#print axioms ATG.Projective.endpoint

#check ATG.Projective.Cheapest
#print ATG.Projective.Cheapest
#print axioms ATG.Projective.Cheapest

#check ATG.Projective.Sorts
#print ATG.Projective.Sorts
#print axioms ATG.Projective.Sorts

#check ATG.Projective.cheapest_exists
#print ATG.Projective.cheapest_exists
#print axioms ATG.Projective.cheapest_exists

#check ATG.Projective.deviation
#print ATG.Projective.deviation
#print axioms ATG.Projective.deviation

#check ATG.Projective.bothEnds
#print ATG.Projective.bothEnds
#print axioms ATG.Projective.bothEnds

#check ATG.Projective.noEnds
#print ATG.Projective.noEnds
#print axioms ATG.Projective.noEnds

#check ATG.Projective.endpoint_count
#print ATG.Projective.endpoint_count
#print axioms ATG.Projective.endpoint_count

#check ATG.Projective.endpoint_cost
#print ATG.Projective.endpoint_cost
#print axioms ATG.Projective.endpoint_cost

#check ATG.Projective.interval_bound
#print ATG.Projective.interval_bound
#print axioms ATG.Projective.interval_bound

#check ATG.Projective.sorted_bound
#print ATG.Projective.sorted_bound
#print axioms ATG.Projective.sorted_bound

#check ATG.Projective.sorted_iff
#print ATG.Projective.sorted_iff
#print axioms ATG.Projective.sorted_iff

#check ATG.Projective.center_iff
#print ATG.Projective.center_iff
#print axioms ATG.Projective.center_iff

#check ATG.Projective.Stock
#print ATG.Projective.Stock
#print axioms ATG.Projective.Stock

#check ATG.Projective.Supports
#print ATG.Projective.Supports
#print axioms ATG.Projective.Supports

#check ATG.Projective.blend
#print ATG.Projective.blend
#print axioms ATG.Projective.blend

#check ATG.Projective.blend_dot
#print ATG.Projective.blend_dot
#print axioms ATG.Projective.blend_dot

#check ATG.Projective.blend_eq
#print ATG.Projective.blend_eq
#print axioms ATG.Projective.blend_eq

#check ATG.Projective.ratios_cross
#print ATG.Projective.ratios_cross
#print axioms ATG.Projective.ratios_cross

#check ATG.Projective.eliminate_count
#print ATG.Projective.eliminate_count
#print axioms ATG.Projective.eliminate_count

#check ATG.Projective.nfold
#print ATG.Projective.nfold
#print axioms ATG.Projective.nfold

#check ATG.Projective.finite_prices
#print ATG.Projective.finite_prices
#print axioms ATG.Projective.finite_prices

#check ATG.Projective.balance_price
#print ATG.Projective.balance_price
#print axioms ATG.Projective.balance_price

#check ATG.Projective.ParallelRule
#print ATG.Projective.ParallelRule
#print axioms ATG.Projective.ParallelRule

#check ATG.Projective.Exec
#print ATG.Projective.Exec
#print axioms ATG.Projective.Exec

#check ATG.Projective.slot
#print ATG.Projective.slot
#print axioms ATG.Projective.slot

#check ATG.Projective.atTime
#print ATG.Projective.atTime
#print axioms ATG.Projective.atTime

#check ATG.Projective.Clocked
#print ATG.Projective.Clocked
#print axioms ATG.Projective.Clocked

#check ATG.Projective.clocked_sum
#print ATG.Projective.clocked_sum
#print axioms ATG.Projective.clocked_sum

#check ATG.Projective.clocked_step
#print ATG.Projective.clocked_step
#print axioms ATG.Projective.clocked_step

#check ATG.Projective.clocked_exec
#print ATG.Projective.clocked_exec
#print axioms ATG.Projective.clocked_exec

#check ATG.Projective.CoversPrice
#print ATG.Projective.CoversPrice
#print axioms ATG.Projective.CoversPrice

#check ATG.Projective.dot_slot
#print ATG.Projective.dot_slot
#print axioms ATG.Projective.dot_slot

#check ATG.Projective.timed_balance
#print ATG.Projective.timed_balance
#print axioms ATG.Projective.timed_balance

#check ATG.Projective.Directions
#print ATG.Projective.Directions
#print axioms ATG.Projective.Directions

#check ATG.Projective.scatter
#print ATG.Projective.scatter
#print axioms ATG.Projective.scatter

#check ATG.Projective.Simultaneous
#print ATG.Projective.Simultaneous
#print axioms ATG.Projective.Simultaneous

#check ATG.Projective.parallel_lines
#print ATG.Projective.parallel_lines
#print axioms ATG.Projective.parallel_lines

#check ATG.Projective.Adjacent
#print ATG.Projective.Adjacent
#print axioms ATG.Projective.Adjacent

#check ATG.Projective.mass_scatter
#print ATG.Projective.mass_scatter
#print axioms ATG.Projective.mass_scatter

#check ATG.Projective.mass_add
#print ATG.Projective.mass_add
#print axioms ATG.Projective.mass_add

#check ATG.Projective.mass_mono
#print ATG.Projective.mass_mono
#print axioms ATG.Projective.mass_mono

#check ATG.Projective.stage_mono
#print ATG.Projective.stage_mono
#print axioms ATG.Projective.stage_mono

#check ATG.Projective.movesAt
#print ATG.Projective.movesAt
#print axioms ATG.Projective.movesAt

#check ATG.Projective.finiteMoves
#print ATG.Projective.finiteMoves
#print axioms ATG.Projective.finiteMoves

#check ATG.Projective.move_runs
#print ATG.Projective.move_runs
#print axioms ATG.Projective.move_runs

#check ATG.Projective.mass_cast
#print ATG.Projective.mass_cast
#print axioms ATG.Projective.mass_cast

#check ATG.Projective.lines_mass
#print ATG.Projective.lines_mass
#print axioms ATG.Projective.lines_mass

#check ATG.Projective.moves_mass
#print ATG.Projective.moves_mass
#print axioms ATG.Projective.moves_mass

#check ATG.Projective.prices_adjacent
#print ATG.Projective.prices_adjacent
#print axioms ATG.Projective.prices_adjacent

#check ATG.Projective.Prices
#print ATG.Projective.Prices
#print axioms ATG.Projective.Prices

#check ATG.Projective.mass_multiple
#print ATG.Projective.mass_multiple
#print axioms ATG.Projective.mass_multiple

#check ATG.Projective.price_drop
#print ATG.Projective.price_drop
#print axioms ATG.Projective.price_drop

#check ATG.Projective.price_upper
#print ATG.Projective.price_upper
#print axioms ATG.Projective.price_upper

#check ATG.Projective.rate_dual
#print ATG.Projective.rate_dual
#print axioms ATG.Projective.rate_dual

#check ATG.Projective.closed_cycle
#print ATG.Projective.closed_cycle
#print axioms ATG.Projective.closed_cycle

#check ATG.Projective.CanShorten
#print ATG.Projective.CanShorten
#print axioms ATG.Projective.CanShorten

#check ATG.Projective.point_le
#print ATG.Projective.point_le
#print axioms ATG.Projective.point_le

#check ATG.Projective.blocked_source
#print ATG.Projective.blocked_source
#print axioms ATG.Projective.blocked_source

#check ATG.Projective.shorten_cycle
#print ATG.Projective.shorten_cycle
#print axioms ATG.Projective.shorten_cycle

#check ATG.Projective.Exec.prepend
#print ATG.Projective.Exec.prepend
#print axioms ATG.Projective.Exec.prepend

#check ATG.Projective.schedule
#print ATG.Projective.schedule
#print axioms ATG.Projective.schedule

#check ATG.Projective.move_count
#print ATG.Projective.move_count
#print axioms ATG.Projective.move_count

#check ATG.Projective.Bundle
#print ATG.Projective.Bundle
#print axioms ATG.Projective.Bundle

#check ATG.Projective.bundle_zero
#print ATG.Projective.bundle_zero
#print axioms ATG.Projective.bundle_zero

#check ATG.Projective.bundle_one
#print ATG.Projective.bundle_one
#print axioms ATG.Projective.bundle_one

#check ATG.Projective.bundle_add
#print ATG.Projective.bundle_add
#print axioms ATG.Projective.bundle_add

#check ATG.Projective.integral_balance
#print ATG.Projective.integral_balance
#print axioms ATG.Projective.integral_balance

#check ATG.Projective.scatter_sum
#print ATG.Projective.scatter_sum
#print axioms ATG.Projective.scatter_sum

#check ATG.Projective.scatter_erase
#print ATG.Projective.scatter_erase
#print axioms ATG.Projective.scatter_erase

#check ATG.Projective.UnitLoss
#print ATG.Projective.UnitLoss
#print axioms ATG.Projective.UnitLoss

#check ATG.Projective.unit_shorten
#print ATG.Projective.unit_shorten
#print axioms ATG.Projective.unit_shorten

#check ATG.Projective.unit_runs
#print ATG.Projective.unit_runs
#print axioms ATG.Projective.unit_runs

#check ATG.Projective.unit_loss
#print ATG.Projective.unit_loss
#print axioms ATG.Projective.unit_loss

#check ATG.Projective.bundle_runs
#print ATG.Projective.bundle_runs
#print axioms ATG.Projective.bundle_runs

#check ATG.Projective.stationary_upper
#print ATG.Projective.stationary_upper
#print axioms ATG.Projective.stationary_upper

#check ATG.Projective.stationary_dual
#print ATG.Projective.stationary_dual
#print axioms ATG.Projective.stationary_dual

#check ATG.Projective.Balanced
#print ATG.Projective.Balanced
#print axioms ATG.Projective.Balanced

#check ATG.Projective.balance_thin
#print ATG.Projective.balance_thin
#print axioms ATG.Projective.balance_thin

#check ATG.Projective.Balanced.parallel
#print ATG.Projective.Balanced.parallel
#print axioms ATG.Projective.Balanced.parallel

#check ATG.Projective.Balanced.chain
#print ATG.Projective.Balanced.chain
#print axioms ATG.Projective.Balanced.chain

#check ATG.Projective.pieces_balance
#print ATG.Projective.pieces_balance
#print axioms ATG.Projective.pieces_balance

#check ATG.Projective.stage_balance
#print ATG.Projective.stage_balance
#print axioms ATG.Projective.stage_balance

#check ATG.Projective.execution_balance
#print ATG.Projective.execution_balance
#print axioms ATG.Projective.execution_balance

#check ATG.Projective.static_iff
#print ATG.Projective.static_iff
#print axioms ATG.Projective.static_iff

#check ATG.Projective.compress_execution
#print ATG.Projective.compress_execution
#print axioms ATG.Projective.compress_execution

#check ATG.Projective.gridPlace
#print ATG.Projective.gridPlace
#print axioms ATG.Projective.gridPlace

#check ATG.Projective.gridLines
#print ATG.Projective.gridLines
#print axioms ATG.Projective.gridLines

#check ATG.Projective.grid_distinct
#print ATG.Projective.grid_distinct
#print axioms ATG.Projective.grid_distinct

#check ATG.Projective.grid_scatter
#print ATG.Projective.grid_scatter
#print axioms ATG.Projective.grid_scatter

#check ATG.Projective.Layer.simultaneous
#print ATG.Projective.Layer.simultaneous
#print axioms ATG.Projective.Layer.simultaneous

#check ATG.Projective.Depth.execution
#print ATG.Projective.Depth.execution
#print axioms ATG.Projective.Depth.execution

#check ATG.Projective.grid_layer
#print ATG.Projective.grid_layer
#print axioms ATG.Projective.grid_layer

#check ATG.Projective.Depth.append_layer
#print ATG.Projective.Depth.append_layer
#print axioms ATG.Projective.Depth.append_layer

#check ATG.Projective.grid_iff
#print ATG.Projective.grid_iff
#print axioms ATG.Projective.grid_iff

#check ATG.Projective.FourTables
#print ATG.Projective.FourTables
#print axioms ATG.Projective.FourTables

#check ATG.Projective.perAxis
#print ATG.Projective.perAxis
#print axioms ATG.Projective.perAxis

#check ATG.Projective.rowLoss
#print ATG.Projective.rowLoss
#print axioms ATG.Projective.rowLoss

#check ATG.Projective.lineTotal
#print ATG.Projective.lineTotal
#print axioms ATG.Projective.lineTotal

#check ATG.Projective.checksBatch
#print ATG.Projective.checksBatch
#print axioms ATG.Projective.checksBatch

#check ATG.Projective.checksBatchDec
#print ATG.Projective.checksBatchDec
#print axioms ATG.Projective.checksBatchDec

#check ATG.Projective.perAxis_layer
#print ATG.Projective.perAxis_layer
#print axioms ATG.Projective.perAxis_layer

#check ATG.Projective.readLoss
#print ATG.Projective.readLoss
#print axioms ATG.Projective.readLoss

#check ATG.Projective.checksLoss
#print ATG.Projective.checksLoss
#print axioms ATG.Projective.checksLoss

#check ATG.Projective.checksLossDec
#print ATG.Projective.checksLossDec
#print axioms ATG.Projective.checksLossDec

#check ATG.Projective.small2Batch1
#print ATG.Projective.small2Batch1
#print axioms ATG.Projective.small2Batch1

#check ATG.Projective.small2State1
#print ATG.Projective.small2State1
#print axioms ATG.Projective.small2State1

#check ATG.Projective.small2Stage1
#print ATG.Projective.small2Stage1
#print axioms ATG.Projective.small2Stage1

#check ATG.Projective.small2Batch2
#print ATG.Projective.small2Batch2
#print axioms ATG.Projective.small2Batch2

#check ATG.Projective.small2State2
#print ATG.Projective.small2State2
#print axioms ATG.Projective.small2State2

#check ATG.Projective.small2Stage2
#print ATG.Projective.small2Stage2
#print axioms ATG.Projective.small2Stage2

#check ATG.Projective.small2Batch3
#print ATG.Projective.small2Batch3
#print axioms ATG.Projective.small2Batch3

#check ATG.Projective.small2State3
#print ATG.Projective.small2State3
#print axioms ATG.Projective.small2State3

#check ATG.Projective.small2Stage3
#print ATG.Projective.small2Stage3
#print axioms ATG.Projective.small2Stage3

#check ATG.Projective.small2Batch4
#print ATG.Projective.small2Batch4
#print axioms ATG.Projective.small2Batch4

#check ATG.Projective.small2State4
#print ATG.Projective.small2State4
#print axioms ATG.Projective.small2State4

#check ATG.Projective.small2Stage4
#print ATG.Projective.small2Stage4
#print axioms ATG.Projective.small2Stage4

#check ATG.Projective.small2Batch5
#print ATG.Projective.small2Batch5
#print axioms ATG.Projective.small2Batch5

#check ATG.Projective.small2State5
#print ATG.Projective.small2State5
#print axioms ATG.Projective.small2State5

#check ATG.Projective.small2Stage5
#print ATG.Projective.small2Stage5
#print axioms ATG.Projective.small2Stage5

#check ATG.Projective.small2Batch6
#print ATG.Projective.small2Batch6
#print axioms ATG.Projective.small2Batch6

#check ATG.Projective.small2State6
#print ATG.Projective.small2State6
#print axioms ATG.Projective.small2State6

#check ATG.Projective.small2Stage6
#print ATG.Projective.small2Stage6
#print axioms ATG.Projective.small2Stage6

#check ATG.Projective.small2Batch7
#print ATG.Projective.small2Batch7
#print axioms ATG.Projective.small2Batch7

#check ATG.Projective.small2Stage7
#print ATG.Projective.small2Stage7
#print axioms ATG.Projective.small2Stage7

#check ATG.Projective.small2Loss
#print ATG.Projective.small2Loss
#print axioms ATG.Projective.small2Loss

#check ATG.Projective.small2Rows
#print ATG.Projective.small2Rows
#print axioms ATG.Projective.small2Rows

#check ATG.Projective.small2Depth
#print ATG.Projective.small2Depth
#print axioms ATG.Projective.small2Depth

#check ATG.Projective.small3Batch1
#print ATG.Projective.small3Batch1
#print axioms ATG.Projective.small3Batch1

#check ATG.Projective.small3State1
#print ATG.Projective.small3State1
#print axioms ATG.Projective.small3State1

#check ATG.Projective.small3Stage1
#print ATG.Projective.small3Stage1
#print axioms ATG.Projective.small3Stage1

#check ATG.Projective.small3Batch2
#print ATG.Projective.small3Batch2
#print axioms ATG.Projective.small3Batch2

#check ATG.Projective.small3State2
#print ATG.Projective.small3State2
#print axioms ATG.Projective.small3State2

#check ATG.Projective.small3Stage2
#print ATG.Projective.small3Stage2
#print axioms ATG.Projective.small3Stage2

#check ATG.Projective.small3Batch3
#print ATG.Projective.small3Batch3
#print axioms ATG.Projective.small3Batch3

#check ATG.Projective.small3State3
#print ATG.Projective.small3State3
#print axioms ATG.Projective.small3State3

#check ATG.Projective.small3Stage3
#print ATG.Projective.small3Stage3
#print axioms ATG.Projective.small3Stage3

#check ATG.Projective.small3Batch4
#print ATG.Projective.small3Batch4
#print axioms ATG.Projective.small3Batch4

#check ATG.Projective.small3State4
#print ATG.Projective.small3State4
#print axioms ATG.Projective.small3State4

#check ATG.Projective.small3Stage4
#print ATG.Projective.small3Stage4
#print axioms ATG.Projective.small3Stage4

#check ATG.Projective.small3Batch5
#print ATG.Projective.small3Batch5
#print axioms ATG.Projective.small3Batch5

#check ATG.Projective.small3Stage5
#print ATG.Projective.small3Stage5
#print axioms ATG.Projective.small3Stage5

#check ATG.Projective.small3Loss
#print ATG.Projective.small3Loss
#print axioms ATG.Projective.small3Loss

#check ATG.Projective.small3Rows
#print ATG.Projective.small3Rows
#print axioms ATG.Projective.small3Rows

#check ATG.Projective.small3Depth
#print ATG.Projective.small3Depth
#print axioms ATG.Projective.small3Depth

#check ATG.Projective.Depth.parallel
#print ATG.Projective.Depth.parallel
#print axioms ATG.Projective.Depth.parallel

#check ATG.Projective.add_labels
#print ATG.Projective.add_labels
#print axioms ATG.Projective.add_labels

#check ATG.Projective.all_depth
#print ATG.Projective.all_depth
#print axioms ATG.Projective.all_depth

#check ATG.Projective.all_exact
#print ATG.Projective.all_exact
#print axioms ATG.Projective.all_exact

#check ATG.Projective.all_return
#print ATG.Projective.all_return
#print axioms ATG.Projective.all_return

#check ATG.Projective.gathered
#print ATG.Projective.gathered
#print axioms ATG.Projective.gathered

#check ATG.Projective.Spread
#print ATG.Projective.Spread
#print axioms ATG.Projective.Spread

#check ATG.Projective.LineFlow
#print ATG.Projective.LineFlow
#print axioms ATG.Projective.LineFlow

#check ATG.Projective.HasFlow
#print ATG.Projective.HasFlow
#print axioms ATG.Projective.HasFlow

#check ATG.Projective.gathered_add
#print ATG.Projective.gathered_add
#print axioms ATG.Projective.gathered_add

#check ATG.Projective.HasFlow.add
#print ATG.Projective.HasFlow.add
#print axioms ATG.Projective.HasFlow.add

#check ATG.Projective.flow_zero
#print ATG.Projective.flow_zero
#print axioms ATG.Projective.flow_zero

#check ATG.Projective.flow_sum
#print ATG.Projective.flow_sum
#print axioms ATG.Projective.flow_sum

#check ATG.Projective.flow_single
#print ATG.Projective.flow_single
#print axioms ATG.Projective.flow_single

#check ATG.Projective.bundle_flow
#print ATG.Projective.bundle_flow
#print axioms ATG.Projective.bundle_flow

#check ATG.Projective.drop_flow
#print ATG.Projective.drop_flow
#print axioms ATG.Projective.drop_flow

#check ATG.Projective.Balanced.flow
#print ATG.Projective.Balanced.flow
#print axioms ATG.Projective.Balanced.flow

#check ATG.Projective.LineFlow.balance
#print ATG.Projective.LineFlow.balance
#print axioms ATG.Projective.LineFlow.balance

#check ATG.Projective.flow_iff
#print ATG.Projective.flow_iff
#print axioms ATG.Projective.flow_iff

#check ATG.Projective.UnitsOf
#print ATG.Projective.UnitsOf
#print axioms ATG.Projective.UnitsOf

#check ATG.Projective.units_count
#print ATG.Projective.units_count
#print axioms ATG.Projective.units_count

#check ATG.Projective.match_units
#print ATG.Projective.match_units
#print axioms ATG.Projective.match_units

#check ATG.Projective.integral_allocation
#print ATG.Projective.integral_allocation
#print axioms ATG.Projective.integral_allocation

#check ATG.Projective.Filled
#print ATG.Projective.Filled
#print axioms ATG.Projective.Filled

#check ATG.Projective.LineFlow.filled
#print ATG.Projective.LineFlow.filled
#print axioms ATG.Projective.LineFlow.filled

#check ATG.Projective.Filled.integral
#print ATG.Projective.Filled.integral
#print axioms ATG.Projective.Filled.integral

#check ATG.Projective.filled_iff
#print ATG.Projective.filled_iff
#print axioms ATG.Projective.filled_iff

#check ATG.Projective.gathered_total
#print ATG.Projective.gathered_total
#print axioms ATG.Projective.gathered_total

#check ATG.Projective.LineFlow.total
#print ATG.Projective.LineFlow.total
#print axioms ATG.Projective.LineFlow.total

#check ATG.Projective.entry4
#print ATG.Projective.entry4
#print axioms ATG.Projective.entry4

#check ATG.Projective.gathered_grid
#print ATG.Projective.gathered_grid
#print axioms ATG.Projective.gathered_grid

#check ATG.Projective.readFlow
#print ATG.Projective.readFlow
#print axioms ATG.Projective.readFlow

#check ATG.Projective.gridCheck
#print ATG.Projective.gridCheck
#print axioms ATG.Projective.gridCheck

#check ATG.Projective.gridCheckDec
#print ATG.Projective.gridCheckDec
#print axioms ATG.Projective.gridCheckDec

#check ATG.Projective.gridCheck.flow
#print ATG.Projective.gridCheck.flow
#print axioms ATG.Projective.gridCheck.flow

#check ATG.Projective.gridFlow_iff
#print ATG.Projective.gridFlow_iff
#print axioms ATG.Projective.gridFlow_iff

#check ATG.Projective.grid_totals
#print ATG.Projective.grid_totals
#print axioms ATG.Projective.grid_totals

#check ATG.Projective.gridCheck.total
#print ATG.Projective.gridCheck.total
#print axioms ATG.Projective.gridCheck.total

#check ATG.Projective.small2Flow
#print ATG.Projective.small2Flow
#print axioms ATG.Projective.small2Flow

#check ATG.Projective.small2Check
#print ATG.Projective.small2Check
#print axioms ATG.Projective.small2Check

#check ATG.Projective.small3Flow
#print ATG.Projective.small3Flow
#print axioms ATG.Projective.small3Flow

#check ATG.Projective.small3Check
#print ATG.Projective.small3Check
#print axioms ATG.Projective.small3Check

#check ATG.Projective.grid_size
#print ATG.Projective.grid_size
#print axioms ATG.Projective.grid_size

#check ATG.Projective.RepeatsAt
#print ATG.Projective.RepeatsAt
#print axioms ATG.Projective.RepeatsAt

#check ATG.Projective.stops_falling
#print ATG.Projective.stops_falling
#print axioms ATG.Projective.stops_falling

#check ATG.Projective.translation
#print ATG.Projective.translation
#print axioms ATG.Projective.translation

#check ATG.Projective.Exec.parallel
#print ATG.Projective.Exec.parallel
#print axioms ATG.Projective.Exec.parallel

#check ATG.Projective.Exec.pad
#print ATG.Projective.Exec.pad
#print axioms ATG.Projective.Exec.pad

#check ATG.Projective.fixed_input
#print ATG.Projective.fixed_input
#print axioms ATG.Projective.fixed_input

#check ATG.Projective.free_input
#print ATG.Projective.free_input
#print axioms ATG.Projective.free_input

#check ATG.Projective.lineReach
#print ATG.Projective.lineReach
#print axioms ATG.Projective.lineReach

#check ATG.Projective.grid_translation
#print ATG.Projective.grid_translation
#print axioms ATG.Projective.grid_translation

#check ATG.Projective.repeat_gain
#print ATG.Projective.repeat_gain
#print axioms ATG.Projective.repeat_gain

#check ATG.Projective.retained
#print ATG.Projective.retained
#print axioms ATG.Projective.retained

#check ATG.Projective.remainder_depth
#print ATG.Projective.remainder_depth
#print axioms ATG.Projective.remainder_depth

#check ATG.Projective.count_depth
#print ATG.Projective.count_depth
#print axioms ATG.Projective.count_depth

#check ATG.Projective.label_bound
#print ATG.Projective.label_bound
#print axioms ATG.Projective.label_bound

#check ATG.Projective.count_exact
#print ATG.Projective.count_exact
#print axioms ATG.Projective.count_exact

#check ATG.Projective.count_ordinary
#print ATG.Projective.count_ordinary
#print axioms ATG.Projective.count_ordinary

#check ATG.Projective.Coverable
#print ATG.Projective.Coverable
#print axioms ATG.Projective.Coverable

#check ATG.Projective.Coverable.carry
#print ATG.Projective.Coverable.carry
#print axioms ATG.Projective.Coverable.carry

#check ATG.Projective.Coverable.trim
#print ATG.Projective.Coverable.trim
#print axioms ATG.Projective.Coverable.trim

#check ATG.Projective.Coverable.chain
#print ATG.Projective.Coverable.chain
#print axioms ATG.Projective.Coverable.chain

#check ATG.Projective.cover_rule
#print ATG.Projective.cover_rule
#print axioms ATG.Projective.cover_rule

#check ATG.Projective.cover_iff_balance
#print ATG.Projective.cover_iff_balance
#print axioms ATG.Projective.cover_iff_balance

#check ATG.Projective.cover_iff
#print ATG.Projective.cover_iff
#print axioms ATG.Projective.cover_iff

#check ATG.Projective.shared_iff
#print ATG.Projective.shared_iff
#print axioms ATG.Projective.shared_iff

#check ATG.Projective.singular_decay
#print ATG.Projective.singular_decay
#print axioms ATG.Projective.singular_decay

#check ATG.Projective.budget_decreases
#print ATG.Projective.budget_decreases
#print axioms ATG.Projective.budget_decreases

#check ATG.Projective.split_of_singular
#print ATG.Projective.split_of_singular
#print axioms ATG.Projective.split_of_singular

#check ATG.Projective.singular_exact_rate
#print ATG.Projective.singular_exact_rate
#print axioms ATG.Projective.singular_exact_rate

#check ATG.Projective.exact_split
#print ATG.Projective.exact_split
#print axioms ATG.Projective.exact_split

#check ATG.Projective.singular_return_rate
#print ATG.Projective.singular_return_rate
#print axioms ATG.Projective.singular_return_rate

#check ATG.Projective.return_split
#print ATG.Projective.return_split
#print axioms ATG.Projective.return_split

#check ATG.Projective.four_rate
#print ATG.Projective.four_rate
#print axioms ATG.Projective.four_rate

#check ATG.Projective.five_rate
#print ATG.Projective.five_rate
#print axioms ATG.Projective.five_rate
