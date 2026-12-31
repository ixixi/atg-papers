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
import all ATG.Cancellation.AxisTransport
import all ATG.Cancellation.Bare
import all ATG.Cancellation.Basic
import all ATG.Cancellation.BlockAdjoints
import all ATG.Cancellation.BlockSupports
import all ATG.Cancellation.Central
import all ATG.Cancellation.DegAction
import all ATG.Cancellation.DegComponents
import all ATG.Cancellation.DegConcise
import all ATG.Cancellation.DegFiber
import all ATG.Cancellation.DegIdentities
import all ATG.Cancellation.DegLimit
import all ATG.Cancellation.DegOrbit
import all ATG.Cancellation.DegRank
import all ATG.Cancellation.DegStabilizer
import all ATG.Cancellation.DegStrict
import all ATG.Cancellation.DegSupport
import all ATG.Cancellation.Degeneration
import all ATG.Cancellation.Digits
import all ATG.Cancellation.Endpoints
import all ATG.Cancellation.Fibers
import all ATG.Cancellation.GhzBoundary
import all ATG.Cancellation.GhzCenter
import all ATG.Cancellation.GhzComponents
import all ATG.Cancellation.GhzConjugate
import all ATG.Cancellation.GhzCopies
import all ATG.Cancellation.GhzCorrect
import all ATG.Cancellation.GhzCounting
import all ATG.Cancellation.GhzDet
import all ATG.Cancellation.GhzDetails
import all ATG.Cancellation.GhzDivisor
import all ATG.Cancellation.GhzDot
import all ATG.Cancellation.GhzFactors
import all ATG.Cancellation.GhzFrameBasis
import all ATG.Cancellation.GhzFrames
import all ATG.Cancellation.GhzLabel
import all ATG.Cancellation.GhzLift
import all ATG.Cancellation.GhzLiftDetails
import all ATG.Cancellation.GhzLiftFrames
import all ATG.Cancellation.GhzMarkImage
import all ATG.Cancellation.GhzMoving
import all ATG.Cancellation.GhzNecessity
import all ATG.Cancellation.GhzPackUtil
import all ATG.Cancellation.GhzPacking
import all ATG.Cancellation.GhzPresentation
import all ATG.Cancellation.GhzRank
import all ATG.Cancellation.GhzRecover
import all ATG.Cancellation.GhzRelations
import all ATG.Cancellation.GhzRepeat
import all ATG.Cancellation.GhzRoute
import all ATG.Cancellation.GhzScaled
import all ATG.Cancellation.GhzSequence
import all ATG.Cancellation.GhzSizes
import all ATG.Cancellation.GhzSlice
import all ATG.Cancellation.GhzSufficiency
import all ATG.Cancellation.GhzThirty
import all ATG.Cancellation.GhzTypes
import all ATG.Cancellation.GhzWeak
import all ATG.Cancellation.InjectiveProfiles
import all ATG.Cancellation.Isomorphism
import all ATG.Cancellation.LineCounts
import all ATG.Cancellation.MinSupport
import all ATG.Cancellation.Mixed
import all ATG.Cancellation.MultiBasis
import all ATG.Cancellation.MultiBlock
import all ATG.Cancellation.MultiBlocks
import all ATG.Cancellation.MultiBridge
import all ATG.Cancellation.MultiCancel
import all ATG.Cancellation.MultiCoordinates
import all ATG.Cancellation.MultiEquations
import all ATG.Cancellation.MultiGrouped
import all ATG.Cancellation.MultiMaps
import all ATG.Cancellation.MultiMultiplicity
import all ATG.Cancellation.MultiPairs
import all ATG.Cancellation.MultiStrata
import all ATG.Cancellation.MultiSupplement
import all ATG.Cancellation.MultiTensor
import all ATG.Cancellation.MultiTuple
import all ATG.Cancellation.MultiWeight
import all ATG.Cancellation.Probe
import all ATG.Cancellation.Product
import all ATG.Cancellation.ProductDegeneration
import all ATG.Cancellation.ProductLines
import all ATG.Cancellation.Profiles
import all ATG.Cancellation.Recovery
import all ATG.Cancellation.SupportTransport
import all ATG.Cancellation.Triangular
import all ATG.Cancellation.VectorTest
import all ATG.Cancellation.WordConnected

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

#check ATG.Cancellation.Matches
#print ATG.Cancellation.Matches
#print axioms ATG.Cancellation.Matches
#check ATG.Cancellation.Matches.inverse
#print ATG.Cancellation.Matches.inverse
#print axioms ATG.Cancellation.Matches.inverse
#check ATG.Cancellation.Matches.line
#print ATG.Cancellation.Matches.line
#print axioms ATG.Cancellation.Matches.line
#check ATG.Cancellation.Matches.axis
#print ATG.Cancellation.Matches.axis
#print axioms ATG.Cancellation.Matches.axis
#check ATG.Cancellation.Matches.axes
#print ATG.Cancellation.Matches.axes
#print axioms ATG.Cancellation.Matches.axes
#check ATG.Cancellation.SameLine
#print ATG.Cancellation.SameLine
#print axioms ATG.Cancellation.SameLine
#check ATG.Cancellation.Matches.factor
#print ATG.Cancellation.Matches.factor
#print axioms ATG.Cancellation.Matches.factor
#check ATG.Cancellation.recover_factors
#print ATG.Cancellation.recover_factors
#print axioms ATG.Cancellation.recover_factors
#check ATG.Cancellation.scalar_ne_zero
#print ATG.Cancellation.scalar_ne_zero
#print axioms ATG.Cancellation.scalar_ne_zero
#check ATG.Cancellation.mixed_scalar
#print ATG.Cancellation.mixed_scalar
#print axioms ATG.Cancellation.mixed_scalar
#check ATG.Cancellation.scalar_of_labelled
#print ATG.Cancellation.scalar_of_labelled
#print axioms ATG.Cancellation.scalar_of_labelled
#check ATG.Cancellation.swapLabels
#print ATG.Cancellation.swapLabels
#print axioms ATG.Cancellation.swapLabels
#check ATG.Cancellation.mixed_self_flip
#print ATG.Cancellation.mixed_self_flip
#print axioms ATG.Cancellation.mixed_self_flip
#check ATG.Cancellation.labelled_iff_projective
#print ATG.Cancellation.labelled_iff_projective
#print axioms ATG.Cancellation.labelled_iff_projective
#check ATG.Cancellation.SimpleOver
#print ATG.Cancellation.SimpleOver
#print axioms ATG.Cancellation.SimpleOver
#check ATG.Cancellation.ProjectiveEquivOver
#print ATG.Cancellation.ProjectiveEquivOver
#print axioms ATG.Cancellation.ProjectiveEquivOver
#check ATG.Cancellation.Simple
#print ATG.Cancellation.Simple
#print axioms ATG.Cancellation.Simple
#check ATG.Cancellation.ProjectiveEquiv
#print ATG.Cancellation.ProjectiveEquiv
#print axioms ATG.Cancellation.ProjectiveEquiv
#check ATG.Cancellation.column_injective
#print ATG.Cancellation.column_injective
#print axioms ATG.Cancellation.column_injective
#check ATG.Cancellation.column_disjoint
#print ATG.Cancellation.column_disjoint
#print axioms ATG.Cancellation.column_disjoint
#check ATG.Cancellation.diagAt
#print ATG.Cancellation.diagAt
#print axioms ATG.Cancellation.diagAt
#check ATG.Cancellation.placeAt
#print ATG.Cancellation.placeAt
#print axioms ATG.Cancellation.placeAt
#check ATG.Cancellation.diagAt_apply
#print ATG.Cancellation.diagAt_apply
#print axioms ATG.Cancellation.diagAt_apply
#check ATG.Cancellation.placeAt_apply
#print ATG.Cancellation.placeAt_apply
#print axioms ATG.Cancellation.placeAt_apply
#check ATG.Cancellation.mixed_single_left
#print ATG.Cancellation.mixed_single_left
#print axioms ATG.Cancellation.mixed_single_left
#check ATG.Cancellation.mixed_single_right
#print ATG.Cancellation.mixed_single_right
#print axioms ATG.Cancellation.mixed_single_right
#check ATG.Cancellation.adjoint_place
#print ATG.Cancellation.adjoint_place
#print axioms ATG.Cancellation.adjoint_place
#check ATG.Cancellation.adjoint_diag
#print ATG.Cancellation.adjoint_diag
#print axioms ATG.Cancellation.adjoint_diag
#check ATG.Cancellation.adjoint_block_left
#print ATG.Cancellation.adjoint_block_left
#print axioms ATG.Cancellation.adjoint_block_left
#check ATG.Cancellation.adjoint_block_right
#print ATG.Cancellation.adjoint_block_right
#print axioms ATG.Cancellation.adjoint_block_right
#check ATG.Cancellation.central_block
#print ATG.Cancellation.central_block
#print axioms ATG.Cancellation.central_block
#check ATG.Cancellation.central_diag_nonzero
#print ATG.Cancellation.central_diag_nonzero
#print axioms ATG.Cancellation.central_diag_nonzero
#check ATG.Cancellation.central_diag
#print ATG.Cancellation.central_diag
#print axioms ATG.Cancellation.central_diag
#check ATG.Cancellation.third_diag_le
#print ATG.Cancellation.third_diag_le
#print axioms ATG.Cancellation.third_diag_le
#check ATG.Cancellation.third_iSup
#print ATG.Cancellation.third_iSup
#print axioms ATG.Cancellation.third_iSup
#check ATG.Cancellation.third_diag_nonzero
#print ATG.Cancellation.third_diag_nonzero
#print axioms ATG.Cancellation.third_diag_nonzero
#check ATG.Cancellation.third_linePlace
#print ATG.Cancellation.third_linePlace
#print axioms ATG.Cancellation.third_linePlace
#check ATG.Cancellation.AdjointPair
#print ATG.Cancellation.AdjointPair
#print axioms ATG.Cancellation.AdjointPair
#check ATG.Cancellation.CentralProj
#print ATG.Cancellation.CentralProj
#print axioms ATG.Cancellation.CentralProj
#check ATG.Cancellation.thirdSupport
#print ATG.Cancellation.thirdSupport
#print axioms ATG.Cancellation.thirdSupport
#check ATG.Cancellation.central_id
#print ATG.Cancellation.central_id
#print axioms ATG.Cancellation.central_id
#check ATG.Cancellation.central_comp
#print ATG.Cancellation.central_comp
#print axioms ATG.Cancellation.central_comp
#check ATG.Cancellation.third_mem
#print ATG.Cancellation.third_mem
#print axioms ATG.Cancellation.third_mem
#check ATG.Cancellation.third_ne_bot
#print ATG.Cancellation.third_ne_bot
#print axioms ATG.Cancellation.third_ne_bot
#check ATG.Cancellation.third_comp_le
#print ATG.Cancellation.third_comp_le
#print axioms ATG.Cancellation.third_comp_le
#check ATG.Cancellation.adjoint_transport
#print ATG.Cancellation.adjoint_transport
#print axioms ATG.Cancellation.adjoint_transport
#check ATG.Cancellation.central_transport
#print ATG.Cancellation.central_transport
#print axioms ATG.Cancellation.central_transport
#check ATG.Cancellation.third_transport
#print ATG.Cancellation.third_transport
#print axioms ATG.Cancellation.third_transport
#check ATG.Cancellation.LocalAction.triple_deriv
#print ATG.Cancellation.LocalAction.triple_deriv
#print axioms ATG.Cancellation.LocalAction.triple_deriv
#check ATG.Cancellation.LocalAction.Parameters
#print ATG.Cancellation.LocalAction.Parameters
#print axioms ATG.Cancellation.LocalAction.Parameters
#check ATG.Cancellation.LocalAction.unbundle
#print ATG.Cancellation.LocalAction.unbundle
#print axioms ATG.Cancellation.LocalAction.unbundle
#check ATG.Cancellation.LocalAction.inputA
#print ATG.Cancellation.LocalAction.inputA
#print axioms ATG.Cancellation.LocalAction.inputA
#check ATG.Cancellation.LocalAction.inputB
#print ATG.Cancellation.LocalAction.inputB
#print axioms ATG.Cancellation.LocalAction.inputB
#check ATG.Cancellation.LocalAction.output
#print ATG.Cancellation.LocalAction.output
#print axioms ATG.Cancellation.LocalAction.output
#check ATG.Cancellation.LocalAction.transform
#print ATG.Cancellation.LocalAction.transform
#print axioms ATG.Cancellation.LocalAction.transform
#check ATG.Cancellation.LocalAction.transform_eq
#print ATG.Cancellation.LocalAction.transform_eq
#print axioms ATG.Cancellation.LocalAction.transform_eq
#check ATG.Cancellation.LocalAction.transform_one
#print ATG.Cancellation.LocalAction.transform_one
#print axioms ATG.Cancellation.LocalAction.transform_one
#check ATG.Cancellation.LocalAction.transform_mul
#print ATG.Cancellation.LocalAction.transform_mul
#print axioms ATG.Cancellation.LocalAction.transform_mul
#check ATG.Cancellation.LocalAction.derivative
#print ATG.Cancellation.LocalAction.derivative
#print axioms ATG.Cancellation.LocalAction.derivative
#check ATG.Cancellation.LocalAction.bundle
#print ATG.Cancellation.LocalAction.bundle
#print axioms ATG.Cancellation.LocalAction.bundle
#check ATG.Cancellation.LocalAction.transform_cont
#print ATG.Cancellation.LocalAction.transform_cont
#print axioms ATG.Cancellation.LocalAction.transform_cont
#check ATG.Cancellation.LocalAction.transform_deriv
#print ATG.Cancellation.LocalAction.transform_deriv
#print axioms ATG.Cancellation.LocalAction.transform_deriv
#check ATG.Cancellation.LocalAction.action
#print ATG.Cancellation.LocalAction.action
#print axioms ATG.Cancellation.LocalAction.action
#check ATG.Cancellation.LocalAction.rank
#print ATG.Cancellation.LocalAction.rank
#print axioms ATG.Cancellation.LocalAction.rank
#check ATG.Cancellation.LocalAction.local_of_unit
#print ATG.Cancellation.LocalAction.local_of_unit
#print axioms ATG.Cancellation.LocalAction.local_of_unit
#check ATG.Cancellation.LocalAction.of_rank_normed
#print ATG.Cancellation.LocalAction.of_rank_normed
#print axioms ATG.Cancellation.LocalAction.of_rank_normed
#check ATG.Cancellation.Degenerates.localEquiv_of_rank
#print ATG.Cancellation.Degenerates.localEquiv_of_rank
#print axioms ATG.Cancellation.Degenerates.localEquiv_of_rank
#check ATG.Cancellation.mixed_local_of_degenerates
#print ATG.Cancellation.mixed_local_of_degenerates
#print axioms ATG.Cancellation.mixed_local_of_degenerates
#check ATG.Cancellation.lineAlgebra
#print ATG.Cancellation.lineAlgebra
#print axioms ATG.Cancellation.lineAlgebra
#check ATG.Cancellation.lineAlgebra_one
#print ATG.Cancellation.lineAlgebra_one
#print axioms ATG.Cancellation.lineAlgebra_one
#check ATG.Cancellation.lineAlgebra_mul
#print ATG.Cancellation.lineAlgebra_mul
#print axioms ATG.Cancellation.lineAlgebra_mul
#check ATG.Cancellation.columnRelation
#print ATG.Cancellation.columnRelation
#print axioms ATG.Cancellation.columnRelation
#check ATG.Cancellation.ColumnClass
#print ATG.Cancellation.ColumnClass
#print axioms ATG.Cancellation.ColumnClass
#check ATG.Cancellation.columnClass
#print ATG.Cancellation.columnClass
#print axioms ATG.Cancellation.columnClass
#check ATG.Cancellation.columnClass_out
#print ATG.Cancellation.columnClass_out
#print axioms ATG.Cancellation.columnClass_out
#check ATG.Cancellation.columnClass_eq
#print ATG.Cancellation.columnClass_eq
#print axioms ATG.Cancellation.columnClass_eq
#check ATG.Cancellation.lineAlgebra_indicator
#print ATG.Cancellation.lineAlgebra_indicator
#print axioms ATG.Cancellation.lineAlgebra_indicator
#check ATG.Cancellation.lineAlgebra_finrank
#print ATG.Cancellation.lineAlgebra_finrank
#print axioms ATG.Cancellation.lineAlgebra_finrank
#check ATG.Cancellation.columnSpan
#print ATG.Cancellation.columnSpan
#print axioms ATG.Cancellation.columnSpan
#check ATG.Cancellation.indicator_iff_disjoint
#print ATG.Cancellation.indicator_iff_disjoint
#print axioms ATG.Cancellation.indicator_iff_disjoint
#check ATG.Cancellation.columnClass_eq_iff_no_separation
#print ATG.Cancellation.columnClass_eq_iff_no_separation
#print axioms ATG.Cancellation.columnClass_eq_iff_no_separation
#check ATG.Cancellation.Concise
#print ATG.Cancellation.Concise
#print axioms ATG.Cancellation.Concise
#check ATG.Cancellation.thirdProjection
#print ATG.Cancellation.thirdProjection
#print axioms ATG.Cancellation.thirdProjection
#check ATG.Cancellation.output_ext
#print ATG.Cancellation.output_ext
#print axioms ATG.Cancellation.output_ext
#check ATG.Cancellation.outputEffect
#print ATG.Cancellation.outputEffect
#print axioms ATG.Cancellation.outputEffect
#check ATG.Cancellation.effectEquiv
#print ATG.Cancellation.effectEquiv
#print axioms ATG.Cancellation.effectEquiv
#check ATG.Cancellation.inputs_range
#print ATG.Cancellation.inputs_range
#print axioms ATG.Cancellation.inputs_range
#check ATG.Cancellation.inputs_ker
#print ATG.Cancellation.inputs_ker
#print axioms ATG.Cancellation.inputs_ker
#check ATG.Cancellation.input_effect_zero
#print ATG.Cancellation.input_effect_zero
#print axioms ATG.Cancellation.input_effect_zero
#check ATG.Cancellation.putDiagonal
#print ATG.Cancellation.putDiagonal
#print axioms ATG.Cancellation.putDiagonal
#check ATG.Cancellation.putDiagonal_injective
#print ATG.Cancellation.putDiagonal_injective
#print axioms ATG.Cancellation.putDiagonal_injective
#check ATG.Cancellation.by_diagonal
#print ATG.Cancellation.by_diagonal
#print axioms ATG.Cancellation.by_diagonal
#check ATG.Cancellation.diagonal_range_le
#print ATG.Cancellation.diagonal_range_le
#print axioms ATG.Cancellation.diagonal_range_le
#check ATG.Cancellation.residual_eq_diagonal
#print ATG.Cancellation.residual_eq_diagonal
#print axioms ATG.Cancellation.residual_eq_diagonal
#check ATG.Cancellation.concise_dimension
#print ATG.Cancellation.concise_dimension
#print axioms ATG.Cancellation.concise_dimension
#check ATG.Cancellation.Slice.Poly
#print ATG.Cancellation.Slice.Poly
#print axioms ATG.Cancellation.Slice.Poly
#check ATG.Cancellation.Slice.poly_const
#print ATG.Cancellation.Slice.poly_const
#print axioms ATG.Cancellation.Slice.poly_const
#check ATG.Cancellation.Slice.poly_linear
#print ATG.Cancellation.Slice.poly_linear
#print axioms ATG.Cancellation.Slice.poly_linear
#check ATG.Cancellation.Slice.Poly.add
#print ATG.Cancellation.Slice.Poly.add
#print axioms ATG.Cancellation.Slice.Poly.add
#check ATG.Cancellation.Slice.Poly.linear
#print ATG.Cancellation.Slice.Poly.linear
#print axioms ATG.Cancellation.Slice.Poly.linear
#check ATG.Cancellation.Slice.Poly.bilinear
#print ATG.Cancellation.Slice.Poly.bilinear
#print axioms ATG.Cancellation.Slice.Poly.bilinear
#check ATG.Cancellation.Slice.relation
#print ATG.Cancellation.Slice.relation
#print axioms ATG.Cancellation.Slice.relation
#check ATG.Cancellation.Slice.specialization
#print ATG.Cancellation.Slice.specialization
#print axioms ATG.Cancellation.Slice.specialization
#check ATG.Cancellation.Slice.finite_fiber
#print ATG.Cancellation.Slice.finite_fiber
#print axioms ATG.Cancellation.Slice.finite_fiber
#check ATG.Cancellation.mem_lineAlgebra_iff
#print ATG.Cancellation.mem_lineAlgebra_iff
#print axioms ATG.Cancellation.mem_lineAlgebra_iff
#check ATG.Cancellation.mem_effects_iff
#print ATG.Cancellation.mem_effects_iff
#print axioms ATG.Cancellation.mem_effects_iff
#check ATG.Cancellation.Stab.mem_residual_iff
#print ATG.Cancellation.Stab.mem_residual_iff
#print axioms ATG.Cancellation.Stab.mem_residual_iff
#check ATG.Cancellation.Stab.uniform_dimension
#print ATG.Cancellation.Stab.uniform_dimension
#print axioms ATG.Cancellation.Stab.uniform_dimension
#check ATG.Cancellation.imageBy
#print ATG.Cancellation.imageBy
#print axioms ATG.Cancellation.imageBy
#check ATG.Cancellation.imageBy_apply
#print ATG.Cancellation.imageBy_apply
#print axioms ATG.Cancellation.imageBy_apply
#check ATG.Cancellation.Degenerates
#print ATG.Cancellation.Degenerates
#print axioms ATG.Cancellation.Degenerates
#check ATG.Cancellation.LocalEquiv.degenerates
#print ATG.Cancellation.LocalEquiv.degenerates
#print axioms ATG.Cancellation.LocalEquiv.degenerates
#check ATG.Cancellation.Degenerates.mem_closure
#print ATG.Cancellation.Degenerates.mem_closure
#print axioms ATG.Cancellation.Degenerates.mem_closure
#check ATG.Cancellation.degenerates_iff_mem_closure
#print ATG.Cancellation.degenerates_iff_mem_closure
#print axioms ATG.Cancellation.degenerates_iff_mem_closure
#check ATG.Cancellation.Slice.dense_units
#print ATG.Cancellation.Slice.dense_units
#print axioms ATG.Cancellation.Slice.dense_units
#check ATG.Cancellation.Slice.chart_open
#print ATG.Cancellation.Slice.chart_open
#print axioms ATG.Cancellation.Slice.chart_open
#check ATG.Cancellation.Slice.Action
#print ATG.Cancellation.Slice.Action
#print axioms ATG.Cancellation.Slice.Action
#check ATG.Cancellation.Slice.Action.orbit
#print ATG.Cancellation.Slice.Action.orbit
#print axioms ATG.Cancellation.Slice.Action.orbit
#check ATG.Cancellation.Slice.Action.closure_le
#print ATG.Cancellation.Slice.Action.closure_le
#print axioms ATG.Cancellation.Slice.Action.closure_le
#check ATG.Cancellation.Slice.Action.exp_fixes
#print ATG.Cancellation.Slice.Action.exp_fixes
#print axioms ATG.Cancellation.Slice.Action.exp_fixes
#check ATG.Cancellation.Slice.Action.identity_extension
#print ATG.Cancellation.Slice.Action.identity_extension
#print axioms ATG.Cancellation.Slice.Action.identity_extension
#check ATG.Cancellation.Slice.Action.generic_slice
#print ATG.Cancellation.Slice.Action.generic_slice
#print axioms ATG.Cancellation.Slice.Action.generic_slice
#check ATG.Cancellation.Slice.Action.slice_open
#print ATG.Cancellation.Slice.Action.slice_open
#print axioms ATG.Cancellation.Slice.Action.slice_open
#check ATG.Cancellation.Slice.Action.slice_closed
#print ATG.Cancellation.Slice.Action.slice_closed
#print axioms ATG.Cancellation.Slice.Action.slice_closed
#check ATG.Cancellation.Slice.Action.same_orbit
#print ATG.Cancellation.Slice.Action.same_orbit
#print axioms ATG.Cancellation.Slice.Action.same_orbit
#check ATG.Cancellation.LocalAction.sequence_normed
#print ATG.Cancellation.LocalAction.sequence_normed
#print axioms ATG.Cancellation.LocalAction.sequence_normed
#check ATG.Cancellation.Degenerates.equiv_sequence
#print ATG.Cancellation.Degenerates.equiv_sequence
#print axioms ATG.Cancellation.Degenerates.equiv_sequence
#check ATG.Cancellation.LocalEquiv.tangent_rank_le
#print ATG.Cancellation.LocalEquiv.tangent_rank_le
#print axioms ATG.Cancellation.LocalEquiv.tangent_rank_le
#check ATG.Cancellation.LocalEquiv.tangent_rank_eq
#print ATG.Cancellation.LocalEquiv.tangent_rank_eq
#print axioms ATG.Cancellation.LocalEquiv.tangent_rank_eq
#check ATG.Cancellation.Degenerates.tangent_rank_le
#print ATG.Cancellation.Degenerates.tangent_rank_le
#print axioms ATG.Cancellation.Degenerates.tangent_rank_le
#check ATG.Cancellation.Changes
#print ATG.Cancellation.Changes
#print axioms ATG.Cancellation.Changes
#check ATG.Cancellation.onInputs
#print ATG.Cancellation.onInputs
#print axioms ATG.Cancellation.onInputs
#check ATG.Cancellation.onInputs_apply
#print ATG.Cancellation.onInputs_apply
#print axioms ATG.Cancellation.onInputs_apply
#check ATG.Cancellation.tangent
#print ATG.Cancellation.tangent
#print axioms ATG.Cancellation.tangent
#check ATG.Cancellation.tangent_apply
#print ATG.Cancellation.tangent_apply
#print axioms ATG.Cancellation.tangent_apply
#check ATG.Cancellation.effects
#print ATG.Cancellation.effects
#print axioms ATG.Cancellation.effects
#check ATG.Cancellation.Stab.independent_terms
#print ATG.Cancellation.Stab.independent_terms
#print axioms ATG.Cancellation.Stab.independent_terms
#check ATG.Cancellation.Stab.mixed_single_right
#print ATG.Cancellation.Stab.mixed_single_right
#print axioms ATG.Cancellation.Stab.mixed_single_right
#check ATG.Cancellation.Stab.mixed_single_left
#print ATG.Cancellation.Stab.mixed_single_left
#print axioms ATG.Cancellation.Stab.mixed_single_left
#check ATG.Cancellation.Stab.diag
#print ATG.Cancellation.Stab.diag
#print axioms ATG.Cancellation.Stab.diag
#check ATG.Cancellation.Stab.diag_apply
#print ATG.Cancellation.Stab.diag_apply
#print axioms ATG.Cancellation.Stab.diag_apply
#check ATG.Cancellation.Stab.diagonal_equation
#print ATG.Cancellation.Stab.diagonal_equation
#print axioms ATG.Cancellation.Stab.diagonal_equation
#check ATG.Cancellation.Stab.diagonal_mem
#print ATG.Cancellation.Stab.diagonal_mem
#print axioms ATG.Cancellation.Stab.diagonal_mem
#check ATG.Cancellation.Stab.diagonal_constant
#print ATG.Cancellation.Stab.diagonal_constant
#print axioms ATG.Cancellation.Stab.diagonal_constant
#check ATG.Cancellation.Stab.record
#print ATG.Cancellation.Stab.record
#print axioms ATG.Cancellation.Stab.record
#check ATG.Cancellation.Stab.record_surjective
#print ATG.Cancellation.Stab.record_surjective
#print axioms ATG.Cancellation.Stab.record_surjective
#check ATG.Cancellation.Stab.off_diagonal
#print ATG.Cancellation.Stab.off_diagonal
#print axioms ATG.Cancellation.Stab.off_diagonal
#check ATG.Cancellation.Stab.kernel_diag_zero
#print ATG.Cancellation.Stab.kernel_diag_zero
#print axioms ATG.Cancellation.Stab.kernel_diag_zero
#check ATG.Cancellation.Stab.kernel_output_zero
#print ATG.Cancellation.Stab.kernel_output_zero
#print axioms ATG.Cancellation.Stab.kernel_output_zero
#check ATG.Cancellation.Stab.transfer_kernel
#print ATG.Cancellation.Stab.transfer_kernel
#print axioms ATG.Cancellation.Stab.transfer_kernel
#check ATG.Cancellation.Stab.residual
#print ATG.Cancellation.Stab.residual
#print axioms ATG.Cancellation.Stab.residual
#check ATG.Cancellation.Stab.residual_le
#print ATG.Cancellation.Stab.residual_le
#print axioms ATG.Cancellation.Stab.residual_le
#check ATG.Cancellation.Stab.function_dimension
#print ATG.Cancellation.Stab.function_dimension
#print axioms ATG.Cancellation.Stab.function_dimension
#check ATG.Cancellation.Stab.dimension
#print ATG.Cancellation.Stab.dimension
#print axioms ATG.Cancellation.Stab.dimension
#check ATG.Cancellation.tangent_rank_eq
#print ATG.Cancellation.tangent_rank_eq
#print axioms ATG.Cancellation.tangent_rank_eq
#check ATG.Cancellation.effects_pos
#print ATG.Cancellation.effects_pos
#print axioms ATG.Cancellation.effects_pos
#check ATG.Cancellation.tangent_rank_balance
#print ATG.Cancellation.tangent_rank_balance
#print axioms ATG.Cancellation.tangent_rank_balance
#check ATG.Cancellation.Degenerates.component_le
#print ATG.Cancellation.Degenerates.component_le
#print axioms ATG.Cancellation.Degenerates.component_le
#check ATG.Cancellation.Degenerates.rank_drop
#print ATG.Cancellation.Degenerates.rank_drop
#print axioms ATG.Cancellation.Degenerates.rank_drop
#check ATG.Cancellation.Degenerates.strict_components
#print ATG.Cancellation.Degenerates.strict_components
#print axioms ATG.Cancellation.Degenerates.strict_components
#check ATG.Cancellation.degeneration_iff_of_component_le
#print ATG.Cancellation.degeneration_iff_of_component_le
#print axioms ATG.Cancellation.degeneration_iff_of_component_le
#check ATG.Cancellation.degeneration_iff_of_connected
#print ATG.Cancellation.degeneration_iff_of_connected
#print axioms ATG.Cancellation.degeneration_iff_of_connected
#check ATG.Cancellation.thirdSupport_eq
#print ATG.Cancellation.thirdSupport_eq
#print axioms ATG.Cancellation.thirdSupport_eq
#check ATG.Cancellation.Degenerates.output_rank_le
#print ATG.Cancellation.Degenerates.output_rank_le
#print axioms ATG.Cancellation.Degenerates.output_rank_le
#check ATG.Cancellation.tensor_subtype_injective
#print ATG.Cancellation.tensor_subtype_injective
#print axioms ATG.Cancellation.tensor_subtype_injective
#check ATG.Cancellation.mixed_tmul_mem
#print ATG.Cancellation.mixed_tmul_mem
#print axioms ATG.Cancellation.mixed_tmul_mem
#check ATG.Cancellation.mixed_support_eq
#print ATG.Cancellation.mixed_support_eq
#print axioms ATG.Cancellation.mixed_support_eq
#check ATG.Cancellation.mixed_output_rank
#print ATG.Cancellation.mixed_output_rank
#print axioms ATG.Cancellation.mixed_output_rank
#check ATG.Cancellation.Degenerates.column_rank_le
#print ATG.Cancellation.Degenerates.column_rank_le
#print axioms ATG.Cancellation.Degenerates.column_rank_le
#check ATG.Cancellation.Degenerates.source_spans
#print ATG.Cancellation.Degenerates.source_spans
#print axioms ATG.Cancellation.Degenerates.source_spans
#check ATG.Cancellation.degeneration_iff_projective
#print ATG.Cancellation.degeneration_iff_projective
#print axioms ATG.Cancellation.degeneration_iff_projective
#check ATG.Cancellation.Plane
#print ATG.Cancellation.Plane
#print axioms ATG.Cancellation.Plane
#check ATG.Cancellation.WordSpace
#print ATG.Cancellation.WordSpace
#print axioms ATG.Cancellation.WordSpace
#check ATG.Cancellation.Digits
#print ATG.Cancellation.Digits
#print axioms ATG.Cancellation.Digits
#check ATG.Cancellation.words
#print ATG.Cancellation.words
#print axioms ATG.Cancellation.words
#check ATG.Cancellation.insertDigit
#print ATG.Cancellation.insertDigit
#print axioms ATG.Cancellation.insertDigit
#check ATG.Cancellation.insertDigit_letter
#print ATG.Cancellation.insertDigit_letter
#print axioms ATG.Cancellation.insertDigit_letter
#check ATG.Cancellation.plane_pair
#print ATG.Cancellation.plane_pair
#print axioms ATG.Cancellation.plane_pair
#check ATG.Cancellation.third_letter
#print ATG.Cancellation.third_letter
#print axioms ATG.Cancellation.third_letter
#check ATG.Cancellation.letters_span
#print ATG.Cancellation.letters_span
#print axioms ATG.Cancellation.letters_span
#check ATG.Cancellation.words_span
#print ATG.Cancellation.words_span
#print axioms ATG.Cancellation.words_span
#check ATG.Cancellation.reversible_chain
#print ATG.Cancellation.reversible_chain
#print axioms ATG.Cancellation.reversible_chain
#check ATG.Cancellation.reversible_preserves_bare
#print ATG.Cancellation.reversible_preserves_bare
#print axioms ATG.Cancellation.reversible_preserves_bare
#check ATG.Cancellation.arbitrary_output
#print ATG.Cancellation.arbitrary_output
#print axioms ATG.Cancellation.arbitrary_output
#check ATG.Cancellation.ghz_eq_labelled
#print ATG.Cancellation.ghz_eq_labelled
#print axioms ATG.Cancellation.ghz_eq_labelled
#check ATG.Cancellation.separate_finite_lists
#print ATG.Cancellation.separate_finite_lists
#print axioms ATG.Cancellation.separate_finite_lists
#check ATG.Cancellation.labelled_scaled_rank_iff
#print ATG.Cancellation.labelled_scaled_rank_iff
#print axioms ATG.Cancellation.labelled_scaled_rank_iff
#check ATG.Cancellation.Axis
#print ATG.Cancellation.Axis
#print axioms ATG.Cancellation.Axis
#check ATG.Cancellation.axis_update
#print ATG.Cancellation.axis_update
#print axioms ATG.Cancellation.axis_update
#check ATG.Cancellation.Axis.eq_update
#print ATG.Cancellation.Axis.eq_update
#print axioms ATG.Cancellation.Axis.eq_update
#check ATG.Cancellation.Axis.ne
#print ATG.Cancellation.Axis.ne
#print axioms ATG.Cancellation.Axis.ne
#check ATG.Cancellation.Axis.unique
#print ATG.Cancellation.Axis.unique
#print axioms ATG.Cancellation.Axis.unique
#check ATG.Cancellation.choose_on_axis
#print ATG.Cancellation.choose_on_axis
#print axioms ATG.Cancellation.choose_on_axis
#check ATG.Cancellation.OnLine
#print ATG.Cancellation.OnLine
#print axioms ATG.Cancellation.OnLine
#check ATG.Cancellation.line_axis
#print ATG.Cancellation.line_axis
#print axioms ATG.Cancellation.line_axis
#check ATG.Cancellation.line_iff_axis
#print ATG.Cancellation.line_iff_axis
#print axioms ATG.Cancellation.line_iff_axis
#check ATG.Cancellation.centralProj_iff_commute
#print ATG.Cancellation.centralProj_iff_commute
#print axioms ATG.Cancellation.centralProj_iff_commute
#check ATG.Cancellation.mixedColumn
#print ATG.Cancellation.mixedColumn
#print axioms ATG.Cancellation.mixedColumn
#check ATG.Cancellation.mixedColumn_sum
#print ATG.Cancellation.mixedColumn_sum
#print axioms ATG.Cancellation.mixedColumn_sum
#check ATG.Cancellation.mixed_degenerates_of_labelled
#print ATG.Cancellation.mixed_degenerates_of_labelled
#print axioms ATG.Cancellation.mixed_degenerates_of_labelled
#check ATG.Cancellation.mixed_iff_labelled_of_central
#print ATG.Cancellation.mixed_iff_labelled_of_central
#print axioms ATG.Cancellation.mixed_iff_labelled_of_central
#check ATG.Cancellation.Moving.Pair
#print ATG.Cancellation.Moving.Pair
#print axioms ATG.Cancellation.Moving.Pair
#check ATG.Cancellation.Moving.adj
#print ATG.Cancellation.Moving.adj
#print axioms ATG.Cancellation.Moving.adj
#check ATG.Cancellation.Moving.center
#print ATG.Cancellation.Moving.center
#print axioms ATG.Cancellation.Moving.center
#check ATG.Cancellation.Moving.one_mem
#print ATG.Cancellation.Moving.one_mem
#print axioms ATG.Cancellation.Moving.one_mem
#check ATG.Cancellation.Moving.center_mul
#print ATG.Cancellation.Moving.center_mul
#print axioms ATG.Cancellation.Moving.center_mul
#check ATG.Cancellation.Moving.center_step
#print ATG.Cancellation.Moving.center_step
#print axioms ATG.Cancellation.Moving.center_step
#check ATG.Cancellation.Moving.central_left
#print ATG.Cancellation.Moving.central_left
#print axioms ATG.Cancellation.Moving.central_left
#check ATG.Cancellation.Moving.Converges
#print ATG.Cancellation.Moving.Converges
#print axioms ATG.Cancellation.Moving.Converges
#check ATG.Cancellation.Moving.Converges.adj_upper
#print ATG.Cancellation.Moving.Converges.adj_upper
#print axioms ATG.Cancellation.Moving.Converges.adj_upper
#check ATG.Cancellation.Moving.Converges.center_upper
#print ATG.Cancellation.Moving.Converges.center_upper
#print axioms ATG.Cancellation.Moving.Converges.center_upper
#check ATG.Cancellation.GHZ.multiplier_iff
#print ATG.Cancellation.GHZ.multiplier_iff
#print axioms ATG.Cancellation.GHZ.multiplier_iff
#check ATG.Cancellation.GHZ.Circuits.components
#print ATG.Cancellation.GHZ.Circuits.components
#print axioms ATG.Cancellation.GHZ.Circuits.components
#check ATG.Cancellation.GHZ.triple_constant
#print ATG.Cancellation.GHZ.triple_constant
#print axioms ATG.Cancellation.GHZ.triple_constant
#check ATG.Cancellation.GHZ.Blocks.components
#print ATG.Cancellation.GHZ.Blocks.components
#print axioms ATG.Cancellation.GHZ.Blocks.components
#check ATG.Cancellation.Moving.conjugate
#print ATG.Cancellation.Moving.conjugate
#print axioms ATG.Cancellation.Moving.conjugate
#check ATG.Cancellation.Moving.conjugate_mul
#print ATG.Cancellation.Moving.conjugate_mul
#print axioms ATG.Cancellation.Moving.conjugate_mul
#check ATG.Cancellation.Moving.conjugate_adj
#print ATG.Cancellation.Moving.conjugate_adj
#print axioms ATG.Cancellation.Moving.conjugate_adj
#check ATG.Cancellation.Moving.conjugate_center
#print ATG.Cancellation.Moving.conjugate_center
#print axioms ATG.Cancellation.Moving.conjugate_center
#check ATG.Cancellation.Moving.dim_conjugate
#print ATG.Cancellation.Moving.dim_conjugate
#print axioms ATG.Cancellation.Moving.dim_conjugate
#check ATG.Cancellation.Moving.adj_mixed_le
#print ATG.Cancellation.Moving.adj_mixed_le
#print axioms ATG.Cancellation.Moving.adj_mixed_le
#check ATG.Cancellation.Moving.endpoints
#print ATG.Cancellation.Moving.endpoints
#print axioms ATG.Cancellation.Moving.endpoints
#check ATG.Cancellation.Degenerates.transport
#print ATG.Cancellation.Degenerates.transport
#print axioms ATG.Cancellation.Degenerates.transport
#check ATG.Cancellation.ghz
#print ATG.Cancellation.ghz
#print axioms ATG.Cancellation.ghz
#check ATG.Cancellation.copies
#print ATG.Cancellation.copies
#print axioms ATG.Cancellation.copies
#check ATG.Cancellation.Simple.copies
#print ATG.Cancellation.Simple.copies
#print axioms ATG.Cancellation.Simple.copies
#check ATG.Cancellation.reorder
#print ATG.Cancellation.reorder
#print axioms ATG.Cancellation.reorder
#check ATG.Cancellation.mixed_ghz
#print ATG.Cancellation.mixed_ghz
#print axioms ATG.Cancellation.mixed_ghz
#check ATG.Cancellation.mixed_ghz_iff
#print ATG.Cancellation.mixed_ghz_iff
#print axioms ATG.Cancellation.mixed_ghz_iff
#check ATG.Cancellation.Moving.err
#print ATG.Cancellation.Moving.err
#print axioms ATG.Cancellation.Moving.err
#check ATG.Cancellation.Moving.step
#print ATG.Cancellation.Moving.step
#print axioms ATG.Cancellation.Moving.step
#check ATG.Cancellation.Moving.err_step
#print ATG.Cancellation.Moving.err_step
#print axioms ATG.Cancellation.Moving.err_step
#check ATG.Cancellation.Moving.correct
#print ATG.Cancellation.Moving.correct
#print axioms ATG.Cancellation.Moving.correct
#check ATG.Cancellation.Moving.Upper.idempotent
#print ATG.Cancellation.Moving.Upper.idempotent
#print axioms ATG.Cancellation.Moving.Upper.idempotent
#check ATG.Cancellation.GHZ.part_short
#print ATG.Cancellation.GHZ.part_short
#print axioms ATG.Cancellation.GHZ.part_short
#check ATG.Cancellation.GHZ.dimension_arithmetic
#print ATG.Cancellation.GHZ.dimension_arithmetic
#print axioms ATG.Cancellation.GHZ.dimension_arithmetic
#check ATG.Cancellation.GHZ.tent_edges
#print ATG.Cancellation.GHZ.tent_edges
#print axioms ATG.Cancellation.GHZ.tent_edges
#check ATG.Cancellation.GHZ.unequal_change
#print ATG.Cancellation.GHZ.unequal_change
#print axioms ATG.Cancellation.GHZ.unequal_change
#check ATG.Cancellation.GHZ.target_change
#print ATG.Cancellation.GHZ.target_change
#print axioms ATG.Cancellation.GHZ.target_change
#check ATG.Cancellation.GHZ.prescribed_count
#print ATG.Cancellation.GHZ.prescribed_count
#print axioms ATG.Cancellation.GHZ.prescribed_count
#check ATG.Cancellation.GHZ.four_pairs
#print ATG.Cancellation.GHZ.four_pairs
#print axioms ATG.Cancellation.GHZ.four_pairs
#check ATG.Cancellation.GHZ.thirty_lengths
#print ATG.Cancellation.GHZ.thirty_lengths
#print axioms ATG.Cancellation.GHZ.thirty_lengths
#check ATG.Cancellation.GHZ.four_count
#print ATG.Cancellation.GHZ.four_count
#print axioms ATG.Cancellation.GHZ.four_count
#check ATG.Cancellation.GHZ.thirty_schedule
#print ATG.Cancellation.GHZ.thirty_schedule
#print axioms ATG.Cancellation.GHZ.thirty_schedule
#check ATG.Cancellation.GHZ.thirty_supplied
#print ATG.Cancellation.GHZ.thirty_supplied
#print axioms ATG.Cancellation.GHZ.thirty_supplied
#check ATG.Cancellation.Slices.cross_limit
#print ATG.Cancellation.Slices.cross_limit
#print axioms ATG.Cancellation.Slices.cross_limit
#check ATG.Cancellation.Slices.normalized_subseq
#print ATG.Cancellation.Slices.normalized_subseq
#print axioms ATG.Cancellation.Slices.normalized_subseq
#check ATG.Cancellation.Slices.scaled_of_products
#print ATG.Cancellation.Slices.scaled_of_products
#print axioms ATG.Cancellation.Slices.scaled_of_products
#check ATG.Cancellation.labelled_degenerates_iff
#print ATG.Cancellation.labelled_degenerates_iff
#print axioms ATG.Cancellation.labelled_degenerates_iff
#check ATG.Cancellation.rank_of_degenerates
#print ATG.Cancellation.rank_of_degenerates
#print axioms ATG.Cancellation.rank_of_degenerates
#check ATG.Cancellation.dependent_of_degenerates
#print ATG.Cancellation.dependent_of_degenerates
#print axioms ATG.Cancellation.dependent_of_degenerates
#check ATG.Cancellation.GHZ.present_lists
#print ATG.Cancellation.GHZ.present_lists
#print axioms ATG.Cancellation.GHZ.present_lists
#check ATG.Cancellation.GHZ.Circuits.dependent_iff_contains
#print ATG.Cancellation.GHZ.Circuits.dependent_iff_contains
#print axioms ATG.Cancellation.GHZ.Circuits.dependent_iff_contains
#check ATG.Cancellation.GHZ.Circuits.minimal_iff
#print ATG.Cancellation.GHZ.Circuits.minimal_iff
#print axioms ATG.Cancellation.GHZ.Circuits.minimal_iff
#check ATG.Cancellation.GHZ.Blocks.test_multiplier
#print ATG.Cancellation.GHZ.Blocks.test_multiplier
#print axioms ATG.Cancellation.GHZ.Blocks.test_multiplier
#check ATG.Cancellation.GHZ.Blocks.eq_by_tests
#print ATG.Cancellation.GHZ.Blocks.eq_by_tests
#print axioms ATG.Cancellation.GHZ.Blocks.eq_by_tests
#check ATG.Cancellation.GHZ.contained_circuit
#print ATG.Cancellation.GHZ.contained_circuit
#print axioms ATG.Cancellation.GHZ.contained_circuit
#check ATG.Cancellation.GHZ.adjust_chosen
#print ATG.Cancellation.GHZ.adjust_chosen
#print axioms ATG.Cancellation.GHZ.adjust_chosen
#check ATG.Cancellation.GHZ.representative_offset
#print ATG.Cancellation.GHZ.representative_offset
#print axioms ATG.Cancellation.GHZ.representative_offset
#check ATG.Cancellation.GHZ.other_chosen_offset
#print ATG.Cancellation.GHZ.other_chosen_offset
#print axioms ATG.Cancellation.GHZ.other_chosen_offset
#check ATG.Cancellation.GHZ.split_iff
#print ATG.Cancellation.GHZ.split_iff
#print axioms ATG.Cancellation.GHZ.split_iff
#check ATG.Cancellation.GHZ.ghz_split_iff
#print ATG.Cancellation.GHZ.ghz_split_iff
#print axioms ATG.Cancellation.GHZ.ghz_split_iff
#check ATG.Cancellation.GHZ.divisor
#print ATG.Cancellation.GHZ.divisor
#print axioms ATG.Cancellation.GHZ.divisor
#check ATG.Cancellation.GHZ.standard_divisor
#print ATG.Cancellation.GHZ.standard_divisor
#print axioms ATG.Cancellation.GHZ.standard_divisor
#check ATG.Cancellation.GHZ.nonmonotone
#print ATG.Cancellation.GHZ.nonmonotone
#print axioms ATG.Cancellation.GHZ.nonmonotone
#check ATG.Cancellation.ghz_ne_zero
#print ATG.Cancellation.ghz_ne_zero
#print axioms ATG.Cancellation.ghz_ne_zero
#check ATG.Cancellation.mixed_ghz_one_iff
#print ATG.Cancellation.mixed_ghz_one_iff
#print axioms ATG.Cancellation.mixed_ghz_one_iff
#check ATG.Cancellation.repeated
#print ATG.Cancellation.repeated
#print axioms ATG.Cancellation.repeated
#check ATG.Cancellation.repeated_iff
#print ATG.Cancellation.repeated_iff
#print axioms ATG.Cancellation.repeated_iff
#check ATG.Cancellation.ghzDot
#print ATG.Cancellation.ghzDot
#print axioms ATG.Cancellation.ghzDot
#check ATG.Cancellation.ghzDot_ne_zero
#print ATG.Cancellation.ghzDot_ne_zero
#print axioms ATG.Cancellation.ghzDot_ne_zero
#check ATG.Cancellation.reorderDot
#print ATG.Cancellation.reorderDot
#print axioms ATG.Cancellation.reorderDot
#check ATG.Cancellation.mixed_ghzDot
#print ATG.Cancellation.mixed_ghzDot
#print axioms ATG.Cancellation.mixed_ghzDot
#check ATG.Cancellation.mixed_ghzDot_iff
#print ATG.Cancellation.mixed_ghzDot_iff
#print axioms ATG.Cancellation.mixed_ghzDot_iff
#check ATG.Cancellation.Slices.product_roots
#print ATG.Cancellation.Slices.product_roots
#print axioms ATG.Cancellation.Slices.product_roots
#check ATG.Cancellation.Slices.perm_of_products
#print ATG.Cancellation.Slices.perm_of_products
#print axioms ATG.Cancellation.Slices.perm_of_products
#check ATG.Cancellation.Slices.perm_of_normalized
#print ATG.Cancellation.Slices.perm_of_normalized
#print axioms ATG.Cancellation.Slices.perm_of_normalized
#check ATG.Cancellation.Slices.perm_of_cross
#print ATG.Cancellation.Slices.perm_of_cross
#print axioms ATG.Cancellation.Slices.perm_of_cross
#check ATG.Cancellation.frameMap_basis
#print ATG.Cancellation.frameMap_basis
#print axioms ATG.Cancellation.frameMap_basis
#check ATG.Cancellation.frameMap_bijective_blocks
#print ATG.Cancellation.frameMap_bijective_blocks
#print axioms ATG.Cancellation.frameMap_bijective_blocks
#check ATG.Cancellation.frameMap_eventually
#print ATG.Cancellation.frameMap_eventually
#print axioms ATG.Cancellation.frameMap_eventually
#check ATG.Cancellation.frame_scale_basis
#print ATG.Cancellation.frame_scale_basis
#print axioms ATG.Cancellation.frame_scale_basis
#check ATG.Cancellation.frame_denominator
#print ATG.Cancellation.frame_denominator
#print axioms ATG.Cancellation.frame_denominator
#check ATG.Cancellation.frameCoord
#print ATG.Cancellation.frameCoord
#print axioms ATG.Cancellation.frameCoord
#check ATG.Cancellation.frameCoord_tmul
#print ATG.Cancellation.frameCoord_tmul
#print axioms ATG.Cancellation.frameCoord_tmul
#check ATG.Cancellation.frameMap
#print ATG.Cancellation.frameMap
#print axioms ATG.Cancellation.frameMap
#check ATG.Cancellation.frameMap_apply
#print ATG.Cancellation.frameMap_apply
#print axioms ATG.Cancellation.frameMap_apply
#check ATG.Cancellation.frameMap_id
#print ATG.Cancellation.frameMap_id
#print axioms ATG.Cancellation.frameMap_id
#check ATG.Cancellation.frameMap_limit
#print ATG.Cancellation.frameMap_limit
#print axioms ATG.Cancellation.frameMap_limit
#check ATG.Cancellation.frameMap_dual
#print ATG.Cancellation.frameMap_dual
#print axioms ATG.Cancellation.frameMap_dual
#check ATG.Cancellation.frameMap_coord
#print ATG.Cancellation.frameMap_coord
#print axioms ATG.Cancellation.frameMap_coord
#check ATG.Cancellation.frameMap_nonzero
#print ATG.Cancellation.frameMap_nonzero
#print axioms ATG.Cancellation.frameMap_nonzero
#check ATG.Cancellation.frame_transitions
#print ATG.Cancellation.frame_transitions
#print axioms ATG.Cancellation.frame_transitions
#check ATG.Cancellation.Moving.mark
#print ATG.Cancellation.Moving.mark
#print axioms ATG.Cancellation.Moving.mark
#check ATG.Cancellation.Moving.mark_squared
#print ATG.Cancellation.Moving.mark_squared
#print axioms ATG.Cancellation.Moving.mark_squared
#check ATG.Cancellation.Moving.mark_orthogonal
#print ATG.Cancellation.Moving.mark_orthogonal
#print axioms ATG.Cancellation.Moving.mark_orthogonal
#check ATG.Cancellation.Moving.mark_ne_zero
#print ATG.Cancellation.Moving.mark_ne_zero
#print axioms ATG.Cancellation.Moving.mark_ne_zero
#check ATG.Cancellation.Moving.block_left
#print ATG.Cancellation.Moving.block_left
#print axioms ATG.Cancellation.Moving.block_left
#check ATG.Cancellation.Moving.block_right
#print ATG.Cancellation.Moving.block_right
#print axioms ATG.Cancellation.Moving.block_right
#check ATG.Cancellation.Moving.mark_mem
#print ATG.Cancellation.Moving.mark_mem
#print axioms ATG.Cancellation.Moving.mark_mem
#check ATG.Cancellation.Moving.matching
#print ATG.Cancellation.Moving.matching
#print axioms ATG.Cancellation.Moving.matching
#check ATG.Cancellation.Moving.fix_pair
#print ATG.Cancellation.Moving.fix_pair
#print axioms ATG.Cancellation.Moving.fix_pair
#check ATG.Cancellation.Moving.small_idempotent
#print ATG.Cancellation.Moving.small_idempotent
#print axioms ATG.Cancellation.Moving.small_idempotent
#check ATG.Cancellation.Moving.lift_marks
#print ATG.Cancellation.Moving.lift_marks
#print axioms ATG.Cancellation.Moving.lift_marks
#check ATG.Cancellation.FrameLimit.iff_tendsto
#print ATG.Cancellation.FrameLimit.iff_tendsto
#print axioms ATG.Cancellation.FrameLimit.iff_tendsto
#check ATG.Cancellation.degenerates_iff_tendsto
#print ATG.Cancellation.degenerates_iff_tendsto
#print axioms ATG.Cancellation.degenerates_iff_tendsto
#check ATG.Cancellation.labelled_scaled_tendsto_iff
#print ATG.Cancellation.labelled_scaled_tendsto_iff
#print axioms ATG.Cancellation.labelled_scaled_tendsto_iff
#check ATG.Cancellation.Moving.Upper.projection_norm
#print ATG.Cancellation.Moving.Upper.projection_norm
#print axioms ATG.Cancellation.Moving.Upper.projection_norm
#check ATG.Cancellation.Moving.Upper.projection_inverse
#print ATG.Cancellation.Moving.Upper.projection_inverse
#print axioms ATG.Cancellation.Moving.Upper.projection_inverse
#check ATG.Cancellation.Moving.stable_correction
#print ATG.Cancellation.Moving.stable_correction
#print axioms ATG.Cancellation.Moving.stable_correction
#check ATG.Cancellation.Moving.basis_from_values
#print ATG.Cancellation.Moving.basis_from_values
#print axioms ATG.Cancellation.Moving.basis_from_values
#check ATG.Cancellation.Moving.upper_of_limit
#print ATG.Cancellation.Moving.upper_of_limit
#print axioms ATG.Cancellation.Moving.upper_of_limit
#check ATG.Cancellation.Moving.lift_of_limit
#print ATG.Cancellation.Moving.lift_of_limit
#print axioms ATG.Cancellation.Moving.lift_of_limit
#check ATG.Cancellation.Moving.marked_formula
#print ATG.Cancellation.Moving.marked_formula
#print axioms ATG.Cancellation.Moving.marked_formula
#check ATG.Cancellation.Moving.block_limits
#print ATG.Cancellation.Moving.block_limits
#print axioms ATG.Cancellation.Moving.block_limits
#check ATG.Cancellation.Moving.block_frames
#print ATG.Cancellation.Moving.block_frames
#print axioms ATG.Cancellation.Moving.block_frames
#check ATG.Cancellation.Moving.extend_values
#print ATG.Cancellation.Moving.extend_values
#print axioms ATG.Cancellation.Moving.extend_values
#check ATG.Cancellation.Moving.frames
#print ATG.Cancellation.Moving.frames
#print axioms ATG.Cancellation.Moving.frames
#check ATG.Cancellation.Moving.marked_image
#print ATG.Cancellation.Moving.marked_image
#print axioms ATG.Cancellation.Moving.marked_image
#check ATG.Cancellation.Moving.Upper
#print ATG.Cancellation.Moving.Upper
#print axioms ATG.Cancellation.Moving.Upper
#check ATG.Cancellation.Moving.Upper.estimate
#print ATG.Cancellation.Moving.Upper.estimate
#print axioms ATG.Cancellation.Moving.Upper.estimate
#check ATG.Cancellation.Moving.Upper.lift
#print ATG.Cancellation.Moving.Upper.lift
#print axioms ATG.Cancellation.Moving.Upper.lift
#check ATG.Cancellation.GHZ.two_fibers
#print ATG.Cancellation.GHZ.two_fibers
#print axioms ATG.Cancellation.GHZ.two_fibers
#check ATG.Cancellation.GHZ.assign_fibers
#print ATG.Cancellation.GHZ.assign_fibers
#print axioms ATG.Cancellation.GHZ.assign_fibers
#check ATG.Cancellation.GHZ.part_assignment
#print ATG.Cancellation.GHZ.part_assignment
#print axioms ATG.Cancellation.GHZ.part_assignment
#check ATG.Cancellation.GHZ.three_to_two
#print ATG.Cancellation.GHZ.three_to_two
#print axioms ATG.Cancellation.GHZ.three_to_two
#check ATG.Cancellation.GHZ.three_split
#print ATG.Cancellation.GHZ.three_split
#print axioms ATG.Cancellation.GHZ.three_split
#check ATG.Cancellation.GHZ.packing_of_deg
#print ATG.Cancellation.GHZ.packing_of_deg
#print axioms ATG.Cancellation.GHZ.packing_of_deg
#check ATG.Cancellation.GHZ.tent
#print ATG.Cancellation.GHZ.tent
#print axioms ATG.Cancellation.GHZ.tent
#check ATG.Cancellation.GHZ.tent_le
#print ATG.Cancellation.GHZ.tent_le
#print axioms ATG.Cancellation.GHZ.tent_le
#check ATG.Cancellation.GHZ.secondDiff
#print ATG.Cancellation.GHZ.secondDiff
#print axioms ATG.Cancellation.GHZ.secondDiff
#check ATG.Cancellation.GHZ.endpointDiff
#print ATG.Cancellation.GHZ.endpointDiff
#print axioms ATG.Cancellation.GHZ.endpointDiff
#check ATG.Cancellation.GHZ.tent_second
#print ATG.Cancellation.GHZ.tent_second
#print axioms ATG.Cancellation.GHZ.tent_second
#check ATG.Cancellation.GHZ.tent_endpoint
#print ATG.Cancellation.GHZ.tent_endpoint
#print axioms ATG.Cancellation.GHZ.tent_endpoint
#check ATG.Cancellation.GHZ.boundary
#print ATG.Cancellation.GHZ.boundary
#print axioms ATG.Cancellation.GHZ.boundary
#check ATG.Cancellation.GHZ.weighted_step
#print ATG.Cancellation.GHZ.weighted_step
#print axioms ATG.Cancellation.GHZ.weighted_step
#check ATG.Cancellation.GHZ.sum_middle
#print ATG.Cancellation.GHZ.sum_middle
#print axioms ATG.Cancellation.GHZ.sum_middle
#check ATG.Cancellation.GHZ.weighted_second
#print ATG.Cancellation.GHZ.weighted_second
#print axioms ATG.Cancellation.GHZ.weighted_second
#check ATG.Cancellation.GHZ.sum_threshold
#print ATG.Cancellation.GHZ.sum_threshold
#print axioms ATG.Cancellation.GHZ.sum_threshold
#check ATG.Cancellation.GHZ.match_by_sums
#print ATG.Cancellation.GHZ.match_by_sums
#print axioms ATG.Cancellation.GHZ.match_by_sums
#check ATG.Cancellation.GHZ.splitLengths
#print ATG.Cancellation.GHZ.splitLengths
#print axioms ATG.Cancellation.GHZ.splitLengths
#check ATG.Cancellation.GHZ.discrepancy
#print ATG.Cancellation.GHZ.discrepancy
#print axioms ATG.Cancellation.GHZ.discrepancy
#check ATG.Cancellation.GHZ.shifted
#print ATG.Cancellation.GHZ.shifted
#print axioms ATG.Cancellation.GHZ.shifted
#check ATG.Cancellation.GHZ.equal_split
#print ATG.Cancellation.GHZ.equal_split
#print axioms ATG.Cancellation.GHZ.equal_split
#check ATG.Cancellation.GHZ.ordinary_split
#print ATG.Cancellation.GHZ.ordinary_split
#print axioms ATG.Cancellation.GHZ.ordinary_split
#check ATG.Cancellation.GHZ.central_split
#print ATG.Cancellation.GHZ.central_split
#print axioms ATG.Cancellation.GHZ.central_split
#check ATG.Cancellation.GHZ.allowed_split
#print ATG.Cancellation.GHZ.allowed_split
#print axioms ATG.Cancellation.GHZ.allowed_split
#check ATG.Cancellation.GHZ.discrepancy_one
#print ATG.Cancellation.GHZ.discrepancy_one
#print axioms ATG.Cancellation.GHZ.discrepancy_one
#check ATG.Cancellation.GHZ.discrepancy_zero
#print ATG.Cancellation.GHZ.discrepancy_zero
#print axioms ATG.Cancellation.GHZ.discrepancy_zero
#check ATG.Cancellation.GHZ.discrepancy_sum
#print ATG.Cancellation.GHZ.discrepancy_sum
#print axioms ATG.Cancellation.GHZ.discrepancy_sum
#check ATG.Cancellation.GHZ.weightTest
#print ATG.Cancellation.GHZ.weightTest
#print axioms ATG.Cancellation.GHZ.weightTest
#check ATG.Cancellation.GHZ.weight_discrepancy
#print ATG.Cancellation.GHZ.weight_discrepancy
#print axioms ATG.Cancellation.GHZ.weight_discrepancy
#check ATG.Cancellation.GHZ.central_count
#print ATG.Cancellation.GHZ.central_count
#print axioms ATG.Cancellation.GHZ.central_count
#check ATG.Cancellation.GHZ.switches
#print ATG.Cancellation.GHZ.switches
#print axioms ATG.Cancellation.GHZ.switches
#check ATG.Cancellation.GHZ.switches_le
#print ATG.Cancellation.GHZ.switches_le
#print axioms ATG.Cancellation.GHZ.switches_le
#check ATG.Cancellation.GHZ.schedule
#print ATG.Cancellation.GHZ.schedule
#print axioms ATG.Cancellation.GHZ.schedule
#check ATG.Cancellation.GHZ.schedule_count
#print ATG.Cancellation.GHZ.schedule_count
#print axioms ATG.Cancellation.GHZ.schedule_count
#check ATG.Cancellation.GHZ.schedule_discrepancy
#print ATG.Cancellation.GHZ.schedule_discrepancy
#print axioms ATG.Cancellation.GHZ.schedule_discrepancy
#check ATG.Cancellation.GHZ.schedule_exact
#print ATG.Cancellation.GHZ.schedule_exact
#print axioms ATG.Cancellation.GHZ.schedule_exact
#check ATG.Cancellation.GHZ.packing_iff
#print ATG.Cancellation.GHZ.packing_iff
#print axioms ATG.Cancellation.GHZ.packing_iff
#check ATG.Cancellation.GHZ.count
#print ATG.Cancellation.GHZ.count
#print axioms ATG.Cancellation.GHZ.count
#check ATG.Cancellation.GHZ.count_surj
#print ATG.Cancellation.GHZ.count_surj
#print axioms ATG.Cancellation.GHZ.count_surj
#check ATG.Cancellation.GHZ.partition_exists
#print ATG.Cancellation.GHZ.partition_exists
#print axioms ATG.Cancellation.GHZ.partition_exists
#check ATG.Cancellation.GHZ.pull
#print ATG.Cancellation.GHZ.pull
#print axioms ATG.Cancellation.GHZ.pull
#check ATG.Cancellation.GHZ.pull_injective
#print ATG.Cancellation.GHZ.pull_injective
#print axioms ATG.Cancellation.GHZ.pull_injective
#check ATG.Cancellation.GHZ.blockMap
#print ATG.Cancellation.GHZ.blockMap
#print axioms ATG.Cancellation.GHZ.blockMap
#check ATG.Cancellation.GHZ.blockMap_apply
#print ATG.Cancellation.GHZ.blockMap_apply
#print axioms ATG.Cancellation.GHZ.blockMap_apply
#check ATG.Cancellation.GHZ.blockMap_injective
#print ATG.Cancellation.GHZ.blockMap_injective
#print axioms ATG.Cancellation.GHZ.blockMap_injective
#check ATG.Cancellation.GHZ.blockMap_range
#print ATG.Cancellation.GHZ.blockMap_range
#print axioms ATG.Cancellation.GHZ.blockMap_range
#check ATG.Cancellation.GHZ.combine
#print ATG.Cancellation.GHZ.combine
#print axioms ATG.Cancellation.GHZ.combine
#check ATG.Cancellation.GHZ.combine_single
#print ATG.Cancellation.GHZ.combine_single
#print axioms ATG.Cancellation.GHZ.combine_single
#check ATG.Cancellation.GHZ.combine_span
#print ATG.Cancellation.GHZ.combine_span
#print axioms ATG.Cancellation.GHZ.combine_span
#check ATG.Cancellation.GHZ.realize
#print ATG.Cancellation.GHZ.realize
#print axioms ATG.Cancellation.GHZ.realize
#check ATG.Cancellation.GHZ.descend
#print ATG.Cancellation.GHZ.descend
#print axioms ATG.Cancellation.GHZ.descend
#check ATG.Cancellation.finrank_span_limit_le
#print ATG.Cancellation.finrank_span_limit_le
#print axioms ATG.Cancellation.finrank_span_limit_le
#check ATG.Cancellation.finrank_range_limit_le
#print ATG.Cancellation.finrank_range_limit_le
#print axioms ATG.Cancellation.finrank_range_limit_le
#check ATG.Cancellation.rank_le_of_scaled
#print ATG.Cancellation.rank_le_of_scaled
#print axioms ATG.Cancellation.rank_le_of_scaled
#check ATG.Cancellation.frame_ratios
#print ATG.Cancellation.frame_ratios
#print axioms ATG.Cancellation.frame_ratios
#check ATG.Cancellation.frame_rescaled
#print ATG.Cancellation.frame_rescaled
#print axioms ATG.Cancellation.frame_rescaled
#check ATG.Cancellation.labelled_of_frames
#print ATG.Cancellation.labelled_of_frames
#print axioms ATG.Cancellation.labelled_of_frames
#check ATG.Cancellation.GHZ.Blocks
#print ATG.Cancellation.GHZ.Blocks
#print axioms ATG.Cancellation.GHZ.Blocks
#check ATG.Cancellation.GHZ.Circuits
#print ATG.Cancellation.GHZ.Circuits
#print axioms ATG.Cancellation.GHZ.Circuits
#check ATG.Cancellation.GHZ.count_le
#print ATG.Cancellation.GHZ.count_le
#print axioms ATG.Cancellation.GHZ.count_le
#check ATG.Cancellation.GHZ.count_two
#print ATG.Cancellation.GHZ.count_two
#print axioms ATG.Cancellation.GHZ.count_two
#check ATG.Cancellation.GHZ.simple_of_small
#print ATG.Cancellation.GHZ.simple_of_small
#print axioms ATG.Cancellation.GHZ.simple_of_small
#check ATG.Cancellation.GHZ.Circuits.simple
#print ATG.Cancellation.GHZ.Circuits.simple
#print axioms ATG.Cancellation.GHZ.Circuits.simple
#check ATG.Cancellation.GHZ.Blocks.simple
#print ATG.Cancellation.GHZ.Blocks.simple
#print axioms ATG.Cancellation.GHZ.Blocks.simple
#check ATG.Cancellation.GHZ.dependent_iff
#print ATG.Cancellation.GHZ.dependent_iff
#print axioms ATG.Cancellation.GHZ.dependent_iff
#check ATG.Cancellation.GHZ.Blocks.dependent
#print ATG.Cancellation.GHZ.Blocks.dependent
#print axioms ATG.Cancellation.GHZ.Blocks.dependent
#check ATG.Cancellation.GHZ.Circuits.contains
#print ATG.Cancellation.GHZ.Circuits.contains
#print axioms ATG.Cancellation.GHZ.Circuits.contains
#check ATG.Cancellation.GHZ.repeatBlock
#print ATG.Cancellation.GHZ.repeatBlock
#print axioms ATG.Cancellation.GHZ.repeatBlock
#check ATG.Cancellation.GHZ.repeatCircuit
#print ATG.Cancellation.GHZ.repeatCircuit
#print axioms ATG.Cancellation.GHZ.repeatCircuit
#check ATG.Cancellation.GHZ.count_repeatBlock
#print ATG.Cancellation.GHZ.count_repeatBlock
#print axioms ATG.Cancellation.GHZ.count_repeatBlock
#check ATG.Cancellation.GHZ.count_repeatCircuit
#print ATG.Cancellation.GHZ.count_repeatCircuit
#print axioms ATG.Cancellation.GHZ.count_repeatCircuit
#check ATG.Cancellation.GHZ.combine_copies
#print ATG.Cancellation.GHZ.combine_copies
#print axioms ATG.Cancellation.GHZ.combine_copies
#check ATG.Cancellation.GHZ.span_copies
#print ATG.Cancellation.GHZ.span_copies
#print axioms ATG.Cancellation.GHZ.span_copies
#check ATG.Cancellation.GHZ.Blocks.repeat
#print ATG.Cancellation.GHZ.Blocks.repeat
#print axioms ATG.Cancellation.GHZ.Blocks.repeat
#check ATG.Cancellation.GHZ.Circuits.repeat
#print ATG.Cancellation.GHZ.Circuits.repeat
#print axioms ATG.Cancellation.GHZ.Circuits.repeat
#check ATG.Cancellation.GHZ.route
#print ATG.Cancellation.GHZ.route
#print axioms ATG.Cancellation.GHZ.route
#check ATG.Cancellation.GHZ.count_block
#print ATG.Cancellation.GHZ.count_block
#print axioms ATG.Cancellation.GHZ.count_block
#check ATG.Cancellation.GHZ.count_route
#print ATG.Cancellation.GHZ.count_route
#print axioms ATG.Cancellation.GHZ.count_route
#check ATG.Cancellation.GHZ.route_iff
#print ATG.Cancellation.GHZ.route_iff
#print axioms ATG.Cancellation.GHZ.route_iff
#check ATG.Cancellation.columnMap
#print ATG.Cancellation.columnMap
#print axioms ATG.Cancellation.columnMap
#check ATG.Cancellation.columnMap_sum
#print ATG.Cancellation.columnMap_sum
#print axioms ATG.Cancellation.columnMap_sum
#check ATG.Cancellation.degenerates_of_scaled
#print ATG.Cancellation.degenerates_of_scaled
#print axioms ATG.Cancellation.degenerates_of_scaled
#check ATG.Cancellation.Moving.sequence
#print ATG.Cancellation.Moving.sequence
#print axioms ATG.Cancellation.Moving.sequence
#check ATG.Cancellation.Moving.weak_sequence
#print ATG.Cancellation.Moving.weak_sequence
#print axioms ATG.Cancellation.Moving.weak_sequence
#check ATG.Cancellation.GHZ.BlockIdx
#print ATG.Cancellation.GHZ.BlockIdx
#print axioms ATG.Cancellation.GHZ.BlockIdx
#check ATG.Cancellation.GHZ.CircuitIdx
#print ATG.Cancellation.GHZ.CircuitIdx
#print axioms ATG.Cancellation.GHZ.CircuitIdx
#check ATG.Cancellation.GHZ.parts
#print ATG.Cancellation.GHZ.parts
#print axioms ATG.Cancellation.GHZ.parts
#check ATG.Cancellation.GHZ.lengths
#print ATG.Cancellation.GHZ.lengths
#print axioms ATG.Cancellation.GHZ.lengths
#check ATG.Cancellation.GHZ.card_blocks
#print ATG.Cancellation.GHZ.card_blocks
#print axioms ATG.Cancellation.GHZ.card_blocks
#check ATG.Cancellation.GHZ.card_circuits
#print ATG.Cancellation.GHZ.card_circuits
#print axioms ATG.Cancellation.GHZ.card_circuits
#check ATG.Cancellation.GHZ.parts_pos
#print ATG.Cancellation.GHZ.parts_pos
#print axioms ATG.Cancellation.GHZ.parts_pos
#check ATG.Cancellation.GHZ.parts_pair
#print ATG.Cancellation.GHZ.parts_pair
#print axioms ATG.Cancellation.GHZ.parts_pair
#check ATG.Cancellation.GHZ.lengths_bound
#print ATG.Cancellation.GHZ.lengths_bound
#print axioms ATG.Cancellation.GHZ.lengths_bound
#check ATG.Cancellation.GHZ.lengths_min
#print ATG.Cancellation.GHZ.lengths_min
#print axioms ATG.Cancellation.GHZ.lengths_min
#check ATG.Cancellation.GHZ.parts_sum
#print ATG.Cancellation.GHZ.parts_sum
#print axioms ATG.Cancellation.GHZ.parts_sum
#check ATG.Cancellation.GHZ.lengths_sum
#print ATG.Cancellation.GHZ.lengths_sum
#print axioms ATG.Cancellation.GHZ.lengths_sum
#check ATG.Cancellation.GHZ.double_sum
#print ATG.Cancellation.GHZ.double_sum
#print axioms ATG.Cancellation.GHZ.double_sum
#check ATG.Cancellation.GHZ.parts_total
#print ATG.Cancellation.GHZ.parts_total
#print axioms ATG.Cancellation.GHZ.parts_total
#check ATG.Cancellation.GHZ.lengths_total
#print ATG.Cancellation.GHZ.lengths_total
#print axioms ATG.Cancellation.GHZ.lengths_total
#check ATG.Cancellation.GHZ.parts_rank_total
#print ATG.Cancellation.GHZ.parts_rank_total
#print axioms ATG.Cancellation.GHZ.parts_rank_total
#check ATG.Cancellation.GHZ.lengths_rank_total
#print ATG.Cancellation.GHZ.lengths_rank_total
#print axioms ATG.Cancellation.GHZ.lengths_rank_total
#check ATG.Cancellation.Slices.inputMatrix
#print ATG.Cancellation.Slices.inputMatrix
#print axioms ATG.Cancellation.Slices.inputMatrix
#check ATG.Cancellation.Slices.contract
#print ATG.Cancellation.Slices.contract
#print axioms ATG.Cancellation.Slices.contract
#check ATG.Cancellation.Slices.contract_labelled
#print ATG.Cancellation.Slices.contract_labelled
#print axioms ATG.Cancellation.Slices.contract_labelled
#check ATG.Cancellation.Slices.contract_image
#print ATG.Cancellation.Slices.contract_image
#print axioms ATG.Cancellation.Slices.contract_image
#check ATG.Cancellation.Slices.det_image
#print ATG.Cancellation.Slices.det_image
#print axioms ATG.Cancellation.Slices.det_image
#check ATG.Cancellation.Slices.det_limit
#print ATG.Cancellation.Slices.det_limit
#print axioms ATG.Cancellation.Slices.det_limit
#check ATG.Cancellation.GHZ.project
#print ATG.Cancellation.GHZ.project
#print axioms ATG.Cancellation.GHZ.project
#check ATG.Cancellation.GHZ.adjust
#print ATG.Cancellation.GHZ.adjust
#print axioms ATG.Cancellation.GHZ.adjust
#check ATG.Cancellation.GHZ.adjust_eq
#print ATG.Cancellation.GHZ.adjust_eq
#print axioms ATG.Cancellation.GHZ.adjust_eq
#check ATG.Cancellation.GHZ.project_single
#print ATG.Cancellation.GHZ.project_single
#print axioms ATG.Cancellation.GHZ.project_single
#check ATG.Cancellation.GHZ.adjust_single
#print ATG.Cancellation.GHZ.adjust_single
#print axioms ATG.Cancellation.GHZ.adjust_single
#check ATG.Cancellation.GHZ.Circuits.reindex
#print ATG.Cancellation.GHZ.Circuits.reindex
#print axioms ATG.Cancellation.GHZ.Circuits.reindex
#check ATG.Cancellation.GHZ.split_maps
#print ATG.Cancellation.GHZ.split_maps
#print axioms ATG.Cancellation.GHZ.split_maps
#check ATG.Cancellation.GHZ.deg_of_packing
#print ATG.Cancellation.GHZ.deg_of_packing
#print axioms ATG.Cancellation.GHZ.deg_of_packing
#check ATG.Cancellation.GHZ.tableRow
#print ATG.Cancellation.GHZ.tableRow
#print axioms ATG.Cancellation.GHZ.tableRow
#check ATG.Cancellation.GHZ.table_thirty
#print ATG.Cancellation.GHZ.table_thirty
#print axioms ATG.Cancellation.GHZ.table_thirty
#check ATG.Cancellation.GHZ.thirty
#print ATG.Cancellation.GHZ.thirty
#print axioms ATG.Cancellation.GHZ.thirty
#check ATG.Cancellation.GHZ.Packing
#print ATG.Cancellation.GHZ.Packing
#print axioms ATG.Cancellation.GHZ.Packing
#check ATG.Cancellation.FrameLimit
#print ATG.Cancellation.FrameLimit
#print axioms ATG.Cancellation.FrameLimit
#check ATG.Cancellation.FrameLimit.map
#print ATG.Cancellation.FrameLimit.map
#print axioms ATG.Cancellation.FrameLimit.map
#check ATG.Cancellation.FrameLimit.tendsto
#print ATG.Cancellation.FrameLimit.tendsto
#print axioms ATG.Cancellation.FrameLimit.tendsto
#check ATG.Cancellation.FrameLimit.pointwise
#print ATG.Cancellation.FrameLimit.pointwise
#print axioms ATG.Cancellation.FrameLimit.pointwise
#check ATG.Cancellation.FrameLimit.eval
#print ATG.Cancellation.FrameLimit.eval
#print axioms ATG.Cancellation.FrameLimit.eval
#check ATG.Cancellation.FrameLimit.comp
#print ATG.Cancellation.FrameLimit.comp
#print axioms ATG.Cancellation.FrameLimit.comp
#check ATG.Cancellation.FrameLimit.correction
#print ATG.Cancellation.FrameLimit.correction
#print axioms ATG.Cancellation.FrameLimit.correction
#check ATG.Cancellation.sum_collapse
#print ATG.Cancellation.sum_collapse
#print axioms ATG.Cancellation.sum_collapse
#check ATG.Cancellation.respectsPairs
#print ATG.Cancellation.respectsPairs
#print axioms ATG.Cancellation.respectsPairs
#check ATG.Cancellation.sum_avoiding
#print ATG.Cancellation.sum_avoiding
#print axioms ATG.Cancellation.sum_avoiding
#check ATG.Cancellation.permutation_profile
#print ATG.Cancellation.permutation_profile
#print axioms ATG.Cancellation.permutation_profile
#check ATG.Cancellation.mixed_iff_projective_over
#print ATG.Cancellation.mixed_iff_projective_over
#print axioms ATG.Cancellation.mixed_iff_projective_over
#check ATG.Cancellation.cancel_local
#print ATG.Cancellation.cancel_local
#print axioms ATG.Cancellation.cancel_local
#check ATG.Cancellation.mixed_iff_projective
#print ATG.Cancellation.mixed_iff_projective
#print axioms ATG.Cancellation.mixed_iff_projective
#check ATG.Cancellation.axes_eq
#print ATG.Cancellation.axes_eq
#print axioms ATG.Cancellation.axes_eq
#check ATG.Cancellation.line_count
#print ATG.Cancellation.line_count
#print axioms ATG.Cancellation.line_count
#check ATG.Cancellation.digit_multiplicity
#print ATG.Cancellation.digit_multiplicity
#print axioms ATG.Cancellation.digit_multiplicity
#check ATG.Cancellation.MinSupport
#print ATG.Cancellation.MinSupport
#print axioms ATG.Cancellation.MinSupport
#check ATG.Cancellation.exists_minSupport
#print ATG.Cancellation.exists_minSupport
#print axioms ATG.Cancellation.exists_minSupport
#check ATG.Cancellation.minSupport_orthogonal
#print ATG.Cancellation.minSupport_orthogonal
#print axioms ATG.Cancellation.minSupport_orthogonal
#check ATG.Cancellation.minSupport_finite
#print ATG.Cancellation.minSupport_finite
#print axioms ATG.Cancellation.minSupport_finite
#check ATG.Cancellation.LocalEquiv
#print ATG.Cancellation.LocalEquiv
#print axioms ATG.Cancellation.LocalEquiv
#check ATG.Cancellation.mixed
#print ATG.Cancellation.mixed
#print axioms ATG.Cancellation.mixed
#check ATG.Cancellation.mixed_apply
#print ATG.Cancellation.mixed_apply
#print axioms ATG.Cancellation.mixed_apply
#check ATG.Cancellation.labelledOver
#print ATG.Cancellation.labelledOver
#print axioms ATG.Cancellation.labelledOver
#check ATG.Cancellation.labelled
#print ATG.Cancellation.labelled
#print axioms ATG.Cancellation.labelled
#check ATG.Cancellation.rescaleLabels
#print ATG.Cancellation.rescaleLabels
#print axioms ATG.Cancellation.rescaleLabels
#check ATG.Cancellation.rescaleLabels_apply
#print ATG.Cancellation.rescaleLabels_apply
#print axioms ATG.Cancellation.rescaleLabels_apply
#check ATG.Cancellation.labelled_of_projective
#print ATG.Cancellation.labelled_of_projective
#print axioms ATG.Cancellation.labelled_of_projective
#check ATG.Cancellation.mixed_of_projective
#print ATG.Cancellation.mixed_of_projective
#print axioms ATG.Cancellation.mixed_of_projective
#check ATG.Cancellation.common_scalars
#print ATG.Cancellation.common_scalars
#print axioms ATG.Cancellation.common_scalars
#check ATG.Cancellation.Reaches.independent
#print ATG.Cancellation.Reaches.independent
#print axioms ATG.Cancellation.Reaches.independent
#check ATG.Cancellation.Reaches.coordinates
#print ATG.Cancellation.Reaches.coordinates
#print axioms ATG.Cancellation.Reaches.coordinates
#check ATG.Cancellation.Reaches.extend
#print ATG.Cancellation.Reaches.extend
#print axioms ATG.Cancellation.Reaches.extend
#check ATG.Cancellation.onLine
#print ATG.Cancellation.onLine
#print axioms ATG.Cancellation.onLine
#check ATG.Cancellation.onLine_scale
#print ATG.Cancellation.onLine_scale
#print axioms ATG.Cancellation.onLine_scale
#check ATG.Cancellation.onLine_of_tmul
#print ATG.Cancellation.onLine_of_tmul
#print axioms ATG.Cancellation.onLine_of_tmul
#check ATG.Cancellation.lineGate
#print ATG.Cancellation.lineGate
#print axioms ATG.Cancellation.lineGate
#check ATG.Cancellation.central_gate
#print ATG.Cancellation.central_gate
#print axioms ATG.Cancellation.central_gate
#check ATG.Cancellation.linePlace
#print ATG.Cancellation.linePlace
#print axioms ATG.Cancellation.linePlace
#check ATG.Cancellation.linePlace_apply
#print ATG.Cancellation.linePlace_apply
#print axioms ATG.Cancellation.linePlace_apply
#check ATG.Cancellation.linePlace_single
#print ATG.Cancellation.linePlace_single
#print axioms ATG.Cancellation.linePlace_single
#check ATG.Cancellation.central_linePlace
#print ATG.Cancellation.central_linePlace
#print axioms ATG.Cancellation.central_linePlace
#check ATG.Cancellation.Multi.diff
#print ATG.Cancellation.Multi.diff
#print axioms ATG.Cancellation.Multi.diff
#check ATG.Cancellation.Multi.diff_apply
#print ATG.Cancellation.Multi.diff_apply
#print axioms ATG.Cancellation.Multi.diff_apply
#check ATG.Cancellation.Multi.diff_ker
#print ATG.Cancellation.Multi.diff_ker
#print axioms ATG.Cancellation.Multi.diff_ker
#check ATG.Cancellation.Multi.count
#print ATG.Cancellation.Multi.count
#print axioms ATG.Cancellation.Multi.count
#check ATG.Cancellation.Multi.entry
#print ATG.Cancellation.Multi.entry
#print axioms ATG.Cancellation.Multi.entry
#check ATG.Cancellation.Multi.assemble
#print ATG.Cancellation.Multi.assemble
#print axioms ATG.Cancellation.Multi.assemble
#check ATG.Cancellation.Multi.entry_assemble
#print ATG.Cancellation.Multi.entry_assemble
#print axioms ATG.Cancellation.Multi.entry_assemble
#check ATG.Cancellation.Multi.assemble_entry
#print ATG.Cancellation.Multi.assemble_entry
#print axioms ATG.Cancellation.Multi.assemble_entry
#check ATG.Cancellation.Multi.blocks
#print ATG.Cancellation.Multi.blocks
#print axioms ATG.Cancellation.Multi.blocks
#check ATG.Cancellation.Multi.blockEquiv
#print ATG.Cancellation.Multi.blockEquiv
#print axioms ATG.Cancellation.Multi.blockEquiv
#check ATG.Cancellation.Multi.diff_block
#print ATG.Cancellation.Multi.diff_block
#print axioms ATG.Cancellation.Multi.diff_block
#check ATG.Cancellation.Multi.diff_dimension
#print ATG.Cancellation.Multi.diff_dimension
#print axioms ATG.Cancellation.Multi.diff_dimension
#check ATG.Cancellation.block_permutation
#print ATG.Cancellation.block_permutation
#print axioms ATG.Cancellation.block_permutation
#check ATG.Cancellation.Multi.projective_iff_of_counts
#print ATG.Cancellation.Multi.projective_iff_of_counts
#print axioms ATG.Cancellation.Multi.projective_iff_of_counts
#check ATG.Cancellation.Multi.strict_of_not_projective
#print ATG.Cancellation.Multi.strict_of_not_projective
#print axioms ATG.Cancellation.Multi.strict_of_not_projective
#check ATG.Cancellation.Multi.strict_simple_target
#print ATG.Cancellation.Multi.strict_simple_target
#print axioms ATG.Cancellation.Multi.strict_simple_target
#check ATG.Cancellation.Multi.projective_iff_of_simple_target
#print ATG.Cancellation.Multi.projective_iff_of_simple_target
#print axioms ATG.Cancellation.Multi.projective_iff_of_simple_target
#check ATG.Cancellation.grouped_iff_projective
#print ATG.Cancellation.grouped_iff_projective
#print axioms ATG.Cancellation.grouped_iff_projective
#check ATG.Cancellation.labelTensor_iff_projective
#print ATG.Cancellation.labelTensor_iff_projective
#print axioms ATG.Cancellation.labelTensor_iff_projective
#check ATG.Cancellation.TensorDegenerates
#print ATG.Cancellation.TensorDegenerates
#print axioms ATG.Cancellation.TensorDegenerates
#check ATG.Cancellation.tensorDegenerates_iff
#print ATG.Cancellation.tensorDegenerates_iff
#print axioms ATG.Cancellation.tensorDegenerates_iff
#check ATG.Cancellation.grouped_degenerates_iff
#print ATG.Cancellation.grouped_degenerates_iff
#print axioms ATG.Cancellation.grouped_degenerates_iff
#check ATG.Cancellation.labelTensor_degenerates_iff
#print ATG.Cancellation.labelTensor_degenerates_iff
#print axioms ATG.Cancellation.labelTensor_degenerates_iff
#check ATG.Cancellation.Multi.adjoint_iff
#print ATG.Cancellation.Multi.adjoint_iff
#print axioms ATG.Cancellation.Multi.adjoint_iff
#check ATG.Cancellation.Multi.triple_iff
#print ATG.Cancellation.Multi.triple_iff
#print axioms ATG.Cancellation.Multi.triple_iff
#check ATG.Cancellation.Multi.triple_cross
#print ATG.Cancellation.Multi.triple_cross
#print axioms ATG.Cancellation.Multi.triple_cross
#check ATG.Cancellation.Multi.simple_formula
#print ATG.Cancellation.Multi.simple_formula
#print axioms ATG.Cancellation.Multi.simple_formula
#check ATG.Cancellation.Multi.rank_difference
#print ATG.Cancellation.Multi.rank_difference
#print axioms ATG.Cancellation.Multi.rank_difference
#check ATG.Cancellation.Multi.simple_difference
#print ATG.Cancellation.Multi.simple_difference
#print axioms ATG.Cancellation.Multi.simple_difference
#check ATG.Cancellation.Multi.diagonal_adjoint
#print ATG.Cancellation.Multi.diagonal_adjoint
#print axioms ATG.Cancellation.Multi.diagonal_adjoint
#check ATG.Cancellation.Multi.adjointEquiv
#print ATG.Cancellation.Multi.adjointEquiv
#print axioms ATG.Cancellation.Multi.adjointEquiv
#check ATG.Cancellation.pairLegs
#print ATG.Cancellation.pairLegs
#print axioms ATG.Cancellation.pairLegs
#check ATG.Cancellation.pairLegs_pure
#print ATG.Cancellation.pairLegs_pure
#print axioms ATG.Cancellation.pairLegs_pure
#check ATG.Cancellation.dualLabel
#print ATG.Cancellation.dualLabel
#print axioms ATG.Cancellation.dualLabel
#check ATG.Cancellation.dualLabel_pure
#print ATG.Cancellation.dualLabel_pure
#print axioms ATG.Cancellation.dualLabel_pure
#check ATG.Cancellation.dualLabel_surjective
#print ATG.Cancellation.dualLabel_surjective
#print axioms ATG.Cancellation.dualLabel_surjective
#check ATG.Cancellation.dualLabelEquiv
#print ATG.Cancellation.dualLabelEquiv
#print axioms ATG.Cancellation.dualLabelEquiv
#check ATG.Cancellation.groupedTensor
#print ATG.Cancellation.groupedTensor
#print axioms ATG.Cancellation.groupedTensor
#check ATG.Cancellation.groupedTensor_pure
#print ATG.Cancellation.groupedTensor_pure
#print axioms ATG.Cancellation.groupedTensor_pure
#check ATG.Cancellation.tensorEval_diagonal
#print ATG.Cancellation.tensorEval_diagonal
#print axioms ATG.Cancellation.tensorEval_diagonal
#check ATG.Cancellation.tensorEval_grouped
#print ATG.Cancellation.tensorEval_grouped
#print axioms ATG.Cancellation.tensorEval_grouped
#check ATG.Cancellation.Multi.L
#print ATG.Cancellation.Multi.L
#print axioms ATG.Cancellation.Multi.L
#check ATG.Cancellation.Multi.M
#print ATG.Cancellation.Multi.M
#print axioms ATG.Cancellation.Multi.M
#check ATG.Cancellation.Multi.N
#print ATG.Cancellation.Multi.N
#print axioms ATG.Cancellation.Multi.N
#check ATG.Cancellation.Multi.delta
#print ATG.Cancellation.Multi.delta
#print axioms ATG.Cancellation.Multi.delta
#check ATG.Cancellation.Multi.h
#print ATG.Cancellation.Multi.h
#print axioms ATG.Cancellation.Multi.h
#check ATG.Cancellation.Multi.common
#print ATG.Cancellation.Multi.common
#print axioms ATG.Cancellation.Multi.common
#check ATG.Cancellation.Multi.z
#print ATG.Cancellation.Multi.z
#print axioms ATG.Cancellation.Multi.z
#check ATG.Cancellation.Multi.effects_eq
#print ATG.Cancellation.Multi.effects_eq
#print axioms ATG.Cancellation.Multi.effects_eq
#check ATG.Cancellation.Multi.left_ker_iff
#print ATG.Cancellation.Multi.left_ker_iff
#print axioms ATG.Cancellation.Multi.left_ker_iff
#check ATG.Cancellation.Multi.right_ker_iff
#print ATG.Cancellation.Multi.right_ker_iff
#print axioms ATG.Cancellation.Multi.right_ker_iff
#check ATG.Cancellation.Multi.output_ker_iff
#print ATG.Cancellation.Multi.output_ker_iff
#print axioms ATG.Cancellation.Multi.output_ker_iff
#check ATG.Cancellation.Multi.input_dimension
#print ATG.Cancellation.Multi.input_dimension
#print axioms ATG.Cancellation.Multi.input_dimension
#check ATG.Cancellation.Multi.input_freedom
#print ATG.Cancellation.Multi.input_freedom
#print axioms ATG.Cancellation.Multi.input_freedom
#check ATG.Cancellation.Multi.output_freedom
#print ATG.Cancellation.Multi.output_freedom
#print axioms ATG.Cancellation.Multi.output_freedom
#check ATG.Cancellation.column_eq_iff
#print ATG.Cancellation.column_eq_iff
#print axioms ATG.Cancellation.column_eq_iff
#check ATG.Cancellation.supportCount_column
#print ATG.Cancellation.supportCount_column
#print axioms ATG.Cancellation.supportCount_column
#check ATG.Cancellation.Multi.block
#print ATG.Cancellation.Multi.block
#print axioms ATG.Cancellation.Multi.block
#check ATG.Cancellation.Multi.value
#print ATG.Cancellation.Multi.value
#print axioms ATG.Cancellation.Multi.value
#check ATG.Cancellation.Multi.value_null
#print ATG.Cancellation.Multi.value_null
#print axioms ATG.Cancellation.Multi.value_null
#check ATG.Cancellation.Multi.valueKerEquiv
#print ATG.Cancellation.Multi.valueKerEquiv
#print axioms ATG.Cancellation.Multi.valueKerEquiv
#check ATG.Cancellation.Multi.value_range
#print ATG.Cancellation.Multi.value_range
#print axioms ATG.Cancellation.Multi.value_range
#check ATG.Cancellation.Multi.value_zero
#print ATG.Cancellation.Multi.value_zero
#print axioms ATG.Cancellation.Multi.value_zero
#check ATG.Cancellation.Multi.block_dimension
#print ATG.Cancellation.Multi.block_dimension
#print axioms ATG.Cancellation.Multi.block_dimension
#check ATG.Cancellation.Multi.diagonal_mem
#print ATG.Cancellation.Multi.diagonal_mem
#print axioms ATG.Cancellation.Multi.diagonal_mem
#check ATG.Cancellation.Multi.record
#print ATG.Cancellation.Multi.record
#print axioms ATG.Cancellation.Multi.record
#check ATG.Cancellation.Multi.record_surjective
#print ATG.Cancellation.Multi.record_surjective
#print axioms ATG.Cancellation.Multi.record_surjective
#check ATG.Cancellation.Multi.record_zero_iff
#print ATG.Cancellation.Multi.record_zero_iff
#print axioms ATG.Cancellation.Multi.record_zero_iff
#check ATG.Cancellation.Multi.tangent_eq
#print ATG.Cancellation.Multi.tangent_eq
#print axioms ATG.Cancellation.Multi.tangent_eq
#check ATG.Cancellation.Multi.tangent_parts
#print ATG.Cancellation.Multi.tangent_parts
#print axioms ATG.Cancellation.Multi.tangent_parts
#check ATG.Cancellation.Multi.recordEquiv
#print ATG.Cancellation.Multi.recordEquiv
#print axioms ATG.Cancellation.Multi.recordEquiv
#check ATG.Cancellation.Multi.outputCount
#print ATG.Cancellation.Multi.outputCount
#print axioms ATG.Cancellation.Multi.outputCount
#check ATG.Cancellation.Multi.product_dimension
#print ATG.Cancellation.Multi.product_dimension
#print axioms ATG.Cancellation.Multi.product_dimension
#check ATG.Cancellation.Multi.tangent_dimension
#print ATG.Cancellation.Multi.tangent_dimension
#print axioms ATG.Cancellation.Multi.tangent_dimension
#check ATG.Cancellation.Multi.triple
#print ATG.Cancellation.Multi.triple
#print axioms ATG.Cancellation.Multi.triple
#check ATG.Cancellation.Multi.triple_ker
#print ATG.Cancellation.Multi.triple_ker
#print axioms ATG.Cancellation.Multi.triple_ker
#check ATG.Cancellation.Multi.triple_apply
#print ATG.Cancellation.Multi.triple_apply
#print axioms ATG.Cancellation.Multi.triple_apply
#check ATG.Cancellation.Multi.radical_power
#print ATG.Cancellation.Multi.radical_power
#print axioms ATG.Cancellation.Multi.radical_power
#check ATG.Cancellation.Multi.left_radical
#print ATG.Cancellation.Multi.left_radical
#print axioms ATG.Cancellation.Multi.left_radical
#check ATG.Cancellation.Multi.right_radical
#print ATG.Cancellation.Multi.right_radical
#print axioms ATG.Cancellation.Multi.right_radical
#check ATG.Cancellation.Multi.delta_mixed
#print ATG.Cancellation.Multi.delta_mixed
#print axioms ATG.Cancellation.Multi.delta_mixed
#check ATG.Cancellation.Multi.project
#print ATG.Cancellation.Multi.project
#print axioms ATG.Cancellation.Multi.project
#check ATG.Cancellation.Multi.projected_input
#print ATG.Cancellation.Multi.projected_input
#print axioms ATG.Cancellation.Multi.projected_input
#check ATG.Cancellation.Multi.projected_common
#print ATG.Cancellation.Multi.projected_common
#print axioms ATG.Cancellation.Multi.projected_common
#check ATG.Cancellation.Multi.tripleRecord
#print ATG.Cancellation.Multi.tripleRecord
#print axioms ATG.Cancellation.Multi.tripleRecord
#check ATG.Cancellation.Multi.triple_zero_iff
#print ATG.Cancellation.Multi.triple_zero_iff
#print axioms ATG.Cancellation.Multi.triple_zero_iff
#check ATG.Cancellation.Multi.triple_surjective
#print ATG.Cancellation.Multi.triple_surjective
#print axioms ATG.Cancellation.Multi.triple_surjective
#check ATG.Cancellation.Multi.tripleEquiv
#print ATG.Cancellation.Multi.tripleEquiv
#print axioms ATG.Cancellation.Multi.tripleEquiv
#check ATG.Cancellation.Multi.triple_dimension
#print ATG.Cancellation.Multi.triple_dimension
#print axioms ATG.Cancellation.Multi.triple_dimension
#check ATG.Cancellation.Multi.transport
#print ATG.Cancellation.Multi.transport
#print axioms ATG.Cancellation.Multi.transport
#check ATG.Cancellation.Multi.diff_rank
#print ATG.Cancellation.Multi.diff_rank
#print axioms ATG.Cancellation.Multi.diff_rank
#check ATG.Cancellation.Multi.triple_rank
#print ATG.Cancellation.Multi.triple_rank
#print axioms ATG.Cancellation.Multi.triple_rank
#check ATG.Cancellation.Multi.diff_le
#print ATG.Cancellation.Multi.diff_le
#print axioms ATG.Cancellation.Multi.diff_le
#check ATG.Cancellation.Multi.triple_le
#print ATG.Cancellation.Multi.triple_le
#print axioms ATG.Cancellation.Multi.triple_le
#check ATG.Cancellation.Multi.three_le
#print ATG.Cancellation.Multi.three_le
#print axioms ATG.Cancellation.Multi.three_le
#check ATG.Cancellation.Multi.three_eq
#print ATG.Cancellation.Multi.three_eq
#print axioms ATG.Cancellation.Multi.three_eq
#check ATG.Cancellation.Multi.pairs
#print ATG.Cancellation.Multi.pairs
#print axioms ATG.Cancellation.Multi.pairs
#check ATG.Cancellation.Multi.diag_subset
#print ATG.Cancellation.Multi.diag_subset
#print axioms ATG.Cancellation.Multi.diag_subset
#check ATG.Cancellation.Multi.count_ge
#print ATG.Cancellation.Multi.count_ge
#print axioms ATG.Cancellation.Multi.count_ge
#check ATG.Cancellation.Multi.simple_iff
#print ATG.Cancellation.Multi.simple_iff
#print axioms ATG.Cancellation.Multi.simple_iff
#check ATG.Cancellation.Multi.pair_iff
#print ATG.Cancellation.Multi.pair_iff
#print axioms ATG.Cancellation.Multi.pair_iff
#check ATG.Cancellation.Multi.direction_count
#print ATG.Cancellation.Multi.direction_count
#print axioms ATG.Cancellation.Multi.direction_count
#check ATG.Cancellation.Multi.count_eq_sum
#print ATG.Cancellation.Multi.count_eq_sum
#print axioms ATG.Cancellation.Multi.count_eq_sum
#check ATG.Cancellation.Multi.coeff_pos
#print ATG.Cancellation.Multi.coeff_pos
#print axioms ATG.Cancellation.Multi.coeff_pos
#check ATG.Cancellation.Multi.count_le
#print ATG.Cancellation.Multi.count_le
#print axioms ATG.Cancellation.Multi.count_le
#check ATG.Cancellation.Multi.source_simple
#print ATG.Cancellation.Multi.source_simple
#print axioms ATG.Cancellation.Multi.source_simple
#check ATG.Cancellation.Multi.components_le
#print ATG.Cancellation.Multi.components_le
#print axioms ATG.Cancellation.Multi.components_le
#check ATG.Cancellation.Multi.balance
#print ATG.Cancellation.Multi.balance
#print axioms ATG.Cancellation.Multi.balance
#check ATG.Cancellation.Multi.drop
#print ATG.Cancellation.Multi.drop
#print axioms ATG.Cancellation.Multi.drop
#check ATG.Cancellation.Multi.local_of_counts
#print ATG.Cancellation.Multi.local_of_counts
#print axioms ATG.Cancellation.Multi.local_of_counts
#check ATG.Cancellation.Multi.proper
#print ATG.Cancellation.Multi.proper
#print axioms ATG.Cancellation.Multi.proper
#check ATG.Cancellation.Multi.target_simple_local
#print ATG.Cancellation.Multi.target_simple_local
#print axioms ATG.Cancellation.Multi.target_simple_local
#check ATG.Cancellation.Multi.simple_spanning
#print ATG.Cancellation.Multi.simple_spanning
#print axioms ATG.Cancellation.Multi.simple_spanning
#check ATG.Cancellation.probe_iff_mem
#print ATG.Cancellation.probe_iff_mem
#print axioms ATG.Cancellation.probe_iff_mem
#check ATG.Cancellation.coordinate_zeros
#print ATG.Cancellation.coordinate_zeros
#print axioms ATG.Cancellation.coordinate_zeros
#check ATG.Cancellation.supportCount_pos_of_ne_bot
#print ATG.Cancellation.supportCount_pos_of_ne_bot
#print axioms ATG.Cancellation.supportCount_pos_of_ne_bot
#check ATG.Cancellation.scaled_adjoint
#print ATG.Cancellation.scaled_adjoint
#print axioms ATG.Cancellation.scaled_adjoint
#check ATG.Cancellation.disjoint_directions
#print ATG.Cancellation.disjoint_directions
#print axioms ATG.Cancellation.disjoint_directions
#check ATG.Cancellation.minSupport_inf_lt
#print ATG.Cancellation.minSupport_inf_lt
#print axioms ATG.Cancellation.minSupport_inf_lt
#check ATG.Cancellation.third_comp_minSupport_eq_bot
#print ATG.Cancellation.third_comp_minSupport_eq_bot
#print axioms ATG.Cancellation.third_comp_minSupport_eq_bot
#check ATG.Cancellation.independent_representatives
#print ATG.Cancellation.independent_representatives
#print axioms ATG.Cancellation.independent_representatives
#check ATG.Cancellation.minSupport_rank_mixed
#print ATG.Cancellation.minSupport_rank_mixed
#print axioms ATG.Cancellation.minSupport_rank_mixed
#check ATG.Cancellation.minimum_summand
#print ATG.Cancellation.minimum_summand
#print axioms ATG.Cancellation.minimum_summand
#check ATG.Cancellation.off_diagonal_equation
#print ATG.Cancellation.off_diagonal_equation
#print axioms ATG.Cancellation.off_diagonal_equation
#check ATG.Cancellation.projective_empty
#print ATG.Cancellation.projective_empty
#print axioms ATG.Cancellation.projective_empty
#check ATG.Cancellation.ThreeTensor
#print ATG.Cancellation.ThreeTensor
#print axioms ATG.Cancellation.ThreeTensor
#check ATG.Cancellation.tensorEval
#print ATG.Cancellation.tensorEval
#print axioms ATG.Cancellation.tensorEval
#check ATG.Cancellation.tensorEval_pure
#print ATG.Cancellation.tensorEval_pure
#print axioms ATG.Cancellation.tensorEval_pure
#check ATG.Cancellation.labelTensor
#print ATG.Cancellation.labelTensor
#print axioms ATG.Cancellation.labelTensor
#check ATG.Cancellation.tensorEval_label
#print ATG.Cancellation.tensorEval_label
#print axioms ATG.Cancellation.tensorEval_label
#check ATG.Cancellation.tensorImage
#print ATG.Cancellation.tensorImage
#print axioms ATG.Cancellation.tensorImage
#check ATG.Cancellation.tensorEval_image
#print ATG.Cancellation.tensorEval_image
#print axioms ATG.Cancellation.tensorEval_image
#check ATG.Cancellation.exists_transpose
#print ATG.Cancellation.exists_transpose
#print axioms ATG.Cancellation.exists_transpose
#check ATG.Cancellation.exists_transpose_equiv
#print ATG.Cancellation.exists_transpose_equiv
#print axioms ATG.Cancellation.exists_transpose_equiv
#check ATG.Cancellation.tensorEval_surjective
#print ATG.Cancellation.tensorEval_surjective
#print axioms ATG.Cancellation.tensorEval_surjective
#check ATG.Cancellation.tensorEval_bijective
#print ATG.Cancellation.tensorEval_bijective
#print axioms ATG.Cancellation.tensorEval_bijective
#check ATG.Cancellation.tensorBilinear
#print ATG.Cancellation.tensorBilinear
#print axioms ATG.Cancellation.tensorBilinear
#check ATG.Cancellation.tensorEval_ne_zero
#print ATG.Cancellation.tensorEval_ne_zero
#print axioms ATG.Cancellation.tensorEval_ne_zero
#check ATG.Cancellation.TensorLocalEquiv
#print ATG.Cancellation.TensorLocalEquiv
#print axioms ATG.Cancellation.TensorLocalEquiv
#check ATG.Cancellation.tensorLocalEquiv_iff
#print ATG.Cancellation.tensorLocalEquiv_iff
#print axioms ATG.Cancellation.tensorLocalEquiv_iff
#check ATG.Cancellation.column_map_le
#print ATG.Cancellation.column_map_le
#print axioms ATG.Cancellation.column_map_le
#check ATG.Cancellation.slice_column
#print ATG.Cancellation.slice_column
#print axioms ATG.Cancellation.slice_column
#check ATG.Cancellation.supportCount_label
#print ATG.Cancellation.supportCount_label
#print axioms ATG.Cancellation.supportCount_label
#check ATG.Cancellation.supportCount_fiber
#print ATG.Cancellation.supportCount_fiber
#print axioms ATG.Cancellation.supportCount_fiber
#check ATG.Cancellation.leftOn
#print ATG.Cancellation.leftOn
#print axioms ATG.Cancellation.leftOn
#check ATG.Cancellation.supportCount
#print ATG.Cancellation.supportCount
#print axioms ATG.Cancellation.supportCount
#check ATG.Cancellation.leftOn_transport
#print ATG.Cancellation.leftOn_transport
#print axioms ATG.Cancellation.leftOn_transport
#check ATG.Cancellation.supportCount_transport
#print ATG.Cancellation.supportCount_transport
#print axioms ATG.Cancellation.supportCount_transport
#check ATG.Cancellation.supportCount_add
#print ATG.Cancellation.supportCount_add
#print axioms ATG.Cancellation.supportCount_add
#check ATG.Cancellation.supportCount_pos
#print ATG.Cancellation.supportCount_pos
#print axioms ATG.Cancellation.supportCount_pos
#check ATG.Cancellation.leftOn_mixed
#print ATG.Cancellation.leftOn_mixed
#print axioms ATG.Cancellation.leftOn_mixed
#check ATG.Cancellation.leftOn_finrank
#print ATG.Cancellation.leftOn_finrank
#print axioms ATG.Cancellation.leftOn_finrank
#check ATG.Cancellation.supportCount_mixed
#print ATG.Cancellation.supportCount_mixed
#print axioms ATG.Cancellation.supportCount_mixed
#check ATG.Cancellation.Reaches
#print ATG.Cancellation.Reaches
#print axioms ATG.Cancellation.Reaches
#check ATG.Cancellation.Probe
#print ATG.Cancellation.Probe
#print axioms ATG.Cancellation.Probe
#check ATG.Cancellation.contractRight
#print ATG.Cancellation.contractRight
#print axioms ATG.Cancellation.contractRight
#check ATG.Cancellation.contractRight_tmul
#print ATG.Cancellation.contractRight_tmul
#print axioms ATG.Cancellation.contractRight_tmul
#check ATG.Cancellation.pure_ne_zero
#print ATG.Cancellation.pure_ne_zero
#print axioms ATG.Cancellation.pure_ne_zero
#check ATG.Cancellation.probe_reaches
#print ATG.Cancellation.probe_reaches
#print axioms ATG.Cancellation.probe_reaches
#check ATG.Cancellation.probe_post
#print ATG.Cancellation.probe_post
#print axioms ATG.Cancellation.probe_post
#check ATG.Cancellation.probe_map
#print ATG.Cancellation.probe_map
#print axioms ATG.Cancellation.probe_map
#check ATG.Cancellation.probe_transfer
#print ATG.Cancellation.probe_transfer
#print axioms ATG.Cancellation.probe_transfer
#check ATG.Cancellation.weight
#print ATG.Cancellation.weight
#print axioms ATG.Cancellation.weight
#check ATG.Cancellation.weight_self
#print ATG.Cancellation.weight_self
#print axioms ATG.Cancellation.weight_self
#check ATG.Cancellation.weight_reaches
#print ATG.Cancellation.weight_reaches
#print axioms ATG.Cancellation.weight_reaches
#check ATG.Cancellation.weight_mono
#print ATG.Cancellation.weight_mono
#print axioms ATG.Cancellation.weight_mono
#check ATG.Cancellation.invariant_totals
#print ATG.Cancellation.invariant_totals
#print axioms ATG.Cancellation.invariant_totals
#check ATG.Cancellation.match_of_factors
#print ATG.Cancellation.match_of_factors
#print axioms ATG.Cancellation.match_of_factors
#check ATG.Cancellation.product_iff
#print ATG.Cancellation.product_iff
#print axioms ATG.Cancellation.product_iff
#check ATG.Cancellation.words_reindex_simple
#print ATG.Cancellation.words_reindex_simple
#print axioms ATG.Cancellation.words_reindex_simple
#check ATG.Cancellation.words_reindex_span
#print ATG.Cancellation.words_reindex_span
#print axioms ATG.Cancellation.words_reindex_span
#check ATG.Cancellation.product_local_iff
#print ATG.Cancellation.product_local_iff
#print axioms ATG.Cancellation.product_local_iff
#check ATG.Cancellation.product_degeneration_iff
#print ATG.Cancellation.product_degeneration_iff
#print axioms ATG.Cancellation.product_degeneration_iff
#check ATG.Cancellation.CollinearWords
#print ATG.Cancellation.CollinearWords
#print axioms ATG.Cancellation.CollinearWords
#check ATG.Cancellation.MaximalWordLine
#print ATG.Cancellation.MaximalWordLine
#print axioms ATG.Cancellation.MaximalWordLine
#check ATG.Cancellation.WordLineType
#print ATG.Cancellation.WordLineType
#print axioms ATG.Cancellation.WordLineType
#check ATG.Cancellation.axisEquiv
#print ATG.Cancellation.axisEquiv
#print axioms ATG.Cancellation.axisEquiv
#check ATG.Cancellation.axis_collinear
#print ATG.Cancellation.axis_collinear
#print axioms ATG.Cancellation.axis_collinear
#check ATG.Cancellation.maximal_word_line_iff
#print ATG.Cancellation.maximal_word_line_iff
#print axioms ATG.Cancellation.maximal_word_line_iff
#check ATG.Cancellation.axis_type_iff
#print ATG.Cancellation.axis_type_iff
#print axioms ATG.Cancellation.axis_type_iff
#check ATG.Cancellation.typed_lines
#print ATG.Cancellation.typed_lines
#print axioms ATG.Cancellation.typed_lines
#check ATG.Cancellation.product_bare_iff
#print ATG.Cancellation.product_bare_iff
#print axioms ATG.Cancellation.product_bare_iff
#check ATG.Cancellation.Reaches.precomp
#print ATG.Cancellation.Reaches.precomp
#print axioms ATG.Cancellation.Reaches.precomp
#check ATG.Cancellation.Reaches.of_equiv
#print ATG.Cancellation.Reaches.of_equiv
#print axioms ATG.Cancellation.Reaches.of_equiv
#check ATG.Cancellation.weight_pos_iff
#print ATG.Cancellation.weight_pos_iff
#print axioms ATG.Cancellation.weight_pos_iff
#check ATG.Cancellation.profile_le_iff
#print ATG.Cancellation.profile_le_iff
#print axioms ATG.Cancellation.profile_le_iff
#check ATG.Cancellation.profile_eq_iff
#print ATG.Cancellation.profile_eq_iff
#print axioms ATG.Cancellation.profile_eq_iff
#check ATG.Cancellation.recover
#print ATG.Cancellation.recover
#print axioms ATG.Cancellation.recover
#check ATG.Cancellation.column_finrank
#print ATG.Cancellation.column_finrank
#print axioms ATG.Cancellation.column_finrank
#check ATG.Cancellation.minSupport_map
#print ATG.Cancellation.minSupport_map
#print axioms ATG.Cancellation.minSupport_map
#check ATG.Cancellation.minSupport_map_iff
#print ATG.Cancellation.minSupport_map_iff
#print axioms ATG.Cancellation.minSupport_map_iff
#check ATG.Cancellation.minSupport_mixed
#print ATG.Cancellation.minSupport_mixed
#print axioms ATG.Cancellation.minSupport_mixed
#check ATG.Cancellation.minimum_transport
#print ATG.Cancellation.minimum_transport
#print axioms ATG.Cancellation.minimum_transport
#check ATG.Cancellation.profile_counts
#print ATG.Cancellation.profile_counts
#print axioms ATG.Cancellation.profile_counts
#check ATG.Cancellation.letter_test
#print ATG.Cancellation.letter_test
#print axioms ATG.Cancellation.letter_test
#check ATG.Cancellation.word_test
#print ATG.Cancellation.word_test
#print axioms ATG.Cancellation.word_test
#check ATG.Cancellation.words_simple
#print ATG.Cancellation.words_simple
#print axioms ATG.Cancellation.words_simple
#check ATG.Cancellation.one_difference
#print ATG.Cancellation.one_difference
#print axioms ATG.Cancellation.one_difference
#check ATG.Cancellation.insertDigit_injective
#print ATG.Cancellation.insertDigit_injective
#print axioms ATG.Cancellation.insertDigit_injective
#check ATG.Cancellation.word_eigenvalue
#print ATG.Cancellation.word_eigenvalue
#print axioms ATG.Cancellation.word_eigenvalue
#check ATG.Cancellation.word_update_equal
#print ATG.Cancellation.word_update_equal
#print axioms ATG.Cancellation.word_update_equal
#check ATG.Cancellation.word_constant
#print ATG.Cancellation.word_constant
#print axioms ATG.Cancellation.word_constant
#check ATG.Cancellation.words_connected_reindex
#print ATG.Cancellation.words_connected_reindex
#print axioms ATG.Cancellation.words_connected_reindex
#check ATG.Cancellation.words_connected
#print ATG.Cancellation.words_connected
#print axioms ATG.Cancellation.words_connected
