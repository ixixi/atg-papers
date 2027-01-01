module

import ATG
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
