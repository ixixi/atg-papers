module

import all TrianglePrices.Gate
import all TrianglePrices.Extract
import all TrianglePrices.Bounds
import all TrianglePrices.Uncross
import all TrianglePrices.Strip
import all ATG.A.Planar.Realize
import all ATG.A.Planar.Placement
import all ATG.A.Planar.Dimensions
import all ATG.A.Planar.Width
import all ATG.A.Planar.Direct
import all ATG.A.Planar.Family
import all ATG.A.Planar.Raw
import all ATG.A.Planar.Compatible
import all ATG.A.Planar.CompatPrice
import all ATG.A.Planar.Orientation
import all ATG.A.Planar.Uniform
import all ATG.A.Planar.Consequences
import all ATG.A.Planar.Individual

#check TrianglePrices.Bit
#print TrianglePrices.Bit
#print axioms TrianglePrices.Bit

#check TrianglePrices.three
#print TrianglePrices.three
#print axioms TrianglePrices.three

#check TrianglePrices.four
#print TrianglePrices.four
#print axioms TrianglePrices.four

#check TrianglePrices.basis3
#print TrianglePrices.basis3
#print axioms TrianglePrices.basis3

#check TrianglePrices.excite
#print TrianglePrices.excite
#print axioms TrianglePrices.excite

#check TrianglePrices.leftSide
#print TrianglePrices.leftSide
#print axioms TrianglePrices.leftSide

#check TrianglePrices.rightSide
#print TrianglePrices.rightSide
#print axioms TrianglePrices.rightSide

#check TrianglePrices.outer
#print TrianglePrices.outer
#print axioms TrianglePrices.outer

#check TrianglePrices.double
#print TrianglePrices.double
#print axioms TrianglePrices.double

#check TrianglePrices.pairTerm
#print TrianglePrices.pairTerm
#print axioms TrianglePrices.pairTerm

#check TrianglePrices.pair_coeff
#print TrianglePrices.pair_coeff
#print axioms TrianglePrices.pair_coeff

#check TrianglePrices.hit
#print TrianglePrices.hit
#print axioms TrianglePrices.hit

#check TrianglePrices.leading
#print TrianglePrices.leading
#print axioms TrianglePrices.leading

#check TrianglePrices.errorTerm
#print TrianglePrices.errorTerm
#print axioms TrianglePrices.errorTerm

#check TrianglePrices.target
#print TrianglePrices.target
#print axioms TrianglePrices.target

#check TrianglePrices.family
#print TrianglePrices.family
#print axioms TrianglePrices.family

#check TrianglePrices.sideMap
#print TrianglePrices.sideMap
#print axioms TrianglePrices.sideMap

#check TrianglePrices.fstMap
#print TrianglePrices.fstMap
#print axioms TrianglePrices.fstMap

#check TrianglePrices.sndMap
#print TrianglePrices.sndMap
#print axioms TrianglePrices.sndMap

#check TrianglePrices.gate
#print TrianglePrices.gate
#print axioms TrianglePrices.gate

#check TrianglePrices.gate_eval
#print TrianglePrices.gate_eval
#print axioms TrianglePrices.gate_eval

#check TrianglePrices.gate_closure
#print TrianglePrices.gate_closure
#print axioms TrianglePrices.gate_closure

#check TrianglePrices.choose_rows
#print TrianglePrices.choose_rows
#print axioms TrianglePrices.choose_rows

#check TrianglePrices.excite_formula
#print TrianglePrices.excite_formula
#print axioms TrianglePrices.excite_formula

#check TrianglePrices.leading_zero
#print TrianglePrices.leading_zero
#print axioms TrianglePrices.leading_zero

#check TrianglePrices.same_bit
#print TrianglePrices.same_bit
#print axioms TrianglePrices.same_bit

#check TrianglePrices.signAt
#print TrianglePrices.signAt
#print axioms TrianglePrices.signAt

#check TrianglePrices.sign_correction
#print TrianglePrices.sign_correction
#print axioms TrianglePrices.sign_correction

#check TrianglePrices.copied
#print TrianglePrices.copied
#print axioms TrianglePrices.copied

#check TrianglePrices.tripleBit
#print TrianglePrices.tripleBit
#print axioms TrianglePrices.tripleBit

#check TrianglePrices.recorded
#print TrianglePrices.recorded
#print axioms TrianglePrices.recorded

#check TrianglePrices.readRows
#print TrianglePrices.readRows
#print axioms TrianglePrices.readRows

#check TrianglePrices.correctRows
#print TrianglePrices.correctRows
#print axioms TrianglePrices.correctRows

#check TrianglePrices.bit_formula
#print TrianglePrices.bit_formula
#print axioms TrianglePrices.bit_formula

#check TrianglePrices.record_restricts
#print TrianglePrices.record_restricts
#print axioms TrianglePrices.record_restricts

#check TrianglePrices.excite_ne_zero
#print TrianglePrices.excite_ne_zero
#print axioms TrianglePrices.excite_ne_zero

#check TrianglePrices.tripleBit_ne_zero
#print TrianglePrices.tripleBit_ne_zero
#print axioms TrianglePrices.tripleBit_ne_zero

#check TrianglePrices.common_price
#print TrianglePrices.common_price
#print axioms TrianglePrices.common_price

#check TrianglePrices.price_le
#print TrianglePrices.price_le
#print axioms TrianglePrices.price_le

#check TrianglePrices.price_le_closure
#print TrianglePrices.price_le_closure
#print axioms TrianglePrices.price_le_closure

#check TrianglePrices.price_product
#print TrianglePrices.price_product
#print axioms TrianglePrices.price_product

#check TrianglePrices.pairWire
#print TrianglePrices.pairWire
#print axioms TrianglePrices.pairWire

#check TrianglePrices.wire_restricts
#print TrianglePrices.wire_restricts
#print axioms TrianglePrices.wire_restricts

#check TrianglePrices.charge
#print TrianglePrices.charge
#print axioms TrianglePrices.charge

#check TrianglePrices.charge_lower
#print TrianglePrices.charge_lower
#print axioms TrianglePrices.charge_lower

#check TrianglePrices.borderMap
#print TrianglePrices.borderMap
#print axioms TrianglePrices.borderMap

#check TrianglePrices.borderPoly
#print TrianglePrices.borderPoly
#print axioms TrianglePrices.borderPoly

#check TrianglePrices.excite_closure
#print TrianglePrices.excite_closure
#print axioms TrianglePrices.excite_closure

#check TrianglePrices.charge_upper
#print TrianglePrices.charge_upper
#print axioms TrianglePrices.charge_upper

#check TrianglePrices.charge_uncross_raw
#print TrianglePrices.charge_uncross_raw
#print axioms TrianglePrices.charge_uncross_raw

#check TrianglePrices.charge_uncross
#print TrianglePrices.charge_uncross
#print axioms TrianglePrices.charge_uncross

#check TrianglePrices.charge_translate
#print TrianglePrices.charge_translate
#print axioms TrianglePrices.charge_translate

#check TrianglePrices.charge_strip
#print TrianglePrices.charge_strip
#print axioms TrianglePrices.charge_strip

#check TrianglePrices.charge_eq
#print TrianglePrices.charge_eq
#print axioms TrianglePrices.charge_eq

#check TrianglePrices.diagonal_price
#print TrianglePrices.diagonal_price
#print axioms TrianglePrices.diagonal_price

#check ATG.A.Network.Presents
#print ATG.A.Network.Presents
#print axioms ATG.A.Network.Presents

#check ATG.A.Network.asRaw
#print ATG.A.Network.asRaw
#print axioms ATG.A.Network.asRaw

#check ATG.A.Network.asRaw_presents
#print ATG.A.Network.asRaw_presents
#print axioms ATG.A.Network.asRaw_presents

#check ATG.A.Network.groupCode
#print ATG.A.Network.groupCode
#print axioms ATG.A.Network.groupCode

#check ATG.A.Network.Presents.group
#print ATG.A.Network.Presents.group
#print axioms ATG.A.Network.Presents.group

#check ATG.A.Network.Presents.product
#print ATG.A.Network.Presents.product
#print axioms ATG.A.Network.Presents.product

#check ATG.A.Network.descends
#print ATG.A.Network.descends
#print axioms ATG.A.Network.descends

#check ATG.A.Network.site_factor
#print ATG.A.Network.site_factor
#print axioms ATG.A.Network.site_factor

#check ATG.A.Network.grouped_restriction
#print ATG.A.Network.grouped_restriction
#print axioms ATG.A.Network.grouped_restriction

#check ATG.A.Network.rawVal
#print ATG.A.Network.rawVal
#print axioms ATG.A.Network.rawVal

#check ATG.A.Network.rawVal_group
#print ATG.A.Network.rawVal_group
#print axioms ATG.A.Network.rawVal_group

#check ATG.A.Network.PointSpectrum
#print ATG.A.Network.PointSpectrum
#print axioms ATG.A.Network.PointSpectrum

#check ATG.A.Network.rawVal_spectrum
#print ATG.A.Network.rawVal_spectrum
#print axioms ATG.A.Network.rawVal_spectrum

#check ATG.A.Network.rawVal_mul
#print ATG.A.Network.rawVal_mul
#print axioms ATG.A.Network.rawVal_mul

#check ATG.A.Network.rawVal_mono
#print ATG.A.Network.rawVal_mono
#print axioms ATG.A.Network.rawVal_mono

#check ATG.A.Network.common_support
#print ATG.A.Network.common_support
#print axioms ATG.A.Network.common_support

#check ATG.A.Network.presents_mono
#print ATG.A.Network.presents_mono
#print axioms ATG.A.Network.presents_mono

#check ATG.A.Network.ofPrice
#print ATG.A.Network.ofPrice
#print axioms ATG.A.Network.ofPrice

#check ATG.A.Network.ofPrice_mono
#print ATG.A.Network.ofPrice_mono
#print axioms ATG.A.Network.ofPrice_mono

#check ATG.A.Network.ofPrice_eq
#print ATG.A.Network.ofPrice_eq
#print axioms ATG.A.Network.ofPrice_eq

#check ATG.A.Network.ofPrice_mul
#print ATG.A.Network.ofPrice_mul
#print axioms ATG.A.Network.ofPrice_mul

#check ATG.A.Network.Presents.power
#print ATG.A.Network.Presents.power
#print axioms ATG.A.Network.Presents.power

#check ATG.A.Network.rawVal_pow
#print ATG.A.Network.rawVal_pow
#print axioms ATG.A.Network.rawVal_pow

#check ATG.A.Network.ofPrice_pow
#print ATG.A.Network.ofPrice_pow
#print axioms ATG.A.Network.ofPrice_pow

#check ATG.A.Network.rawVal_diagonal
#print ATG.A.Network.rawVal_diagonal
#print axioms ATG.A.Network.rawVal_diagonal

#check ATG.A.Network.wire_present
#print ATG.A.Network.wire_present
#print axioms ATG.A.Network.wire_present

#check ATG.A.Network.diag_present
#print ATG.A.Network.diag_present
#print axioms ATG.A.Network.diag_present

#check ATG.A.Network.fromPlaces
#print ATG.A.Network.fromPlaces
#print axioms ATG.A.Network.fromPlaces

#check ATG.A.Network.Plane
#print ATG.A.Network.Plane
#print axioms ATG.A.Network.Plane

#check ATG.A.Network.xy
#print ATG.A.Network.xy
#print axioms ATG.A.Network.xy

#check ATG.A.Network.xy_dist
#print ATG.A.Network.xy_dist
#print axioms ATG.A.Network.xy_dist

#check ATG.A.Network.planeValue
#print ATG.A.Network.planeValue
#print axioms ATG.A.Network.planeValue

#check ATG.A.Network.triple_price
#print ATG.A.Network.triple_price
#print axioms ATG.A.Network.triple_price

#check ATG.A.Network.triple_set
#print ATG.A.Network.triple_set
#print axioms ATG.A.Network.triple_set

#check ATG.A.Network.split_top
#print ATG.A.Network.split_top
#print axioms ATG.A.Network.split_top

#check ATG.A.Network.split_bottom
#print ATG.A.Network.split_bottom
#print axioms ATG.A.Network.split_bottom

#check ATG.A.Network.horizontal
#print ATG.A.Network.horizontal
#print axioms ATG.A.Network.horizontal

#check ATG.A.Network.remote
#print ATG.A.Network.remote
#print axioms ATG.A.Network.remote

#check ATG.A.Network.rect_set
#print ATG.A.Network.rect_set
#print axioms ATG.A.Network.rect_set

#check ATG.A.Network.triSites
#print ATG.A.Network.triSites
#print axioms ATG.A.Network.triSites

#check ATG.A.Network.rectSites
#print ATG.A.Network.rectSites
#print axioms ATG.A.Network.rectSites

#check ATG.A.Network.tri_price
#print ATG.A.Network.tri_price
#print axioms ATG.A.Network.tri_price

#check ATG.A.Network.rect_price
#print ATG.A.Network.rect_price
#print axioms ATG.A.Network.rect_price

#check ATG.A.Network.tri_distinct
#print ATG.A.Network.tri_distinct
#print axioms ATG.A.Network.tri_distinct

#check ATG.A.Network.rect_distinct
#print ATG.A.Network.rect_distinct
#print axioms ATG.A.Network.rect_distinct

#check ATG.A.Network.triRaw
#print ATG.A.Network.triRaw
#print axioms ATG.A.Network.triRaw

#check ATG.A.Network.rectRaw
#print ATG.A.Network.rectRaw
#print axioms ATG.A.Network.rectRaw

#check ATG.A.Network.presents_tri
#print ATG.A.Network.presents_tri
#print axioms ATG.A.Network.presents_tri

#check ATG.A.Network.presents_rect
#print ATG.A.Network.presents_rect
#print axioms ATG.A.Network.presents_rect

#check ATG.A.Network.add_tri
#print ATG.A.Network.add_tri
#print axioms ATG.A.Network.add_tri

#check ATG.A.Network.add_rect
#print ATG.A.Network.add_rect
#print axioms ATG.A.Network.add_rect

#check ATG.A.Network.normalized_add
#print ATG.A.Network.normalized_add
#print axioms ATG.A.Network.normalized_add

#check ATG.A.Network.triangle_additive
#print ATG.A.Network.triangle_additive
#print axioms ATG.A.Network.triangle_additive

#check ATG.A.Network.plane_spectral
#print ATG.A.Network.plane_spectral
#print axioms ATG.A.Network.plane_spectral

#check ATG.A.Network.plane_ordinary
#print ATG.A.Network.plane_ordinary
#print axioms ATG.A.Network.plane_ordinary

#check ATG.A.Network.System
#print ATG.A.Network.System
#print axioms ATG.A.Network.System

#check ATG.A.Network.onTriangle
#print ATG.A.Network.onTriangle
#print axioms ATG.A.Network.onTriangle

#check ATG.A.Network.family
#print ATG.A.Network.family
#print axioms ATG.A.Network.family

#check ATG.A.Network.member_ordinary
#print ATG.A.Network.member_ordinary
#print axioms ATG.A.Network.member_ordinary

#check ATG.A.Network.family_nonempty
#print ATG.A.Network.family_nonempty
#print axioms ATG.A.Network.family_nonempty

#check ATG.A.Network.Gap
#print ATG.A.Network.Gap
#print axioms ATG.A.Network.Gap

#check ATG.A.Network.placement_gap
#print ATG.A.Network.placement_gap
#print axioms ATG.A.Network.placement_gap

#check ATG.A.Network.triangle_bits
#print ATG.A.Network.triangle_bits
#print axioms ATG.A.Network.triangle_bits

#check ATG.A.Network.singleton_excluded
#print ATG.A.Network.singleton_excluded
#print axioms ATG.A.Network.singleton_excluded

#check ATG.A.Network.plane_cut
#print ATG.A.Network.plane_cut
#print axioms ATG.A.Network.plane_cut

#check ATG.A.Network.planePrices
#print ATG.A.Network.planePrices
#print axioms ATG.A.Network.planePrices

#check ATG.A.Network.prices_eq
#print ATG.A.Network.prices_eq
#print axioms ATG.A.Network.prices_eq

#check ATG.A.Network.BandAt
#print ATG.A.Network.BandAt
#print axioms ATG.A.Network.BandAt

#check ATG.A.Network.uniform_pencil
#print ATG.A.Network.uniform_pencil
#print axioms ATG.A.Network.uniform_pencil

#check ATG.A.Network.Compatible
#print ATG.A.Network.Compatible
#print axioms ATG.A.Network.Compatible

#check ATG.A.Network.compatible
#print ATG.A.Network.compatible
#print axioms ATG.A.Network.compatible

#check ATG.A.Network.containing_sites
#print ATG.A.Network.containing_sites
#print axioms ATG.A.Network.containing_sites

#check ATG.A.Network.Compatible.transport
#print ATG.A.Network.Compatible.transport
#print axioms ATG.A.Network.Compatible.transport

#check ATG.A.Network.Compatible.diameter
#print ATG.A.Network.Compatible.diameter
#print axioms ATG.A.Network.Compatible.diameter

#check ATG.A.Network.Compatible.system
#print ATG.A.Network.Compatible.system
#print axioms ATG.A.Network.Compatible.system

#check ATG.A.Network.placements
#print ATG.A.Network.placements
#print axioms ATG.A.Network.placements

#check ATG.A.Network.allPrices
#print ATG.A.Network.allPrices
#print axioms ATG.A.Network.allPrices

#check ATG.A.Network.placement_prices
#print ATG.A.Network.placement_prices
#print axioms ATG.A.Network.placement_prices

#check ATG.A.Network.BoundsAt
#print ATG.A.Network.BoundsAt
#print axioms ATG.A.Network.BoundsAt

#check ATG.A.Network.compatible_pencil
#print ATG.A.Network.compatible_pencil
#print axioms ATG.A.Network.compatible_pencil

#check ATG.A.Network.chart
#print ATG.A.Network.chart
#print axioms ATG.A.Network.chart

#check ATG.A.Network.chart_coordinates
#print ATG.A.Network.chart_coordinates
#print axioms ATG.A.Network.chart_coordinates

#check ATG.A.Network.chart_isometry
#print ATG.A.Network.chart_isometry
#print axioms ATG.A.Network.chart_isometry

#check ATG.A.Network.at_triangle
#print ATG.A.Network.at_triangle
#print axioms ATG.A.Network.at_triangle

#check ATG.A.Network.PlacedTriangle
#print ATG.A.Network.PlacedTriangle
#print axioms ATG.A.Network.PlacedTriangle

#check ATG.A.Network.PlacedTriangle.reposition
#print ATG.A.Network.PlacedTriangle.reposition
#print axioms ATG.A.Network.PlacedTriangle.reposition

#check ATG.A.Network.PlacedTriangle.read
#print ATG.A.Network.PlacedTriangle.read
#print axioms ATG.A.Network.PlacedTriangle.read

#check ATG.A.Network.PlacedTriangle.price_eq
#print ATG.A.Network.PlacedTriangle.price_eq
#print axioms ATG.A.Network.PlacedTriangle.price_eq

#check ATG.A.Network.trianglePrices
#print ATG.A.Network.trianglePrices
#print axioms ATG.A.Network.trianglePrices

#check ATG.A.Network.moved
#print ATG.A.Network.moved
#print axioms ATG.A.Network.moved

#check ATG.A.Network.triangle_prices
#print ATG.A.Network.triangle_prices
#print axioms ATG.A.Network.triangle_prices

#check ATG.A.Network.Universal
#print ATG.A.Network.Universal
#print axioms ATG.A.Network.Universal

#check ATG.A.Network.all_placements
#print ATG.A.Network.all_placements
#print axioms ATG.A.Network.all_placements

#check ATG.A.Network.uniform_triangles
#print ATG.A.Network.uniform_triangles
#print axioms ATG.A.Network.uniform_triangles

#check ATG.A.Network.linePattern_iff
#print ATG.A.Network.linePattern_iff
#print axioms ATG.A.Network.linePattern_iff

#check ATG.A.Network.standard
#print ATG.A.Network.standard
#print axioms ATG.A.Network.standard

#check ATG.A.Network.Exceeds
#print ATG.A.Network.Exceeds
#print axioms ATG.A.Network.Exceeds

#check ATG.A.Network.universal_unbounded
#print ATG.A.Network.universal_unbounded
#print axioms ATG.A.Network.universal_unbounded

#check ATG.A.Network.universal_five
#print ATG.A.Network.universal_five
#print axioms ATG.A.Network.universal_five

#check ATG.A.Network.PlacedTriangle.local_value
#print ATG.A.Network.PlacedTriangle.local_value
#print axioms ATG.A.Network.PlacedTriangle.local_value

#check ATG.A.Network.local_ceiling
#print ATG.A.Network.local_ceiling
#print axioms ATG.A.Network.local_ceiling

#check ATG.A.Network.single_prices
#print ATG.A.Network.single_prices
#print axioms ATG.A.Network.single_prices

#check ATG.A.Network.independent_prices
#print ATG.A.Network.independent_prices
#print axioms ATG.A.Network.independent_prices

#check ATG.A.Network.TwoPrices
#print ATG.A.Network.TwoPrices
#print axioms ATG.A.Network.TwoPrices

#check ATG.A.Network.Universal.individual
#print ATG.A.Network.Universal.individual
#print axioms ATG.A.Network.Universal.individual

#check ATG.A.Network.RationalPair
#print ATG.A.Network.RationalPair
#print axioms ATG.A.Network.RationalPair

#check ATG.A.Network.Universal.rational
#print ATG.A.Network.Universal.rational
#print axioms ATG.A.Network.Universal.rational

#check ATG.A.Network.Universal.neighbors
#print ATG.A.Network.Universal.neighbors
#print axioms ATG.A.Network.Universal.neighbors

#check ATG.A.Network.centered_diagonal
#print ATG.A.Network.centered_diagonal
#print axioms ATG.A.Network.centered_diagonal

