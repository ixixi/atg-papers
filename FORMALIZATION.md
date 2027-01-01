# Formalization guide

## Cancellation. Catalyst cancellation and GHZ divisibility for projective configurations

[Preprint](papers/Cancellation/projective-cancellation.pdf) · [TeX](papers/Cancellation/projective-cancellation.tex) · [Lean sources](ATG/Cancellation/)

The grouped tensor is a bilinear map on the dual input legs. All changes may mix the coordinates within each leg. Invertible cancellation is over any field, including repeated nonzero points. Degeneration means that one sequence of single local images converges in complex coordinates. The signed rank difference uses the differential of the action at the identity. No algebraic orbit dimension theorem is needed.

The [earlier guide](https://github.com/ixixi/atg-papers/blob/fe6d751140d9595734f6191260e26f443d17ce9a/FORMALIZATION.md) concerned simple complex lists. This revision includes the incidence argument over arbitrary fields, the dimension formulas, the matched splits for diagonal catalysts and the central projection criterion. The explicit divisibility pair is chosen once for all positive diagonal sizes. The statements do not address the minimum size of an unrestricted catalyst, exact return along the approximating sequence or sums of local images.

### Main results

| Statement | Manuscript | Lean declaration |
|---|---|---|
| Regrouping and evaluation | `Cancellation/eq:mixed` | [`ATG.Cancellation.tensorEval_grouped`](ATG/Cancellation/MultiGrouped.lean) |
| Reversible maps on the grouped tensor | `Cancellation/thm:main` | [`ATG.Cancellation.grouped_iff_projective`](ATG/Cancellation/MultiCoordinates.lean) |
| Limits of full tensor actions | `Cancellation/sec:question` | [`ATG.Cancellation.grouped_degenerates_iff`](ATG/Cancellation/MultiCoordinates.lean) |
| Invertible cancellation with repetitions | `Cancellation/thm:main` | [`ATG.Cancellation.mixed_iff_projective_over`](ATG/Cancellation/Isomorphism.lean) |
| Bare records over any field | `Cancellation/thm:main` | [`ATG.Cancellation.labelled_iff_projective`](ATG/Cancellation/Bare.lean) |
| Equal column rank with simple target | `Cancellation/thm:main` | [`ATG.Cancellation.Multi.strict_simple_target`](ATG/Cancellation/MultiCancel.lean) |
| Fixed lists for all diagonal sizes and widths | `Cancellation/thm:divisor` | [`ATG.Cancellation.GHZ.standard_divisor`](ATG/Cancellation/GhzDivisor.lean) |
| Recovering the points without a grouping | `Cancellation/thm:rec` | [`ATG.Cancellation.recover`](ATG/Cancellation/Recovery.lean) |
| Differential kernel with repetitions | `Cancellation/prop:dimensions` | [`ATG.Cancellation.Multi.tangent_dimension`](ATG/Cancellation/MultiStrata.lean) |
| Loss of differential rank at equal column rank | `Cancellation/cor:strata` | [`ATG.Cancellation.Multi.drop`](ATG/Cancellation/MultiStrata.lean) |
| Recovery of the digits in a product | `Cancellation/cor:prod` | [`ATG.Cancellation.product_degeneration_iff`](ATG/Cancellation/ProductDegeneration.lean) |
| Single matching for a limit of columns | `Cancellation/lem:determinant` | [`ATG.Cancellation.labelled_degenerates_iff`](ATG/Cancellation/GhzDet.lean) |
| Integral matching of circuit lengths | `Cancellation/prop:split` | [`ATG.Cancellation.GHZ.ghz_split_iff`](ATG/Cancellation/GhzDivisor.lean) |
| Thirty labels in dimension 24 | `Cancellation/ex:thirty` | [`ATG.Cancellation.GHZ.thirty`](ATG/Cancellation/GhzThirty.lean) |
| Concise catalysts with only trivial central projections | `Cancellation/thm:central` | [`ATG.Cancellation.mixed_iff_labelled_of_central`](ATG/Cancellation/GhzBoundary.lean) |

### Proofs in manuscript order

Each row lists the relevant module names. The sections below give their full declaration names. The [audit file](checks/Verify.lean) imports each defining module with proof bodies and requests the type, body and transitive axioms of every listed declaration. The project build and this audit use the same library version. Bibliographic comparisons describe cited results and do not supply assumptions in the proofs.

| Passage | Conditions and conclusion | Modules |
|---|---|---|
| Abstract and opening question<br>`Cancellation/thm:main`, `Cancellation/thm:divisor`, `Cancellation/ex:thirty`, `Cancellation/thm:central` | For nonzero columns and a nonzero catalyst, invertible cancellation is field independent. The complex case separates proper limits, the full diagonal divisibility test and the central projection test. | [Endpoints](ATG/Cancellation/Endpoints.lean), [MultiCancel](ATG/Cancellation/MultiCancel.lean), [GhzDivisor](ATG/Cancellation/GhzDivisor.lean), [GhzThirty](ATG/Cancellation/GhzThirty.lean), [GhzBoundary](ATG/Cancellation/GhzBoundary.lean) |
| Labelled and grouped tensors<br>`Cancellation/sec:question`, `Cancellation/eq:mixed` | Over a field, grouping the three pairs of legs of a labelled tensor and an arbitrary finite-dimensional tensor yields the displayed bilinear map. The scalar auxiliary tensor identifies bare records. Swapping equal factors mixes label and auxiliary coordinates. | [Basic](ATG/Cancellation/Basic.lean), [Mixed](ATG/Cancellation/Mixed.lean), [MultiTensor](ATG/Cancellation/MultiTensor.lean), [MultiGrouped](ATG/Cancellation/MultiGrouped.lean), [MultiCoordinates](ATG/Cancellation/MultiCoordinates.lean), [Bare](ATG/Cancellation/Bare.lean), [Endpoints](ATG/Cancellation/Endpoints.lean) |
| Actions and complex topology<br>`Cancellation/sec:question`, `Cancellation/eq:mixed`, `Cancellation/thm:main` | All three leg maps act on the full legs. The inverse input maps and unchanged output map give a constant sequence. In a finite complex coordinate model convergence on all scalar tests along one sequence gives ordinary convergence. | [MultiCoordinates](ATG/Cancellation/MultiCoordinates.lean), [MultiTensor](ATG/Cancellation/MultiTensor.lean), [DegLimit](ATG/Cancellation/DegLimit.lean), [Mixed](ATG/Cancellation/Mixed.lean), [GhzLiftDetails](ATG/Cancellation/GhzLiftDetails.lean) |
| Cancellation and converse<br>`Cancellation/thm:main` | Both reversible equivalences hold for lists with repetitions, without spanning. Column rank cannot increase in a limit. At equal rank a simple target forces simplicity of the source and either projective equivalence or strictly more components. | [Isomorphism](ATG/Cancellation/Isomorphism.lean), [Bare](ATG/Cancellation/Bare.lean), [Endpoints](ATG/Cancellation/Endpoints.lean), [DegSupport](ATG/Cancellation/DegSupport.lean), [MultiStrata](ATG/Cancellation/MultiStrata.lean), [MultiCancel](ATG/Cancellation/MultiCancel.lean) |
| Diagonal sizes and widths<br>`Cancellation/thm:divisor`, `Cancellation/ex:thirty` | One pair chosen before all sizes works at m and 2m but fails at m+1 and without a catalyst. Every matching uses the central unequal split exactly q/m times. Every positive dot-product width gives the same answer. | [GhzDivisor](ATG/Cancellation/GhzDivisor.lean), [GhzDot](ATG/Cancellation/GhzDot.lean), [GhzThirty](ATG/Cancellation/GhzThirty.lean), [GhzPacking](ATG/Cancellation/GhzPacking.lean), [GhzDetails](ATG/Cancellation/GhzDetails.lean), [GhzRepeat](ATG/Cancellation/GhzRepeat.lean), [GhzNecessity](ATG/Cancellation/GhzNecessity.lean), [Endpoints](ATG/Cancellation/Endpoints.lean) |
| Cancellation diagram<br>`Cancellation/fig:route` | Equal differential ranks give local equivalence over the complex numbers. Over any field weighted supports and incidence counts recover projective equivalence. | [DegAction](ATG/Cancellation/DegAction.lean), [MultiBridge](ATG/Cancellation/MultiBridge.lean), [Recovery](ATG/Cancellation/Recovery.lean), [ProductDegeneration](ATG/Cancellation/ProductDegeneration.lean), [Endpoints](ATG/Cancellation/Endpoints.lean), [GhzBoundary](ATG/Cancellation/GhzBoundary.lean) |
| Comparison with previous work<br>`Cancellation/sec:question` | The citations describe earlier results only. Scalar catalysts allow arbitrary positive output dimensions. Exact cancellation gives bare local equivalence. The directed diagonal test uses limits of single images. | [Basic](ATG/Cancellation/Basic.lean), [DegLimit](ATG/Cancellation/DegLimit.lean), [Endpoints](ATG/Cancellation/Endpoints.lean), [GhzDivisor](ATG/Cancellation/GhzDivisor.lean) |
| Probe and support list<br>`Cancellation/sec:rec`, `Cancellation/eq:blocks`, `Cancellation/thm:rec`, `Cancellation/eq:probe` | A common output map permutes all pairs of indices. A nonzero point identifies the subspace incidence with a tensor expression. The auxiliary subspaces can have different dimensions. | [Probe](ATG/Cancellation/Probe.lean), [MultiSupplement](ATG/Cancellation/MultiSupplement.lean), [Recovery](ATG/Cancellation/Recovery.lean) |
| Position tests and transport<br>`Cancellation/lem:probe`, `Cancellation/fig:probe` | Choose a separate test map at each prescribed position. Contraction and postcomposition give equivalence with positive weight and with profile domination, over finite fields as well. | [Probe](ATG/Cancellation/Probe.lean), [Profiles](ATG/Cancellation/Profiles.lean) |
| A single automorphism<br>`Cancellation/lem:profile` | Mutual reachability forces the same independent sublists and the same coordinate zeros. Choose a common multiplier at each distinct support of local scalars and extend the isomorphism of spans to the ambient space. | [MultiBasis](ATG/Cancellation/MultiBasis.lean), [MultiSupplement](ATG/Cancellation/MultiSupplement.lean), [Profiles](ATG/Cancellation/Profiles.lean) |
| Profile counts and permutations<br>`Cancellation/thm:rec`, `Cancellation/eq:totals` | Matching block lists give the same totals for each test. Maximal discrepancies in profile counts vanish. Removing collisions retains the count of permutations, including for the empty list. | [Triangular](ATG/Cancellation/Triangular.lean), [InjectiveProfiles](ATG/Cancellation/InjectiveProfiles.lean), [Recovery](ATG/Cancellation/Recovery.lean) |
| Central support transport<br>`Cancellation/sec:iso`, `Cancellation/eq:central`, `Cancellation/lem:central` | Use the evaluated idempotence and commutation identities, also for degenerate inputs. Distinct least positive supports have strictly smaller intersection. Their representatives multiply to zero after evaluation, giving linear independence and finiteness. Local maps transport these supports in both directions. | [Central](ATG/Cancellation/Central.lean), [MinSupport](ATG/Cancellation/MinSupport.lean), [SupportTransport](ATG/Cancellation/SupportTransport.lean), [MultiSupplement](ATG/Cancellation/MultiSupplement.lean) |
| Minimum support extraction<br>`Cancellation/lem:extract`, `Cancellation/eq:off`, `Cancellation/eq:supportsum` | Off the diagonal, use independence or the scaled adjoint equation. Commutation with coordinate projections gives the support sum. Placing one projection at all equal directions realizes each least support. Directions and auxiliary subspaces classify coincidences. | [BlockAdjoints](ATG/Cancellation/BlockAdjoints.lean), [MultiBlock](ATG/Cancellation/MultiBlock.lean), [BlockSupports](ATG/Cancellation/BlockSupports.lean), [MultiSupplement](ATG/Cancellation/MultiSupplement.lean), [MultiMultiplicity](ATG/Cancellation/MultiMultiplicity.lean) |
| Multiplicities and the reversible conclusion<br>`Cancellation/lem:mult`, `Cancellation/thm:main` | The input weight is positive for every nonzero support. Subtracting the radical dimension weights a point by its multiplicity. Permuting repeated supports gives the hypotheses of subspace cancellation. The scalar unit gives the bare conclusion. | [MultiWeight](ATG/Cancellation/MultiWeight.lean), [MultiSupplement](ATG/Cancellation/MultiSupplement.lean), [MultiTuple](ATG/Cancellation/MultiTuple.lean), [MultiMultiplicity](ATG/Cancellation/MultiMultiplicity.lean), [MultiBridge](ATG/Cancellation/MultiBridge.lean), [Isomorphism](ATG/Cancellation/Isomorphism.lean), [Bare](ATG/Cancellation/Bare.lean) |
| Column components<br>`Cancellation/sec:deg`, `Cancellation/lem:components` | No disjoint-span cut separates two labels precisely when all eigenvalue lists agree there. Indicators realize all functions on components. | [DegComponents](ATG/Cancellation/DegComponents.lean), [DegIdentities](ATG/Cancellation/DegIdentities.lean) |
| Output rank<br>`Cancellation/sec:dimensions`, `Cancellation/lem:outputrank` | The output span is the image of the product of the two spans. Its dimension is the product of their dimensions, so a nonzero catalyst bounds column rank under degeneration. | [DegSupport](ATG/Cancellation/DegSupport.lean) |
| Input blocks and common effects<br>`Cancellation/sec:dimensions`, `Cancellation/eq:off`, `Cancellation/prop:dimensions` | An adjoint pair is a kernel vector. Opposite blocks are independent choices. Parallel ordered pairs contribute the intersection of the input ranges in addition to radical terms. | [MultiMaps](ATG/Cancellation/MultiMaps.lean), [MultiPairs](ATG/Cancellation/MultiPairs.lean), [MultiBlocks](ATG/Cancellation/MultiBlocks.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean) |
| Triple system and differential<br>`Cancellation/eq:tangent`, `Cancellation/eq:diag`, `Cancellation/prop:dimensions` | For a triple the cross-block evaluations vanish separately. Its diagonal effect belongs to the threefold intersection. The differential instead records an input sum. Componentwise realization and separate kernels account for unused outputs in both formulas. | [MultiStrata](ATG/Cancellation/MultiStrata.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean), [DegAction](ATG/Cancellation/DegAction.lean), [DegStabilizer](ATG/Cancellation/DegStabilizer.lean) |
| Simple and concise specializations<br>`Cancellation/prop:rank`, `Cancellation/cor:concise` | Simplicity and spanning make the residual dimension independent of the list. With both radicals zero and full output span, the input effect identifies the image of the third projection and diagonal blocks describe its kernel. | [DegStabilizer](ATG/Cancellation/DegStabilizer.lean), [DegIdentities](ATG/Cancellation/DegIdentities.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean), [DegConcise](ATG/Cancellation/DegConcise.lean) |
| Finite slice and unit orbit<br>`Cancellation/lem:orbit` | Restrict to a complement of the differential kernel and use the exponential to extend coordinate relations. One product polynomial gives a finite fiber at a dense set of values. A compact family of units moves nearby points into that fiber. | [DegFiber](ATG/Cancellation/DegFiber.lean), [DegOrbit](ATG/Cancellation/DegOrbit.lean), [DegAction](ATG/Cancellation/DegAction.lean) |
| Polynomial actions<br>`Cancellation/rem:action` | The unit-orbit proof accepts continuous linear actions of the indicated algebra with polynomial parameters and the stated strict derivative. For the three tensor legs these requirements are proved. | [DegOrbit](ATG/Cancellation/DegOrbit.lean), [DegAction](ATG/Cancellation/DegAction.lean) |
| Conjugacy and semicontinuity<br>`Cancellation/lem:three`, `Cancellation/cor:strata` | Approximation by units and continuity of the three systems give nondecreasing kernel dimensions. The pair count cannot decrease, even at unequal column ranks. | [DegRank](ATG/Cancellation/DegRank.lean), [MultiStrata](ATG/Cancellation/MultiStrata.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean) |
| Differential rank loss<br>`Cancellation/cor:strata`, `Cancellation/thm:main` | At equal column rank the component count cannot decrease. The weighted increases sum to the differential rank loss. Equal counts force projective equivalence. A simple target of at most one component suffices, including the empty list. | [MultiStrata](ATG/Cancellation/MultiStrata.lean), [MultiCancel](ATG/Cancellation/MultiCancel.lean), [DegStrict](ATG/Cancellation/DegStrict.lean), [Degeneration](ATG/Cancellation/Degeneration.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean) |
| Products and fibers<br>`Cancellation/sec:prod`, `Cancellation/cor:prod` | Each digit is simple with at least three letters. Pure words span, are simple and have one component. The insertion map is injective. The maximal collinear sets of at least three words are exactly the fibers. | [Digits](ATG/Cancellation/Digits.lean), [VectorTest](ATG/Cancellation/VectorTest.lean), [WordConnected](ATG/Cancellation/WordConnected.lean), [Fibers](ATG/Cancellation/Fibers.lean), [ProductLines](ATG/Cancellation/ProductLines.lean) |
| Permutation of digits<br>`Cancellation/cor:prod` | Use any bijection of the two word sets. The axes through one base word match by a permutation of digits. Their induced maps on letters are isomorphisms. Tensoring letter isomorphisms gives the converse, including bare equivalence. | [AxisTransport](ATG/Cancellation/AxisTransport.lean), [Product](ATG/Cancellation/Product.lean), [ProductDegeneration](ATG/Cancellation/ProductDegeneration.lean), [ProductLines](ATG/Cancellation/ProductLines.lean) |
| Counting line types<br>`Cancellation/rem:multiplicity` | A prescribed projective type on a maximal line is equivalent to that type on its free digit. Counting pairs of a digit and a base word gives the multiplicity after division by the positive number of words. | [ProductLines](ATG/Cancellation/ProductLines.lean), [LineCounts](ATG/Cancellation/LineCounts.lean) |
| Determinant and common permutation<br>`Cancellation/sec:det`, `Cancellation/lem:determinant`, `Cancellation/eq:scaled`, `Cancellation/eq:detlimit` | The determinant identity, one convergent subsequence and a separating functional give root matching with multiplicity. The same permutation gives all subset rank bounds. Rescaling one label leg proves sufficiency. Only the target columns must be nonzero. | [GhzSlice](ATG/Cancellation/GhzSlice.lean), [GhzFactors](ATG/Cancellation/GhzFactors.lean), [GhzDet](ATG/Cancellation/GhzDet.lean), [GhzRank](ATG/Cancellation/GhzRank.lean), [GhzScaled](ATG/Cancellation/GhzScaled.lean), [Endpoints](ATG/Cancellation/Endpoints.lean), [GhzLiftDetails](ATG/Cancellation/GhzLiftDetails.lean) |
| Diagonal copies and repetitions<br>`Cancellation/lem:copies`, `Cancellation/cor:dot` | The diagonal map is a coordinate record. A fixed permutation of the inputs and output isomorphism give separate copies. Repetitions in one space instead multiply root multiplicities. Size one gives the bare limit. | [GhzCopies](ATG/Cancellation/GhzCopies.lean), [GhzDot](ATG/Cancellation/GhzDot.lean), [Endpoints](ATG/Cancellation/Endpoints.lean) |
| Presenting the pair<br>`Cancellation/sec:divisor`, `Cancellation/lem:present` | Nonempty parts and circuits, the two size lower bounds and twice as many circuits as blocks give simple spanning lists of the stated common dimension. The target circuits are the minimal dependent sets. The two tests on a block determine its constant multiplier. The multiplier spaces give both component counts. | [GhzPresentation](ATG/Cancellation/GhzPresentation.lean), [GhzRelations](ATG/Cancellation/GhzRelations.lean), [GhzComponents](ATG/Cancellation/GhzComponents.lean), [GhzDetails](ATG/Cancellation/GhzDetails.lean) |
| Splits are necessary<br>`Cancellation/prop:split`, `Cancellation/fig:split` | Within each block all three complements contain a circuit. No circuit is shared by all three complements. Exhaustion of the total number forces two entire circuits and an integral assignment of the three parts. | [GhzRepeat](ATG/Cancellation/GhzRepeat.lean), [GhzNecessity](ATG/Cancellation/GhzNecessity.lean), [GhzDetails](ATG/Cancellation/GhzDetails.lean), [GhzRoute](ATG/Cancellation/GhzRoute.lean), [GhzDivisor](ATG/Cancellation/GhzDivisor.lean) |
| Splits are sufficient<br>`Cancellation/prop:split`, `Cancellation/eq:scaled` | Bijections on all matched lengths give one permutation. Both coefficient maps descend. The adjustment at the representative is the displayed sum and disappears after division. One parameter works for all blocks. | [GhzSufficiency](ATG/Cancellation/GhzSufficiency.lean), [GhzDetails](ATG/Cancellation/GhzDetails.lean), [GhzDivisor](ATG/Cancellation/GhzDivisor.lean), [GhzPresentation](ATG/Cancellation/GhzPresentation.lean), [GhzScaled](ATG/Cancellation/GhzScaled.lean) |
| Integer sizes and example<br>`Cancellation/sec:divisor`, `Cancellation/ex:thirty` | The paper numbers the rows from one. Check part sums, ranks and allowed splits. At thirty labels the fours come in pairs, and the two-copy schedule realizes the target multiset. | [GhzSizes](ATG/Cancellation/GhzSizes.lean), [GhzPacking](ATG/Cancellation/GhzPacking.lean), [GhzCounting](ATG/Cancellation/GhzCounting.lean), [GhzThirty](ATG/Cancellation/GhzThirty.lean) |
| Tent weights and counts<br>`Cancellation/lem:weight`, `Cancellation/lem:counting` | Only the central unequal split changes the weight. The weighted second differences telescope, including both endpoints. The schedule has the right total on every integer test function, giving an actual bijection. | [GhzTypes](ATG/Cancellation/GhzTypes.lean), [GhzPackUtil](ATG/Cancellation/GhzPackUtil.lean), [GhzPacking](ATG/Cancellation/GhzPacking.lean), [GhzCounting](ATG/Cancellation/GhzCounting.lean) |
| The divisibility pair<br>`Cancellation/thm:divisor` | For each prescribed divisor at least two, choose both lists with the asserted numbers of labels, dimensions and components before quantifying over the diagonal size and width. | [GhzDivisor](ATG/Cancellation/GhzDivisor.lean), [GhzThirty](ATG/Cancellation/GhzThirty.lean), [GhzCounting](ATG/Cancellation/GhzCounting.lean), [GhzSizes](ATG/Cancellation/GhzSizes.lean), [GhzPacking](ATG/Cancellation/GhzPacking.lean), [GhzDot](ATG/Cancellation/GhzDot.lean) |
| Central criterion and converse<br>`Cancellation/sec:central`, `Cancellation/thm:central` | For a concise catalyst the evaluated condition is the usual condition on central idempotents. With simple lists and spanning target, the absence of nontrivial ones gives the forward implication. The converse transports the column limit. | [GhzBoundary](ATG/Cancellation/GhzBoundary.lean), [GhzCenter](ATG/Cancellation/GhzCenter.lean), [GhzConjugate](ATG/Cancellation/GhzConjugate.lean), [GhzLabel](ATG/Cancellation/GhzLabel.lean) |
| Moving projections<br>`Cancellation/lem:lift` | Adjoint spaces and their centers have constant dimension along the equivalent approximants. Lift through nearby subspaces, correct inside a compact set and obtain eventually nonzero pairwise orthogonal idempotents. | [GhzMoving](ATG/Cancellation/GhzMoving.lean), [GhzCorrect](ATG/Cancellation/GhzCorrect.lean), [GhzLift](ATG/Cancellation/GhzLift.lean), [GhzLiftDetails](ATG/Cancellation/GhzLiftDetails.lean), [GhzCenter](ATG/Cancellation/GhzCenter.lean), [GhzLabel](ATG/Cancellation/GhzLabel.lean), [GhzConjugate](ATG/Cancellation/GhzConjugate.lean), [MultiEquations](ATG/Cancellation/MultiEquations.lean) |
| Frames on the auxiliary leg<br>`Cancellation/lem:frames`, `Cancellation/eq:frames` | Conjugate back and count disjoint nonempty label sets. Pass to a common subsequence with fixed permutation. Evaluate the indicated blocks on a basis of output values. | [GhzSequence](ATG/Cancellation/GhzSequence.lean), [GhzMarkImage](ATG/Cancellation/GhzMarkImage.lean), [GhzLiftFrames](ATG/Cancellation/GhzLiftFrames.lean), [GhzLiftDetails](ATG/Cancellation/GhzLiftDetails.lean), [GhzLabel](ATG/Cancellation/GhzLabel.lean) |
| Removing frame maps<br>`Cancellation/thm:central`, `Cancellation/eq:frames` | A target basis gives eventual invertibility of the total maps and the chosen blocks. The corrected transition identities and one functional on a common subsequence supply the scalars for the bare limit. | [GhzWeak](ATG/Cancellation/GhzWeak.lean), [GhzFrames](ATG/Cancellation/GhzFrames.lean), [GhzFrameBasis](ATG/Cancellation/GhzFrameBasis.lean), [GhzRecover](ATG/Cancellation/GhzRecover.lean), [GhzBoundary](ATG/Cancellation/GhzBoundary.lean) |

### Recovering points from subspaces

**[Basic](ATG/Cancellation/Basic.lean)** · `Cancellation/sec:question`, `Cancellation/thm:main`

One automorphism, a permutation and a nonzero scalar at each label realize unordered projective equivalence. The complex abbreviations specialize the arbitrary-field definitions.

`ATG.Cancellation.SimpleOver`, `ATG.Cancellation.ProjectiveEquivOver`, `ATG.Cancellation.Simple`, `ATG.Cancellation.ProjectiveEquiv`

**[Probe](ATG/Cancellation/Probe.lean)** · `Cancellation/sec:rec`, `Cancellation/eq:blocks`, `Cancellation/eq:probe`, `Cancellation/lem:probe`, `Cancellation/fig:probe`, `Cancellation/eq:totals`

For each prescribed position the map must work at every index but need be nonzero only at that position. We count each successful index tuple once. The same assignment works after postcomposition. An arbitrary block permutation preserves the totals.

`ATG.Cancellation.Reaches`, `ATG.Cancellation.Probe`, `ATG.Cancellation.contractRight`, `ATG.Cancellation.contractRight_tmul`, `ATG.Cancellation.pure_ne_zero`, `ATG.Cancellation.probe_reaches`, `ATG.Cancellation.probe_post`, `ATG.Cancellation.probe_map`, `ATG.Cancellation.probe_transfer`, `ATG.Cancellation.weight`, `ATG.Cancellation.weight_self`, `ATG.Cancellation.weight_reaches`, `ATG.Cancellation.weight_mono`, `ATG.Cancellation.invariant_totals`

**[Triangular](ATG/Cancellation/Triangular.lean)** · `Cancellation/eq:totals`, `Cancellation/thm:rec`

A maximal discrepancy and evaluation at its own list give equality of the full counts of each profile.

`ATG.Cancellation.profile_counts`

**[Recovery](ATG/Cancellation/Recovery.lean)** · `Cancellation/thm:rec`, `Cancellation/eq:blocks`, `Cancellation/fig:route`

The lists have no zero entries. No spanning or simplicity is required. The auxiliary list is finite and nonempty with nonzero entries of arbitrary dimensions.

`ATG.Cancellation.recover`

**[MultiBasis](ATG/Cancellation/MultiBasis.lean)** · `Cancellation/lem:profile`

Mutual reachability gives the same independent sets. In a common column basis, choosing one representative per support of the local scales yields a single isomorphism on the two spans, which extends to the ambient space.

`ATG.Cancellation.common_scalars`, `ATG.Cancellation.Reaches.independent`, `ATG.Cancellation.Reaches.coordinates`, `ATG.Cancellation.Reaches.extend`

**[Profiles](ATG/Cancellation/Profiles.lean)** · `Cancellation/lem:probe`, `Cancellation/lem:profile`, `Cancellation/thm:rec`

Positive weight is equivalent to reachability and to profile domination. Equal profiles characterize ordered projective equivalence, including repeated columns, and remain equal under precomposition.

`ATG.Cancellation.Reaches.precomp`, `ATG.Cancellation.Reaches.of_equiv`, `ATG.Cancellation.weight_pos_iff`, `ATG.Cancellation.profile_le_iff`, `ATG.Cancellation.profile_eq_iff`

**[InjectiveProfiles](ATG/Cancellation/InjectiveProfiles.lean)** · `Cancellation/thm:rec`

Collapsing a pair contributes one factor of the size of the index set. Induction on forbidden pairs reduces arbitrary self-maps to permutations while allowing repeated points.

`ATG.Cancellation.sum_collapse`, `ATG.Cancellation.respectsPairs`, `ATG.Cancellation.sum_avoiding`, `ATG.Cancellation.permutation_profile`

### Cancelling a fixed tensor over any field

**[Mixed](ATG/Cancellation/Mixed.lean)** · `Cancellation/sec:question`, `Cancellation/eq:mixed`, `Cancellation/thm:main`, `Cancellation/cor:prod`

Tensor notation here denotes bilinear maps on the dual input legs. The two inputs are lists of vectors and the single output lies in the grouped tensor product. Local equivalence uses two input isomorphisms and one output isomorphism. The labelled map is the bilinear form of the bare record. The two reverse constructions work with arbitrary catalyst and without a catalyst.

`ATG.Cancellation.LocalEquiv`, `ATG.Cancellation.mixed`, `ATG.Cancellation.mixed_apply`, `ATG.Cancellation.labelledOver`, `ATG.Cancellation.labelled`, `ATG.Cancellation.rescaleLabels`, `ATG.Cancellation.rescaleLabels_apply`, `ATG.Cancellation.labelled_of_projective`, `ATG.Cancellation.mixed_of_projective`

**[Central](ATG/Cancellation/Central.lean)** · `Cancellation/sec:iso`, `Cancellation/eq:central`, `Cancellation/lem:central`

Adjoints and the projection identities are evaluated through the bilinear map. Products have support in both original supports. Conjugation transports the data.

`ATG.Cancellation.AdjointPair`, `ATG.Cancellation.CentralProj`, `ATG.Cancellation.thirdSupport`, `ATG.Cancellation.central_id`, `ATG.Cancellation.central_comp`, `ATG.Cancellation.third_mem`, `ATG.Cancellation.third_ne_bot`, `ATG.Cancellation.third_comp_le`, `ATG.Cancellation.adjoint_transport`, `ATG.Cancellation.central_transport`, `ATG.Cancellation.third_transport`

**[MinSupport](ATG/Cancellation/MinSupport.lean)** · `Cancellation/lem:central`

The minimum is taken only over nonzero supports of central projections. Distinct minimum supports give orthogonal projections after evaluation. Linear independence gives finiteness in the first endomorphism space.

`ATG.Cancellation.MinSupport`, `ATG.Cancellation.exists_minSupport`, `ATG.Cancellation.minSupport_orthogonal`, `ATG.Cancellation.minSupport_finite`

**[BlockAdjoints](ATG/Cancellation/BlockAdjoints.lean)** · `Cancellation/eq:off`, `Cancellation/lem:extract`, `Cancellation/lem:lift`

Single-label inputs give the block equations. For simple columns the off-diagonal blocks vanish after evaluation, also when the catalyst has radicals.

`ATG.Cancellation.column_injective`, `ATG.Cancellation.column_disjoint`, `ATG.Cancellation.diagAt`, `ATG.Cancellation.placeAt`, `ATG.Cancellation.diagAt_apply`, `ATG.Cancellation.placeAt_apply`, `ATG.Cancellation.mixed_single_left`, `ATG.Cancellation.mixed_single_right`, `ATG.Cancellation.adjoint_place`, `ATG.Cancellation.adjoint_diag`, `ATG.Cancellation.adjoint_block_left`, `ATG.Cancellation.adjoint_block_right`

**[BlockSupports](ATG/Cancellation/BlockSupports.lean)** · `Cancellation/eq:central`, `Cancellation/lem:extract`, `Cancellation/eq:supportsum`

Commutation with coordinate projections suffices for diagonal action after evaluation. Minimum support extraction uses the sum of the diagonal supports, without independence of that sum.

`ATG.Cancellation.central_block`, `ATG.Cancellation.central_diag_nonzero`, `ATG.Cancellation.central_diag`, `ATG.Cancellation.third_diag_le`, `ATG.Cancellation.third_iSup`, `ATG.Cancellation.third_diag_nonzero`, `ATG.Cancellation.third_linePlace`

**[SupportTransport](ATG/Cancellation/SupportTransport.lean)** · `Cancellation/lem:central`, `Cancellation/lem:extract`, `Cancellation/eq:blocks`, `Cancellation/thm:main`, `Cancellation/fig:route`

The lowest positive support dimension is achieved exactly by one column direction tensored with a minimum support. Invertible changes carry this family in both directions.

`ATG.Cancellation.column_finrank`, `ATG.Cancellation.minSupport_map`, `ATG.Cancellation.minSupport_map_iff`, `ATG.Cancellation.minSupport_mixed`, `ATG.Cancellation.minimum_transport`

**[Isomorphism](ATG/Cancellation/Isomorphism.lean)** · `Cancellation/thm:main`

The main equivalence assumes only nonzero columns and a nonzero catalyst. The bilinear version even permits an arbitrary second input space. The simple spanning-target wrappers remain available.

`ATG.Cancellation.mixed_iff_projective_over`, `ATG.Cancellation.cancel_local`, `ATG.Cancellation.mixed_iff_projective`

**[MultiBlock](ATG/Cancellation/MultiBlock.lean)** · `Cancellation/eq:off`, `Cancellation/lem:extract`

A whole direction receives the same projection. At parallel labels a scale converts the two blocks to an adjoint pair.

`ATG.Cancellation.onLine`, `ATG.Cancellation.onLine_scale`, `ATG.Cancellation.onLine_of_tmul`, `ATG.Cancellation.lineGate`, `ATG.Cancellation.central_gate`, `ATG.Cancellation.linePlace`, `ATG.Cancellation.linePlace_apply`, `ATG.Cancellation.linePlace_single`, `ATG.Cancellation.central_linePlace`

**[MultiWeight](ATG/Cancellation/MultiWeight.lean)** · `Cancellation/lem:mult`, `Cancellation/thm:main`

The supported left input loses its radical in the count. Dimensions add over labels on taking preimages of output subspaces under the column embeddings.

`ATG.Cancellation.leftOn`, `ATG.Cancellation.supportCount`, `ATG.Cancellation.leftOn_transport`, `ATG.Cancellation.supportCount_transport`, `ATG.Cancellation.supportCount_add`, `ATG.Cancellation.supportCount_pos`, `ATG.Cancellation.leftOn_mixed`, `ATG.Cancellation.leftOn_finrank`, `ATG.Cancellation.supportCount_mixed`

**[MultiTuple](ATG/Cancellation/MultiTuple.lean)** · `Cancellation/lem:extract`, `Cancellation/lem:mult`, `Cancellation/thm:main`

The number of weighted pairs mapping to a given support equals its own weight for the mixed map, and is zero for other subspaces.

`ATG.Cancellation.column_map_le`, `ATG.Cancellation.slice_column`, `ATG.Cancellation.supportCount_label`, `ATG.Cancellation.supportCount_fiber`

**[MultiMultiplicity](ATG/Cancellation/MultiMultiplicity.lean)** · `Cancellation/lem:extract`, `Cancellation/lem:mult`

A nonzero minimum block determines its direction and subspace. The multiplicity of that direction multiplies the auxiliary weight.

`ATG.Cancellation.column_eq_iff`, `ATG.Cancellation.supportCount_column`

**[MultiBridge](ATG/Cancellation/MultiBridge.lean)** · `Cancellation/lem:mult`, `Cancellation/thm:main`, `Cancellation/fig:route`, `Cancellation/eq:blocks`

Match the fibers of the weighted lists to obtain a permutation of all block indices.

`ATG.Cancellation.block_permutation`

**[Bare](ATG/Cancellation/Bare.lean)** · `Cancellation/thm:main`, `Cancellation/sec:question`, `Cancellation/eq:mixed`

The right unit isomorphism identifies the scalar catalyst with the bare record, giving an equivalence over any field. For a record grouped with itself, transposing both label arrays and swapping the output factors preserves the tensor.

`ATG.Cancellation.scalar_ne_zero`, `ATG.Cancellation.mixed_scalar`, `ATG.Cancellation.scalar_of_labelled`, `ATG.Cancellation.swapLabels`, `ATG.Cancellation.mixed_self_flip`, `ATG.Cancellation.labelled_iff_projective`

**[Endpoints](ATG/Cancellation/Endpoints.lean)** · `Cancellation/sec:question`, `Cancellation/eq:mixed`, `Cancellation/thm:main`, `Cancellation/thm:divisor`, `Cancellation/lem:determinant`, `Cancellation/eq:scaled`, `Cancellation/lem:copies`

The two reversible equivalences hold together. The diagonal map is the record of the coordinate vectors. A single functional separates distinct vectors on the union of two finite lists. One and the same permutation works for column convergence and every subset rank bound.

`ATG.Cancellation.reversible_chain`, `ATG.Cancellation.reversible_preserves_bare`, `ATG.Cancellation.arbitrary_output`, `ATG.Cancellation.ghz_eq_labelled`, `ATG.Cancellation.separate_finite_lists`, `ATG.Cancellation.labelled_scaled_rank_iff`

**[MultiTensor](ATG/Cancellation/MultiTensor.lean)** · `Cancellation/sec:question`, `Cancellation/eq:mixed`, `Cancellation/thm:main`

The evaluation map from a three-leg tensor to a bilinear map is a linear isomorphism in finite dimensions. Label tensors give coordinate records. On either input, every linear map of the dual acts by precomposition. This identifies the full local equivalences.

`ATG.Cancellation.ThreeTensor`, `ATG.Cancellation.tensorEval`, `ATG.Cancellation.tensorEval_pure`, `ATG.Cancellation.labelTensor`, `ATG.Cancellation.tensorEval_label`, `ATG.Cancellation.tensorImage`, `ATG.Cancellation.tensorEval_image`, `ATG.Cancellation.exists_transpose`, `ATG.Cancellation.exists_transpose_equiv`, `ATG.Cancellation.tensorEval_surjective`, `ATG.Cancellation.tensorEval_bijective`, `ATG.Cancellation.tensorBilinear`, `ATG.Cancellation.tensorEval_ne_zero`, `ATG.Cancellation.TensorLocalEquiv`, `ATG.Cancellation.tensorLocalEquiv_iff`

**[MultiGrouped](ATG/Cancellation/MultiGrouped.lean)** · `Cancellation/sec:question`, `Cancellation/eq:mixed`

Use associativity and symmetry to regroup three pairs of legs. Identify each paired input dual with the dual of a list. Evaluation of the grouped product of a label tensor with an arbitrary auxiliary tensor is the displayed mixed map.

`ATG.Cancellation.pairLegs`, `ATG.Cancellation.pairLegs_pure`, `ATG.Cancellation.dualLabel`, `ATG.Cancellation.dualLabel_pure`, `ATG.Cancellation.dualLabel_surjective`, `ATG.Cancellation.dualLabelEquiv`, `ATG.Cancellation.groupedTensor`, `ATG.Cancellation.groupedTensor_pure`, `ATG.Cancellation.tensorEval_diagonal`, `ATG.Cancellation.tensorEval_grouped`

**[MultiCoordinates](ATG/Cancellation/MultiCoordinates.lean)** · `Cancellation/sec:question`, `Cancellation/eq:mixed`, `Cancellation/thm:main`

Projective equivalence characterizes reversible equivalence of the literal grouped tensors over any field. For complex tensors a single sequence of local images, including singular maps, gives the same degenerations in the tensor and bilinear descriptions.

`ATG.Cancellation.grouped_iff_projective`, `ATG.Cancellation.labelTensor_iff_projective`, `ATG.Cancellation.TensorDegenerates`, `ATG.Cancellation.tensorDegenerates_iff`, `ATG.Cancellation.grouped_degenerates_iff`, `ATG.Cancellation.labelTensor_degenerates_iff`

**[MultiSupplement](ATG/Cancellation/MultiSupplement.lean)** · `Cancellation/eq:probe`, `Cancellation/lem:probe`, `Cancellation/lem:profile`, `Cancellation/lem:central`, `Cancellation/lem:extract`, `Cancellation/eq:off`, `Cancellation/lem:mult`, `Cancellation/thm:main`

A nonzero image test is equivalent to the tensor incidence test. Compare coordinate zeros and opposite label blocks, including the scaled adjoint and disjoint directions. Distinct least supports have smaller intersection, evaluated orthogonality and independent representatives. Any nonzero diagonal summand of a minimum support fills it. Every nonzero support has positive weight. The empty list uses the identity.

`ATG.Cancellation.probe_iff_mem`, `ATG.Cancellation.coordinate_zeros`, `ATG.Cancellation.supportCount_pos_of_ne_bot`, `ATG.Cancellation.scaled_adjoint`, `ATG.Cancellation.disjoint_directions`, `ATG.Cancellation.minSupport_inf_lt`, `ATG.Cancellation.third_comp_minSupport_eq_bot`, `ATG.Cancellation.independent_representatives`, `ATG.Cancellation.minSupport_rank_mixed`, `ATG.Cancellation.minimum_summand`, `ATG.Cancellation.off_diagonal_equation`, `ATG.Cancellation.projective_empty`

### One-term degenerations over the complex numbers

**[DegComponents](ATG/Cancellation/DegComponents.lean)** · `Cancellation/sec:deg`, `Cancellation/lem:components`, `Cancellation/thm:main`

The column classes are exactly the classes inseparable by a partition with disjoint spans. Their number is the dimension of the space of realizable eigenvalue lists.

`ATG.Cancellation.lineAlgebra`, `ATG.Cancellation.lineAlgebra_one`, `ATG.Cancellation.lineAlgebra_mul`, `ATG.Cancellation.columnRelation`, `ATG.Cancellation.ColumnClass`, `ATG.Cancellation.columnClass`, `ATG.Cancellation.columnClass_out`, `ATG.Cancellation.columnClass_eq`, `ATG.Cancellation.lineAlgebra_indicator`, `ATG.Cancellation.lineAlgebra_finrank`, `ATG.Cancellation.columnSpan`, `ATG.Cancellation.indicator_iff_disjoint`, `ATG.Cancellation.columnClass_eq_iff_no_separation`

**[DegStabilizer](ATG/Cancellation/DegStabilizer.lean)** · `Cancellation/sec:question`, `Cancellation/eq:tangent`, `Cancellation/eq:diag`, `Cancellation/prop:rank`

In Section 1, ATG.Cancellation.Stab.function_dimension with J = I and E = A or B gives the input dimensions. The record on components is onto. Its kernel is independent of the spanning configuration, including unused directions. Equal component counts imply equal differential ranks for two simple spanning configurations.

`ATG.Cancellation.Changes`, `ATG.Cancellation.onInputs`, `ATG.Cancellation.onInputs_apply`, `ATG.Cancellation.tangent`, `ATG.Cancellation.tangent_apply`, `ATG.Cancellation.effects`, `ATG.Cancellation.Stab.independent_terms`, `ATG.Cancellation.Stab.mixed_single_right`, `ATG.Cancellation.Stab.mixed_single_left`, `ATG.Cancellation.Stab.diag`, `ATG.Cancellation.Stab.diag_apply`, `ATG.Cancellation.Stab.diagonal_equation`, `ATG.Cancellation.Stab.diagonal_mem`, `ATG.Cancellation.Stab.diagonal_constant`, `ATG.Cancellation.Stab.record`, `ATG.Cancellation.Stab.record_surjective`, `ATG.Cancellation.Stab.off_diagonal`, `ATG.Cancellation.Stab.kernel_diag_zero`, `ATG.Cancellation.Stab.kernel_output_zero`, `ATG.Cancellation.Stab.transfer_kernel`, `ATG.Cancellation.Stab.residual`, `ATG.Cancellation.Stab.residual_le`, `ATG.Cancellation.Stab.function_dimension`, `ATG.Cancellation.Stab.dimension`, `ATG.Cancellation.tangent_rank_eq`

**[DegIdentities](ATG/Cancellation/DegIdentities.lean)** · `Cancellation/lem:components`, `Cancellation/eq:diag`, `Cancellation/prop:rank`

The indicator construction characterizes all componentwise constant lists. The residual kernel and its constant dimension give the uncompressed formula.

`ATG.Cancellation.mem_lineAlgebra_iff`, `ATG.Cancellation.mem_effects_iff`, `ATG.Cancellation.Stab.mem_residual_iff`, `ATG.Cancellation.Stab.uniform_dimension`

**[DegConcise](ATG/Cancellation/DegConcise.lean)** · `Cancellation/cor:concise`

For trivial input radicals and spanning values, the residual kernel is a product of copies of the kernel of the third projection. Its image dimension gives the component coefficient.

`ATG.Cancellation.Concise`, `ATG.Cancellation.thirdProjection`, `ATG.Cancellation.output_ext`, `ATG.Cancellation.outputEffect`, `ATG.Cancellation.effectEquiv`, `ATG.Cancellation.inputs_range`, `ATG.Cancellation.inputs_ker`, `ATG.Cancellation.input_effect_zero`, `ATG.Cancellation.putDiagonal`, `ATG.Cancellation.putDiagonal_injective`, `ATG.Cancellation.by_diagonal`, `ATG.Cancellation.diagonal_range_le`, `ATG.Cancellation.residual_eq_diagonal`, `ATG.Cancellation.concise_dimension`

**[DegLimit](ATG/Cancellation/DegLimit.lean)** · `Cancellation/sec:question`, `Cancellation/sec:deg`, `Cancellation/thm:main`, `Cancellation/lem:orbit`

Every linear test uses the same sequence of triples, possibly singular. In finite-dimensional normed coordinates this is exactly membership in the ordinary closure. Invertible equivalence gives a constant sequence with the inverse input maps and the original output map.

`ATG.Cancellation.imageBy`, `ATG.Cancellation.imageBy_apply`, `ATG.Cancellation.Degenerates`, `ATG.Cancellation.LocalEquiv.degenerates`, `ATG.Cancellation.Degenerates.mem_closure`, `ATG.Cancellation.degenerates_iff_mem_closure`

**[DegFiber](ATG/Cancellation/DegFiber.lean)** · `Cancellation/lem:orbit`

Transcendence degree gives one algebraic relation per coordinate of the space of bilinear maps. Their product specializes to a nonzero univariate polynomial on a dense set of slices.

`ATG.Cancellation.Slice.Poly`, `ATG.Cancellation.Slice.poly_const`, `ATG.Cancellation.Slice.poly_linear`, `ATG.Cancellation.Slice.Poly.add`, `ATG.Cancellation.Slice.Poly.linear`, `ATG.Cancellation.Slice.Poly.bilinear`, `ATG.Cancellation.Slice.relation`, `ATG.Cancellation.Slice.specialization`, `ATG.Cancellation.Slice.finite_fiber`

**[DegOrbit](ATG/Cancellation/DegOrbit.lean)** · `Cancellation/lem:orbit`, `Cancellation/rem:action`

For a polynomial linear action of a finite-dimensional complex algebra, exponentiating the differential kernel extends identities. At equal rank the target chart reaches a common finite slice. The unit used to reach it may depend on the point, and compactness preserves membership at the limit.

`ATG.Cancellation.Slice.dense_units`, `ATG.Cancellation.Slice.chart_open`, `ATG.Cancellation.Slice.Action`, `ATG.Cancellation.Slice.Action.orbit`, `ATG.Cancellation.Slice.Action.closure_le`, `ATG.Cancellation.Slice.Action.exp_fixes`, `ATG.Cancellation.Slice.Action.identity_extension`, `ATG.Cancellation.Slice.Action.generic_slice`, `ATG.Cancellation.Slice.Action.slice_open`, `ATG.Cancellation.Slice.Action.slice_closed`, `ATG.Cancellation.Slice.Action.same_orbit`

**[DegAction](ATG/Cancellation/DegAction.lean)** · `Cancellation/eq:tangent`, `Cancellation/lem:orbit`, `Cancellation/thm:main`, `Cancellation/rem:action`, `Cancellation/fig:route`

The input slots use opposite composition. The differential agrees with the displayed tangent map in normed coordinates. The equal-rank test applies to arbitrary three-leg maps.

`ATG.Cancellation.LocalAction.triple_deriv`, `ATG.Cancellation.LocalAction.Parameters`, `ATG.Cancellation.LocalAction.unbundle`, `ATG.Cancellation.LocalAction.inputA`, `ATG.Cancellation.LocalAction.inputB`, `ATG.Cancellation.LocalAction.output`, `ATG.Cancellation.LocalAction.transform`, `ATG.Cancellation.LocalAction.transform_eq`, `ATG.Cancellation.LocalAction.transform_one`, `ATG.Cancellation.LocalAction.transform_mul`, `ATG.Cancellation.LocalAction.derivative`, `ATG.Cancellation.LocalAction.bundle`, `ATG.Cancellation.LocalAction.transform_cont`, `ATG.Cancellation.LocalAction.transform_deriv`, `ATG.Cancellation.LocalAction.action`, `ATG.Cancellation.LocalAction.rank`, `ATG.Cancellation.LocalAction.local_of_unit`, `ATG.Cancellation.LocalAction.of_rank_normed`, `ATG.Cancellation.Degenerates.localEquiv_of_rank`, `ATG.Cancellation.mixed_local_of_degenerates`

**[Degeneration](ATG/Cancellation/Degeneration.lean)** · `Cancellation/thm:main`

Both configurations are simple and spanning and all spaces are finite dimensional. Only the number of components is equated. Both implications use one fixed nonzero catalyst.

`ATG.Cancellation.degeneration_iff_projective`

**[DegSupport](ATG/Cancellation/DegSupport.lean)** · `Cancellation/thm:main`, `Cancellation/lem:outputrank`, `Cancellation/sec:dimensions`

The output span is a tensor product. Its dimension cannot increase in a limit of local images, so nonzero catalysts preserve the upper bound on column rank.

`ATG.Cancellation.thirdSupport_eq`, `ATG.Cancellation.Degenerates.output_rank_le`, `ATG.Cancellation.tensor_subtype_injective`, `ATG.Cancellation.mixed_tmul_mem`, `ATG.Cancellation.mixed_support_eq`, `ATG.Cancellation.mixed_output_rank`, `ATG.Cancellation.Degenerates.column_rank_le`, `ATG.Cancellation.Degenerates.source_spans`

**[DegRank](ATG/Cancellation/DegRank.lean)** · `Cancellation/thm:main`, `Cancellation/lem:three`, `Cancellation/lem:orbit`

Invertible local approximants suffice and differential rank cannot increase in a limit.

`ATG.Cancellation.LocalAction.sequence_normed`, `ATG.Cancellation.Degenerates.equiv_sequence`, `ATG.Cancellation.LocalEquiv.tangent_rank_le`, `ATG.Cancellation.LocalEquiv.tangent_rank_eq`, `ATG.Cancellation.Degenerates.tangent_rank_le`

**[DegStrict](ATG/Cancellation/DegStrict.lean)** · `Cancellation/thm:main`, `Cancellation/prop:rank`, `Cancellation/cor:strata`

For simple lists with spanning target the rank loss equals the increase of the component count times the dimension of the effect space. A nonincreasing count or a connected target forces projective equivalence.

`ATG.Cancellation.effects_pos`, `ATG.Cancellation.tangent_rank_balance`, `ATG.Cancellation.Degenerates.component_le`, `ATG.Cancellation.Degenerates.rank_drop`, `ATG.Cancellation.Degenerates.strict_components`, `ATG.Cancellation.degeneration_iff_of_component_le`, `ATG.Cancellation.degeneration_iff_of_connected`

**[MultiMaps](ATG/Cancellation/MultiMaps.lean)** · `Cancellation/sec:dimensions`, `Cancellation/prop:dimensions`

The dimensions count input directions lost to the radicals and the common ranges of the three maps.

`ATG.Cancellation.Multi.L`, `ATG.Cancellation.Multi.M`, `ATG.Cancellation.Multi.N`, `ATG.Cancellation.Multi.delta`, `ATG.Cancellation.Multi.h`, `ATG.Cancellation.Multi.common`, `ATG.Cancellation.Multi.z`, `ATG.Cancellation.Multi.effects_eq`, `ATG.Cancellation.Multi.left_ker_iff`, `ATG.Cancellation.Multi.right_ker_iff`, `ATG.Cancellation.Multi.output_ker_iff`, `ATG.Cancellation.Multi.input_dimension`, `ATG.Cancellation.Multi.input_freedom`, `ATG.Cancellation.Multi.output_freedom`

**[MultiPairs](ATG/Cancellation/MultiPairs.lean)** · `Cancellation/sec:dimensions`, `Cancellation/prop:dimensions`

Different directions require both evaluations to vanish. Parallel directions contribute one copy of the intersection of the two input ranges.

`ATG.Cancellation.Multi.block`, `ATG.Cancellation.Multi.value`, `ATG.Cancellation.Multi.value_null`, `ATG.Cancellation.Multi.valueKerEquiv`, `ATG.Cancellation.Multi.value_range`, `ATG.Cancellation.Multi.value_zero`, `ATG.Cancellation.Multi.block_dimension`

**[MultiBlocks](ATG/Cancellation/MultiBlocks.lean)** · `Cancellation/sec:dimensions`, `Cancellation/prop:dimensions`

The two input endomorphisms are determined by the independently chosen pairs of opposite blocks.

`ATG.Cancellation.Multi.diff`, `ATG.Cancellation.Multi.diff_apply`, `ATG.Cancellation.Multi.diff_ker`, `ATG.Cancellation.Multi.count`, `ATG.Cancellation.Multi.entry`, `ATG.Cancellation.Multi.assemble`, `ATG.Cancellation.Multi.entry_assemble`, `ATG.Cancellation.Multi.assemble_entry`, `ATG.Cancellation.Multi.blocks`, `ATG.Cancellation.Multi.blockEquiv`, `ATG.Cancellation.Multi.diff_block`, `ATG.Cancellation.Multi.diff_dimension`

**[MultiStrata](ATG/Cancellation/MultiStrata.lean)** · `Cancellation/thm:main`, `Cancellation/sec:dimensions`, `Cancellation/prop:dimensions`, `Cancellation/eq:diag`, `Cancellation/eq:tangent`, `Cancellation/lem:three`, `Cancellation/cor:strata`

A common value in all three ranges can be chosen on each component for the triple equation. For the differential use the sum of the input ranges intersected with the output range. In both cases there are free parameters on the unused output. Conjugation preserves the dimensions and limits cannot decrease them. The parallel pair count cannot decrease. At equal column rank the same holds for the component count. The two weighted increases add to the rank loss. If both counts agree we get local equivalence.

`ATG.Cancellation.Multi.diagonal_mem`, `ATG.Cancellation.Multi.record`, `ATG.Cancellation.Multi.record_surjective`, `ATG.Cancellation.Multi.record_zero_iff`, `ATG.Cancellation.Multi.tangent_eq`, `ATG.Cancellation.Multi.tangent_parts`, `ATG.Cancellation.Multi.recordEquiv`, `ATG.Cancellation.Multi.outputCount`, `ATG.Cancellation.Multi.product_dimension`, `ATG.Cancellation.Multi.tangent_dimension`, `ATG.Cancellation.Multi.triple`, `ATG.Cancellation.Multi.triple_ker`, `ATG.Cancellation.Multi.triple_apply`, `ATG.Cancellation.Multi.radical_power`, `ATG.Cancellation.Multi.left_radical`, `ATG.Cancellation.Multi.right_radical`, `ATG.Cancellation.Multi.delta_mixed`, `ATG.Cancellation.Multi.project`, `ATG.Cancellation.Multi.projected_input`, `ATG.Cancellation.Multi.projected_common`, `ATG.Cancellation.Multi.tripleRecord`, `ATG.Cancellation.Multi.triple_zero_iff`, `ATG.Cancellation.Multi.triple_surjective`, `ATG.Cancellation.Multi.tripleEquiv`, `ATG.Cancellation.Multi.triple_dimension`, `ATG.Cancellation.Multi.transport`, `ATG.Cancellation.Multi.diff_rank`, `ATG.Cancellation.Multi.triple_rank`, `ATG.Cancellation.Multi.diff_le`, `ATG.Cancellation.Multi.triple_le`, `ATG.Cancellation.Multi.three_le`, `ATG.Cancellation.Multi.three_eq`, `ATG.Cancellation.Multi.pairs`, `ATG.Cancellation.Multi.diag_subset`, `ATG.Cancellation.Multi.count_ge`, `ATG.Cancellation.Multi.simple_iff`, `ATG.Cancellation.Multi.pair_iff`, `ATG.Cancellation.Multi.direction_count`, `ATG.Cancellation.Multi.count_eq_sum`, `ATG.Cancellation.Multi.coeff_pos`, `ATG.Cancellation.Multi.count_le`, `ATG.Cancellation.Multi.source_simple`, `ATG.Cancellation.Multi.components_le`, `ATG.Cancellation.Multi.balance`, `ATG.Cancellation.Multi.drop`, `ATG.Cancellation.Multi.local_of_counts`, `ATG.Cancellation.Multi.proper`, `ATG.Cancellation.Multi.target_simple_local`, `ATG.Cancellation.Multi.simple_spanning`

**[MultiCancel](ATG/Cancellation/MultiCancel.lean)** · `Cancellation/thm:main`, `Cancellation/cor:strata`

At equal column rank, a degeneration between inequivalent projective lists strictly increases at least one count. For a simple target the source becomes simple and only the component count enters the rank drop.

`ATG.Cancellation.Multi.projective_iff_of_counts`, `ATG.Cancellation.Multi.strict_of_not_projective`, `ATG.Cancellation.Multi.strict_simple_target`, `ATG.Cancellation.Multi.projective_iff_of_simple_target`

**[MultiEquations](ATG/Cancellation/MultiEquations.lean)** · `Cancellation/sec:dimensions`, `Cancellation/eq:tangent`, `Cancellation/eq:diag`, `Cancellation/prop:dimensions`, `Cancellation/prop:rank`, `Cancellation/lem:three`, `Cancellation/lem:lift`, `Cancellation/cor:strata`

The difference kernel equals the adjoint space. Both cross-block evaluations vanish in a triple. Diagonal placement realizes adjoint pairs independently and the dimension formula specializes to the simple spanning case. At equal column rank, subtracting kernel dimensions gives the loss of differential rank.

`ATG.Cancellation.Multi.adjoint_iff`, `ATG.Cancellation.Multi.triple_iff`, `ATG.Cancellation.Multi.triple_cross`, `ATG.Cancellation.Multi.simple_formula`, `ATG.Cancellation.Multi.rank_difference`, `ATG.Cancellation.Multi.simple_difference`, `ATG.Cancellation.Multi.diagonal_adjoint`, `ATG.Cancellation.Multi.adjointEquiv`

### Products of configurations on lines

**[Digits](ATG/Cancellation/Digits.lean)** · `Cancellation/sec:prod`, `Cancellation/cor:prod`

Finite digit sets can have unrelated sizes. Products of the spanning letters span the full tensor space.

`ATG.Cancellation.Plane`, `ATG.Cancellation.WordSpace`, `ATG.Cancellation.Digits`, `ATG.Cancellation.words`, `ATG.Cancellation.insertDigit`, `ATG.Cancellation.insertDigit_letter`, `ATG.Cancellation.plane_pair`, `ATG.Cancellation.third_letter`, `ATG.Cancellation.letters_span`, `ATG.Cancellation.words_span`

**[VectorTest](ATG/Cancellation/VectorTest.lean)** · `Cancellation/sec:prod`, `Cancellation/cor:prod`

Products of functionals test nonzero words, distinct directions and constraints on three collinear words.

`ATG.Cancellation.letter_test`, `ATG.Cancellation.word_test`, `ATG.Cancellation.words_simple`, `ATG.Cancellation.one_difference`, `ATG.Cancellation.insertDigit_injective`

**[WordConnected](ATG/Cancellation/WordConnected.lean)** · `Cancellation/cor:prod`, `Cancellation/lem:components`

A single endomorphism sends each word vector to a scalar multiple of itself. The scalar may be zero. A third point on each fiber identifies these scalars. Single-coordinate updates then make the entire eigenvalue list constant, also after reindexing.

`ATG.Cancellation.word_eigenvalue`, `ATG.Cancellation.word_update_equal`, `ATG.Cancellation.word_constant`, `ATG.Cancellation.words_connected_reindex`, `ATG.Cancellation.words_connected`

**[Fibers](ATG/Cancellation/Fibers.lean)** · `Cancellation/cor:prod`, `Cancellation/rem:multiplicity`

A pair differing in one position determines the whole fiber as its collinear word set. Three different collinear words can differ in only one position.

`ATG.Cancellation.Axis`, `ATG.Cancellation.axis_update`, `ATG.Cancellation.Axis.eq_update`, `ATG.Cancellation.Axis.ne`, `ATG.Cancellation.Axis.unique`, `ATG.Cancellation.choose_on_axis`, `ATG.Cancellation.OnLine`, `ATG.Cancellation.line_axis`, `ATG.Cancellation.line_iff_axis`

**[AxisTransport](ATG/Cancellation/AxisTransport.lean)** · `Cancellation/cor:prod`, `Cancellation/rem:multiplicity`

The lines through one word give a permutation of the digit positions. Restriction to each line yields the corresponding projective equivalence of the letter lists.

`ATG.Cancellation.Matches`, `ATG.Cancellation.Matches.inverse`, `ATG.Cancellation.Matches.line`, `ATG.Cancellation.Matches.axis`, `ATG.Cancellation.Matches.axes`, `ATG.Cancellation.SameLine`, `ATG.Cancellation.Matches.factor`, `ATG.Cancellation.recover_factors`

**[LineCounts](ATG/Cancellation/LineCounts.lean)** · `Cancellation/rem:multiplicity`

Only maximal collinear sets of at least three words are counted. For a type of size k each such line is represented by k choices of base word and a unique digit. The count gives the exact quotient sk/M.

`ATG.Cancellation.axes_eq`, `ATG.Cancellation.line_count`, `ATG.Cancellation.digit_multiplicity`

**[Product](ATG/Cancellation/Product.lean)** · `Cancellation/cor:prod`

Both products use one finite position set D. The bijection τ of word sets is fixed arbitrarily. The matching permutation p of D is then obtained from the maximal lines. Permuting positions and tensoring the letter maps gives the converse and the invertible characterization.

`ATG.Cancellation.match_of_factors`, `ATG.Cancellation.product_iff`, `ATG.Cancellation.words_reindex_simple`, `ATG.Cancellation.words_reindex_span`, `ATG.Cancellation.product_local_iff`

**[ProductDegeneration](ATG/Cancellation/ProductDegeneration.lean)** · `Cancellation/cor:prod`

For nonzero finite-dimensional catalysts, the one-term degeneration criterion is exactly the existence of a matching of projective digit types.

`ATG.Cancellation.product_degeneration_iff`

**[ProductLines](ATG/Cancellation/ProductLines.lean)** · `Cancellation/sec:prod`, `Cancellation/cor:prod`, `Cancellation/rem:multiplicity`

A word line is maximal among collinear sets of words and contains three distinct words. Such sets are exactly the fibers. An injective linear realization of a given type on a fiber is equivalent to projective matching of its letters. Counting these sets gives the digit multiplicity and bare equivalence is exactly digit matching.

`ATG.Cancellation.CollinearWords`, `ATG.Cancellation.MaximalWordLine`, `ATG.Cancellation.WordLineType`, `ATG.Cancellation.axisEquiv`, `ATG.Cancellation.axis_collinear`, `ATG.Cancellation.maximal_word_line_iff`, `ATG.Cancellation.axis_type_iff`, `ATG.Cancellation.typed_lines`, `ATG.Cancellation.product_bare_iff`

### Diagonal catalysts and the role of central projections

**[GhzScaled](ATG/Cancellation/GhzScaled.lean)** · `Cancellation/sec:det`, `Cancellation/lem:determinant`, `Cancellation/eq:scaled`

Rescale one input, permute both inputs and use the common output map. The scales may vanish at intermediate stages.

`ATG.Cancellation.columnMap`, `ATG.Cancellation.columnMap_sum`, `ATG.Cancellation.degenerates_of_scaled`

**[GhzSlice](ATG/Cancellation/GhzSlice.lean)** · `Cancellation/sec:det`, `Cancellation/lem:determinant`, `Cancellation/eq:detlimit`

Contraction gives a diagonal matrix between unrestricted input matrices. Its determinant separates the input factor and all column evaluations.

`ATG.Cancellation.Slices.inputMatrix`, `ATG.Cancellation.Slices.contract`, `ATG.Cancellation.Slices.contract_labelled`, `ATG.Cancellation.Slices.contract_image`, `ATG.Cancellation.Slices.det_image`, `ATG.Cancellation.Slices.det_limit`

**[GhzFactors](ATG/Cancellation/GhzFactors.lean)** · `Cancellation/lem:determinant`, `Cancellation/eq:detlimit`

Normalize by a common functional and separate the distinct points by one second functional. Root multiplicities give a permutation even with repeated points and uniform powers.

`ATG.Cancellation.Slices.product_roots`, `ATG.Cancellation.Slices.perm_of_products`, `ATG.Cancellation.Slices.perm_of_normalized`, `ATG.Cancellation.Slices.perm_of_cross`

**[GhzRank](ATG/Cancellation/GhzRank.lean)** · `Cancellation/lem:determinant`

Independence survives near an independent limit. This bounds the rank of every sublist.

`ATG.Cancellation.finrank_span_limit_le`, `ATG.Cancellation.finrank_range_limit_le`, `ATG.Cancellation.rank_le_of_scaled`

**[GhzDet](ATG/Cancellation/GhzDet.lean)** · `Cancellation/sec:det`, `Cancellation/lem:determinant`, `Cancellation/eq:scaled`, `Cancellation/eq:detlimit`, `Cancellation/cor:dot`

A single subsequence of normalized columns and cross multiplication remove the determinant factor. Only target columns need be nonzero. The rank bounds use one permutation for all subsets.

`ATG.Cancellation.Slices.cross_limit`, `ATG.Cancellation.Slices.normalized_subseq`, `ATG.Cancellation.Slices.scaled_of_products`, `ATG.Cancellation.labelled_degenerates_iff`, `ATG.Cancellation.rank_of_degenerates`, `ATG.Cancellation.dependent_of_degenerates`

**[GhzCopies](ATG/Cancellation/GhzCopies.lean)** · `Cancellation/sec:question`, `Cancellation/lem:copies`, `Cancellation/thm:divisor`

A fixed change of coordinates identifies a diagonal catalyst with copies in separate output summands and transports degenerations both ways.

`ATG.Cancellation.Degenerates.transport`, `ATG.Cancellation.ghz`, `ATG.Cancellation.copies`, `ATG.Cancellation.Simple.copies`, `ATG.Cancellation.reorder`, `ATG.Cancellation.mixed_ghz`, `ATG.Cancellation.mixed_ghz_iff`

**[GhzDot](ATG/Cancellation/GhzDot.lean)** · `Cancellation/lem:copies`, `Cancellation/cor:dot`, `Cancellation/thm:divisor`

One diagonal copy gives the bare criterion. A positive uniform repetition in the same output cancels by root multiplicities. Each dot product is complex bilinear.

`ATG.Cancellation.ghz_ne_zero`, `ATG.Cancellation.mixed_ghz_one_iff`, `ATG.Cancellation.repeated`, `ATG.Cancellation.repeated_iff`, `ATG.Cancellation.ghzDot`, `ATG.Cancellation.ghzDot_ne_zero`, `ATG.Cancellation.reorderDot`, `ATG.Cancellation.mixed_ghzDot`, `ATG.Cancellation.mixed_ghzDot_iff`

**[GhzTypes](ATG/Cancellation/GhzTypes.lean)** · `Cancellation/sec:divisor`, `Cancellation/prop:split`

A split chooses one part in each block. A bijection matches its length and the complementary length to target circuits.

`ATG.Cancellation.GHZ.Packing`

**[GhzPresentation](ATG/Cancellation/GhzPresentation.lean)** · `Cancellation/sec:divisor`, `Cancellation/lem:present`, `Cancellation/prop:split`

Realize full column lists by a quotient with the specified kernel. Maps preserving the relations descend, and prescribed fiber sizes are realized by a partition.

`ATG.Cancellation.GHZ.count`, `ATG.Cancellation.GHZ.count_surj`, `ATG.Cancellation.GHZ.partition_exists`, `ATG.Cancellation.GHZ.pull`, `ATG.Cancellation.GHZ.pull_injective`, `ATG.Cancellation.GHZ.blockMap`, `ATG.Cancellation.GHZ.blockMap_apply`, `ATG.Cancellation.GHZ.blockMap_injective`, `ATG.Cancellation.GHZ.blockMap_range`, `ATG.Cancellation.GHZ.combine`, `ATG.Cancellation.GHZ.combine_single`, `ATG.Cancellation.GHZ.combine_span`, `ATG.Cancellation.GHZ.realize`, `ATG.Cancellation.GHZ.descend`

**[GhzRelations](ATG/Cancellation/GhzRelations.lean)** · `Cancellation/lem:present`, `Cancellation/prop:split`

Block coefficients are constant on three parts and sum to zero there. Circuit coefficients are constant per circuit. Small supports give simplicity, and dependent target sets contain entire circuits.

`ATG.Cancellation.GHZ.Blocks`, `ATG.Cancellation.GHZ.Circuits`, `ATG.Cancellation.GHZ.count_le`, `ATG.Cancellation.GHZ.count_two`, `ATG.Cancellation.GHZ.simple_of_small`, `ATG.Cancellation.GHZ.Circuits.simple`, `ATG.Cancellation.GHZ.Blocks.simple`, `ATG.Cancellation.GHZ.dependent_iff`, `ATG.Cancellation.GHZ.Blocks.dependent`, `ATG.Cancellation.GHZ.Circuits.contains`

**[GhzComponents](ATG/Cancellation/GhzComponents.lean)** · `Cancellation/lem:present`, `Cancellation/lem:components`

A multiplier descends exactly when it preserves the relations. The dimensions of these lists are the block and circuit counts.

`ATG.Cancellation.GHZ.multiplier_iff`, `ATG.Cancellation.GHZ.Circuits.components`, `ATG.Cancellation.GHZ.triple_constant`, `ATG.Cancellation.GHZ.Blocks.components`

**[GhzRepeat](ATG/Cancellation/GhzRepeat.lean)** · `Cancellation/lem:copies`, `Cancellation/prop:split`

In separate summands the relations and fiber lengths are exactly those of repeated blocks and circuits.

`ATG.Cancellation.GHZ.repeatBlock`, `ATG.Cancellation.GHZ.repeatCircuit`, `ATG.Cancellation.GHZ.count_repeatBlock`, `ATG.Cancellation.GHZ.count_repeatCircuit`, `ATG.Cancellation.GHZ.combine_copies`, `ATG.Cancellation.GHZ.span_copies`, `ATG.Cancellation.GHZ.Blocks.repeat`, `ATG.Cancellation.GHZ.Circuits.repeat`

**[GhzRoute](ATG/Cancellation/GhzRoute.lean)** · `Cancellation/prop:split`

Pairing parts by cardinalities gives a label permutation and conversely.

`ATG.Cancellation.GHZ.route`, `ATG.Cancellation.GHZ.count_block`, `ATG.Cancellation.GHZ.count_route`, `ATG.Cancellation.GHZ.route_iff`

**[GhzNecessity](ATG/Cancellation/GhzNecessity.lean)** · `Cancellation/prop:split`, `Cancellation/fig:split`

Each part complement contains a target circuit. Empty common intersection forces two distinct circuits. Exhausting the total count forbids crossing between blocks.

`ATG.Cancellation.GHZ.two_fibers`, `ATG.Cancellation.GHZ.assign_fibers`, `ATG.Cancellation.GHZ.part_assignment`, `ATG.Cancellation.GHZ.three_to_two`, `ATG.Cancellation.GHZ.three_split`, `ATG.Cancellation.GHZ.packing_of_deg`

**[GhzSufficiency](ATG/Cancellation/GhzSufficiency.lean)** · `Cancellation/prop:split`, `Cancellation/eq:scaled`

The two displayed coefficient maps preserve the required relations. One common parameter and scales on three parts give all target columns at once.

`ATG.Cancellation.GHZ.project`, `ATG.Cancellation.GHZ.adjust`, `ATG.Cancellation.GHZ.adjust_eq`, `ATG.Cancellation.GHZ.project_single`, `ATG.Cancellation.GHZ.adjust_single`, `ATG.Cancellation.GHZ.Circuits.reindex`, `ATG.Cancellation.GHZ.split_maps`, `ATG.Cancellation.GHZ.deg_of_packing`

**[GhzSizes](ATG/Cancellation/GhzSizes.lean)** · `Cancellation/sec:divisor`, `Cancellation/thm:divisor`, `Cancellation/lem:present`

The paper index is one plus the finite index. The part sizes, circuit lengths, total label count, ambient dimension and numbers of components hold for every prescribed divisor at least two.

`ATG.Cancellation.GHZ.BlockIdx`, `ATG.Cancellation.GHZ.CircuitIdx`, `ATG.Cancellation.GHZ.parts`, `ATG.Cancellation.GHZ.lengths`, `ATG.Cancellation.GHZ.card_blocks`, `ATG.Cancellation.GHZ.card_circuits`, `ATG.Cancellation.GHZ.parts_pos`, `ATG.Cancellation.GHZ.parts_pair`, `ATG.Cancellation.GHZ.lengths_bound`, `ATG.Cancellation.GHZ.lengths_min`, `ATG.Cancellation.GHZ.parts_sum`, `ATG.Cancellation.GHZ.lengths_sum`, `ATG.Cancellation.GHZ.double_sum`, `ATG.Cancellation.GHZ.parts_total`, `ATG.Cancellation.GHZ.lengths_total`, `ATG.Cancellation.GHZ.parts_rank_total`, `ATG.Cancellation.GHZ.lengths_rank_total`

**[GhzPackUtil](ATG/Cancellation/GhzPackUtil.lean)** · `Cancellation/lem:counting`, `Cancellation/lem:weight`

Summation by parts gives the weighted second difference identity for arbitrary integer tests. Indicators yield a bijection at every length.

`ATG.Cancellation.GHZ.tent`, `ATG.Cancellation.GHZ.tent_le`, `ATG.Cancellation.GHZ.secondDiff`, `ATG.Cancellation.GHZ.endpointDiff`, `ATG.Cancellation.GHZ.tent_second`, `ATG.Cancellation.GHZ.tent_endpoint`, `ATG.Cancellation.GHZ.boundary`, `ATG.Cancellation.GHZ.weighted_step`, `ATG.Cancellation.GHZ.sum_middle`, `ATG.Cancellation.GHZ.weighted_second`, `ATG.Cancellation.GHZ.sum_threshold`, `ATG.Cancellation.GHZ.match_by_sums`

**[GhzPacking](ATG/Cancellation/GhzPacking.lean)** · `Cancellation/lem:counting`, `Cancellation/lem:weight`, `Cancellation/thm:divisor`

The tent weights force exactly q/m unequal splits at the central row whenever q copies match. The explicit schedule for a multiple of the divisor satisfies the entire target multiset.

`ATG.Cancellation.GHZ.splitLengths`, `ATG.Cancellation.GHZ.discrepancy`, `ATG.Cancellation.GHZ.shifted`, `ATG.Cancellation.GHZ.equal_split`, `ATG.Cancellation.GHZ.ordinary_split`, `ATG.Cancellation.GHZ.central_split`, `ATG.Cancellation.GHZ.allowed_split`, `ATG.Cancellation.GHZ.discrepancy_one`, `ATG.Cancellation.GHZ.discrepancy_zero`, `ATG.Cancellation.GHZ.discrepancy_sum`, `ATG.Cancellation.GHZ.weightTest`, `ATG.Cancellation.GHZ.weight_discrepancy`, `ATG.Cancellation.GHZ.central_count`, `ATG.Cancellation.GHZ.switches`, `ATG.Cancellation.GHZ.switches_le`, `ATG.Cancellation.GHZ.schedule`, `ATG.Cancellation.GHZ.schedule_count`, `ATG.Cancellation.GHZ.schedule_discrepancy`, `ATG.Cancellation.GHZ.schedule_exact`, `ATG.Cancellation.GHZ.packing_iff`

**[GhzDivisor](ATG/Cancellation/GhzDivisor.lean)** · `Cancellation/prop:split`, `Cancellation/thm:divisor`, `Cancellation/sec:divisor`

Choose the same simple spanning pair before quantifying over every diagonal size and every positive dot-product width. The conclusion gives the numerical format, component counts, bare obstruction and success, failure and success at the three specified sizes.

`ATG.Cancellation.GHZ.split_iff`, `ATG.Cancellation.GHZ.ghz_split_iff`, `ATG.Cancellation.GHZ.divisor`, `ATG.Cancellation.GHZ.standard_divisor`, `ATG.Cancellation.GHZ.nonmonotone`

**[GhzThirty](ATG/Cancellation/GhzThirty.lean)** · `Cancellation/ex:thirty`, `Cancellation/thm:divisor`, `Cancellation/sec:question`

The three rows give parts, equal and unequal splits, and the target pair. A fixed pair of thirty-column configurations in dimension twenty-four has the full parity criterion.

`ATG.Cancellation.GHZ.tableRow`, `ATG.Cancellation.GHZ.table_thirty`, `ATG.Cancellation.GHZ.thirty`

**[GhzMoving](ATG/Cancellation/GhzMoving.lean)** · `Cancellation/sec:central`, `Cancellation/lem:lift`

When every convergent subsequence from moving subspaces has limit in a fixed subspace of the same dimension, any vector of that subspace can be approximated.

`ATG.Cancellation.Moving.Upper`, `ATG.Cancellation.Moving.Upper.estimate`, `ATG.Cancellation.Moving.Upper.lift`

**[GhzCorrect](ATG/Cancellation/GhzCorrect.lean)** · `Cancellation/lem:lift`

Minimizing the idempotence defect on a compact invariant set gives true idempotents converging to a prescribed projection.

`ATG.Cancellation.Moving.err`, `ATG.Cancellation.Moving.step`, `ATG.Cancellation.Moving.err_step`, `ATG.Cancellation.Moving.correct`, `ATG.Cancellation.Moving.Upper.idempotent`

**[GhzCenter](ATG/Cancellation/GhzCenter.lean)** · `Cancellation/sec:central`, `Cancellation/lem:lift`

The commuting adjoint pairs form a unital algebra. After passing to the limit in the adjoint equations, lift test pairs to pass to the central equations.

`ATG.Cancellation.Moving.Pair`, `ATG.Cancellation.Moving.adj`, `ATG.Cancellation.Moving.center`, `ATG.Cancellation.Moving.one_mem`, `ATG.Cancellation.Moving.center_mul`, `ATG.Cancellation.Moving.center_step`, `ATG.Cancellation.Moving.central_left`, `ATG.Cancellation.Moving.Converges`, `ATG.Cancellation.Moving.Converges.adj_upper`, `ATG.Cancellation.Moving.Converges.center_upper`

**[GhzConjugate](ATG/Cancellation/GhzConjugate.lean)** · `Cancellation/lem:lift`

Local equivalence transports adjoints and their center by conjugation. Both subspaces agree at the two simple endpoints.

`ATG.Cancellation.Moving.conjugate`, `ATG.Cancellation.Moving.conjugate_mul`, `ATG.Cancellation.Moving.conjugate_adj`, `ATG.Cancellation.Moving.conjugate_center`, `ATG.Cancellation.Moving.dim_conjugate`, `ATG.Cancellation.Moving.adj_mixed_le`, `ATG.Cancellation.Moving.endpoints`

**[GhzLabel](ATG/Cancellation/GhzLabel.lean)** · `Cancellation/lem:lift`, `Cancellation/lem:frames`

For a concise catalyst the input blocks really are diagonal. Orthogonal idempotents with nonzero first components then select a permutation of the labels under the central projection hypothesis.

`ATG.Cancellation.Moving.mark`, `ATG.Cancellation.Moving.mark_squared`, `ATG.Cancellation.Moving.mark_orthogonal`, `ATG.Cancellation.Moving.mark_ne_zero`, `ATG.Cancellation.Moving.block_left`, `ATG.Cancellation.Moving.block_right`, `ATG.Cancellation.Moving.mark_mem`, `ATG.Cancellation.Moving.matching`

**[GhzLift](ATG/Cancellation/GhzLift.lean)** · `Cancellation/lem:lift`

The approximating projections have nonzero first components eventually. Products at distinct labels vanish because small idempotents are zero.

`ATG.Cancellation.Moving.fix_pair`, `ATG.Cancellation.Moving.small_idempotent`, `ATG.Cancellation.Moving.lift_marks`

**[GhzSequence](ATG/Cancellation/GhzSequence.lean)** · `Cancellation/lem:frames`

Invertible approximants converge on inputs which themselves converge, including inputs acted on by the lifted projections.

`ATG.Cancellation.Moving.sequence`, `ATG.Cancellation.Moving.weak_sequence`

**[GhzMarkImage](ATG/Cancellation/GhzMarkImage.lean)** · `Cancellation/lem:frames`, `Cancellation/eq:frames`

After a permutation, applying the projection to the first input gives an output in the common image of the corresponding source column tensored with the full auxiliary space.

`ATG.Cancellation.Moving.marked_image`

**[GhzLiftFrames](ATG/Cancellation/GhzLiftFrames.lean)** · `Cancellation/lem:frames`, `Cancellation/eq:frames`

Pass to one subsequence fixing the permutation. Conciseness gives spanning values for constructing the endomorphisms on the auxiliary space.

`ATG.Cancellation.Moving.extend_values`, `ATG.Cancellation.Moving.frames`

**[GhzWeak](ATG/Cancellation/GhzWeak.lean)** · `Cancellation/eq:frames`, `Cancellation/thm:central`

Finite-dimensional scalar tests imply convergence in a coordinate model. Inversion near the identity preserves convergence.

`ATG.Cancellation.FrameLimit`, `ATG.Cancellation.FrameLimit.map`, `ATG.Cancellation.FrameLimit.tendsto`, `ATG.Cancellation.FrameLimit.pointwise`, `ATG.Cancellation.FrameLimit.eval`, `ATG.Cancellation.FrameLimit.comp`, `ATG.Cancellation.FrameLimit.correction`

**[GhzFrames](ATG/Cancellation/GhzFrames.lean)** · `Cancellation/eq:frames`, `Cancellation/thm:central`

A basis of target columns supplies a moving frame. Its eventual invertibility gives a corresponding source basis and exact transition equations.

`ATG.Cancellation.frameCoord`, `ATG.Cancellation.frameCoord_tmul`, `ATG.Cancellation.frameMap`, `ATG.Cancellation.frameMap_apply`, `ATG.Cancellation.frameMap_id`, `ATG.Cancellation.frameMap_limit`, `ATG.Cancellation.frameMap_dual`, `ATG.Cancellation.frameMap_coord`, `ATG.Cancellation.frameMap_nonzero`, `ATG.Cancellation.frame_transitions`

**[GhzRecover](ATG/Cancellation/GhzRecover.lean)** · `Cancellation/eq:frames`, `Cancellation/thm:central`

Normalize at the basis labels, choose one functional and take limits of coordinate ratios. Only the target needs to span.

`ATG.Cancellation.frame_ratios`, `ATG.Cancellation.frame_rescaled`, `ATG.Cancellation.labelled_of_frames`

**[GhzBoundary](ATG/Cancellation/GhzBoundary.lean)** · `Cancellation/sec:central`, `Cancellation/thm:central`

For concise nonzero catalysts the projection condition concerns central idempotents of the left adjoint algebra. Both endpoints are simple and only the target needs to span. Conversely every bare degeneration to nonzero columns lifts by the scaled-column criterion.

`ATG.Cancellation.centralProj_iff_commute`, `ATG.Cancellation.mixedColumn`, `ATG.Cancellation.mixedColumn_sum`, `ATG.Cancellation.mixed_degenerates_of_labelled`, `ATG.Cancellation.mixed_iff_labelled_of_central`

**[GhzDetails](ATG/Cancellation/GhzDetails.lean)** · `Cancellation/sec:divisor`, `Cancellation/lem:present`, `Cancellation/prop:split`, `Cancellation/fig:split`

Realize both lists at the same dimension for any admissible sizes. The target circuits are exactly the minimal dependent sets. Two test relations detect the constant multipliers of a source block. For the three complements, the circuit in the box is the entire chosen part or the union of the other parts. Among the columns of the chosen part the adjustment adds a sum only at its representative.

`ATG.Cancellation.GHZ.present_lists`, `ATG.Cancellation.GHZ.Circuits.dependent_iff_contains`, `ATG.Cancellation.GHZ.Circuits.minimal_iff`, `ATG.Cancellation.GHZ.Blocks.test_multiplier`, `ATG.Cancellation.GHZ.Blocks.eq_by_tests`, `ATG.Cancellation.GHZ.contained_circuit`, `ATG.Cancellation.GHZ.adjust_chosen`, `ATG.Cancellation.GHZ.representative_offset`, `ATG.Cancellation.GHZ.other_chosen_offset`

**[GhzFrameBasis](ATG/Cancellation/GhzFrameBasis.lean)** · `Cancellation/thm:central`, `Cancellation/eq:frames`

The source columns at the basis indices form a basis. The total maps and all basis blocks are eventually invertible. The correction gives both inverse identities, and the final scaling map has the prescribed basis values with eventually nonzero denominators.

`ATG.Cancellation.frameMap_basis`, `ATG.Cancellation.frameMap_bijective_blocks`, `ATG.Cancellation.frameMap_eventually`, `ATG.Cancellation.frame_scale_basis`, `ATG.Cancellation.frame_denominator`

**[GhzCounting](ATG/Cancellation/GhzCounting.lean)** · `Cancellation/sec:divisor`, `Cancellation/lem:weight`, `Cancellation/lem:counting`, `Cancellation/ex:thirty`

The tent has unit boundary coefficients. Compute the weight lost relative to equal splits and the full identity for a prescribed schedule. In the example, fours occur in pairs on the source and once per target copy. The two-copy schedule uses both entries in every row and gives the stated multiset twice.

`ATG.Cancellation.GHZ.part_short`, `ATG.Cancellation.GHZ.dimension_arithmetic`, `ATG.Cancellation.GHZ.tent_edges`, `ATG.Cancellation.GHZ.unequal_change`, `ATG.Cancellation.GHZ.target_change`, `ATG.Cancellation.GHZ.prescribed_count`, `ATG.Cancellation.GHZ.four_pairs`, `ATG.Cancellation.GHZ.thirty_lengths`, `ATG.Cancellation.GHZ.four_count`, `ATG.Cancellation.GHZ.thirty_schedule`, `ATG.Cancellation.GHZ.thirty_supplied`

**[GhzLiftDetails](ATG/Cancellation/GhzLiftDetails.lean)** · `Cancellation/sec:central`, `Cancellation/lem:lift`, `Cancellation/lem:frames`, `Cancellation/eq:frames`, `Cancellation/sec:question`, `Cancellation/lem:determinant`, `Cancellation/eq:scaled`

Ordinary convergence is equivalent to convergence on all coordinate tests for the same sequence. Use an inverse bound on the subspace projections and the invariant compact set for correction. With the fixed matching, the block formula on chosen inputs and a basis of output values give the frame limit.

`ATG.Cancellation.FrameLimit.iff_tendsto`, `ATG.Cancellation.degenerates_iff_tendsto`, `ATG.Cancellation.labelled_scaled_tendsto_iff`, `ATG.Cancellation.Moving.Upper.projection_norm`, `ATG.Cancellation.Moving.Upper.projection_inverse`, `ATG.Cancellation.Moving.stable_correction`, `ATG.Cancellation.Moving.basis_from_values`, `ATG.Cancellation.Moving.upper_of_limit`, `ATG.Cancellation.Moving.lift_of_limit`, `ATG.Cancellation.Moving.marked_formula`, `ATG.Cancellation.Moving.block_limits`, `ATG.Cancellation.Moving.block_frames`
