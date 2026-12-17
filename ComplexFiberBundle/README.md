# Connections, metrics and Higgs fields on complex fiber bundles

Nianzi Li and Mao Sheng · [arXiv:2602.13838](https://arxiv.org/abs/2602.13838)

[Main results](#main-results) · [Index of results](#index-of-results) · [Building and importing](#building-and-importing)

## Main results

| Manuscript | Result | Lean declaration |
| --- | --- | --- |
| Theorem 3.5 | The Dolbeault representative of the Atiyah class and its relation to mixed curvature for a relatively holomorphic connection. | [`theorem_3_5_fullDolbeault`](ComplexFiberBundle/Geometry/AtiyahClass/FullDolbeaultComparison.lean#L110) |
| Theorem 3.21 | The nonlinear Riemann–Hilbert equivalence between complete flat holomorphic bundles over a connected base and holomorphic actions of its fundamental group. | [`holomorphicRiemannHilbert`](ComplexFiberBundle/Geometry/FlatBundles/HolomorphicRiemannHilbert.lean#L84) |
| Corollary 3.24 | A Weil criterion for holomorphic connections over a compact Riemann surface in terms of degrees of indecomposable summands of the adjoint bundle and a torsion condition on the characteristic class. | [`weilCriterion`](ComplexFiberBundle/Geometry/WeilCriterion/WeilCriterion.lean#L133) |
| Proposition 5.22 | A faithful functor from flat bundles with reductive presentations of Kähler type to nonlinear Higgs objects, using harmonic metrics. | [`nonlinearHodgeFunctor`](ComplexFiberBundle/Geometry/HarmonicMetrics/FaithfulHiggsFunctor.lean#L80) |
| Theorem 6.32 | Twisted Simpson identities for rank-one and semisimple nonabelian Hodge variations over smooth projective families of curves of genus at least two. | [`harmonicityOfNonabelianHodgeVariation`](ComplexFiberBundle/Geometry/HodgeVariation/HarmonicityOfNonabelianHodgeVariation.lean#L26) |

For the semisimple part of Theorem 6.32, [`EnergyMetricTwist`](ComplexFiberBundle/Geometry/HodgeVariation/RelativeLeviTwist.lean#L41) specifies the inputs on the smooth loci, including the fixed-curve correspondence, compatible charts, normalized slices and the Hitchin potential.

## Index of results

The links below point to the Lean declarations for the numbered theorems, propositions, lemmas, corollaries and examples in each section.

### 1. Introduction

| Manuscript | Lean declaration |
| --- | --- |
| Theorem 1.3 | [`theorem_3_5_fullDolbeault`](ComplexFiberBundle/Geometry/AtiyahClass/FullDolbeaultComparison.lean#L110) |
| Corollary 1.5 | [`weilCriterion`](ComplexFiberBundle/Geometry/WeilCriterion/WeilCriterion.lean#L133) |
| Theorem 1.8 | [`holomorphicRiemannHilbert`](ComplexFiberBundle/Geometry/FlatBundles/HolomorphicRiemannHilbert.lean#L84) |
| Theorem 1.11 | [`nonlinearHodgeFunctor`](ComplexFiberBundle/Geometry/HarmonicMetrics/FaithfulHiggsFunctor.lean#L80) |
| Proposition 1.12 | [`uniquenessOfChernConnection`](ComplexFiberBundle/Geometry/ChernConnections/UniquenessOfChernConnection.lean#L1210) |
| Proposition 1.14 | [`donaldsonCorlette`](ComplexFiberBundle/Analysis/HarmonicMaps/DonaldsonCorlette.lean#L81)<br>[`nonlinearHiggsCorrespondence`](ComplexFiberBundle/Geometry/HarmonicMetrics/NonlinearHiggsCorrespondence.lean#L146) |
| Theorem 1.16 | [`harmonicityOfNonabelianHodgeVariation`](ComplexFiberBundle/Geometry/HodgeVariation/HarmonicityOfNonabelianHodgeVariation.lean#L26) |

### 2. Preliminaries

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 2.2 | [`existsUniqueFiberwiseComplexStructure`](ComplexFiberBundle/Geometry/ComplexBundles/IsotrivialComplexStructure.lean#L602) |
| Lemma 2.4 | [`dolbeaultAffineSpace`](ComplexFiberBundle/Geometry/DolbeaultOperators/DolbeaultAffineSpace.lean#L1031) |
| Proposition 2.6 | [`canonicalEquivalence`](ComplexFiberBundle/Geometry/DolbeaultOperators/DolbeaultSplittingEquivalence.lean#L834) |
| Lemma 2.7 | [`dolbeault_curvature_criterion`](ComplexFiberBundle/Geometry/DolbeaultOperators/IntegrabilityByCurvature.lean#L1452) |
| Lemma 2.8 | [`matrixFormJ`](ComplexFiberBundle/Geometry/ComplexBundles/ComplexStructureMatrix.lean#L642) |
| Lemma 2.9 | [`lemma29`](ComplexFiberBundle/Geometry/DolbeaultOperators/LiftingInFiberCoordinates.lean#L1425) |
| Corollary 2.10 | [`corollary_2_10_global`](ComplexFiberBundle/Geometry/DolbeaultOperators/ConnectionIntegrabilityCriterion.lean#L1327) |
| Example 2.11 | [`flatRealNonintegrableDbar`](ComplexFiberBundle/Geometry/DolbeaultOperators/FlatRealNonintegrableDolbeault.lean#L511) |
| Lemma 2.12 | [`liftableDolbeaultTorsor`](ComplexFiberBundle/Geometry/DolbeaultOperators/LiftableDolbeaultTorsor.lean#L433) |
| Lemma 2.14 | [`lemma214_inducedPureConnection`](ComplexFiberBundle/Geometry/HolomorphicConnections/InducedPureConnection.lean#L326) |
| Lemma 2.15 | [`globalMixedCurvature`](ComplexFiberBundle/Geometry/HolomorphicConnections/RelativeHolomorphicityAndCurvature.lean#L1223) |
| Example 2.17 | [`example217`](ComplexFiberBundle/Geometry/ComplexBundles/VectorBundleDolbeaultLift.lean#L1169) |
| Lemma 2.18 | [`lemma218`](ComplexFiberBundle/Geometry/HolomorphicConnections/RelativeHolomorphicAffineSpace.lean#L973) |
| Corollary 2.19 | [`corollary219`](ComplexFiberBundle/Geometry/HolomorphicConnections/RelativeLiftingTorsors.lean#L607) |
| Lemma 2.20 | [`lemma220`](ComplexFiberBundle/Geometry/HolomorphicConnections/MixedCurvatureCoordinateChange.lean#L53) |
| Proposition 2.21 | [`mixedCurvatureClass_independent`](ComplexFiberBundle/Geometry/HolomorphicConnections/IndependenceOfMixedClass.lean#L23) |
| Proposition 2.22 | [`proposition222`](ComplexFiberBundle/Cohomology/KodairaSpencer/KodairaSpencerRepresentative.lean#L721) |
| Corollary 2.23 | [`corollary223`](ComplexFiberBundle/Cohomology/KodairaSpencer/VanishingKodairaSpencerClass.lean#L518) |
| Proposition 2.24 | [`existenceOfFiberwiseHolomorphicConnections`](ComplexFiberBundle/Geometry/HolomorphicConnections/ExistenceOfFiberwiseHolomorphicConnections.lean#L37) |
| Proposition 2.27 | [`proposition227`](ComplexFiberBundle/Geometry/HolomorphicConnections/DolbeaultCurvatureClass.lean#L22) |
| Lemma 2.28 | [`lemma228`](ComplexFiberBundle/Geometry/AssociatedBundles/AdjointSheafAction.lean#L1202) |
| Lemma 2.30 | [`lemma230`](ComplexFiberBundle/Geometry/AssociatedBundles/RelativeHolomorphicityOfAssociatedLifts.lean#L506) |
| Lemma 2.31 | [`lemma231`](ComplexFiberBundle/Geometry/AssociatedBundles/AffineMapOfConnections.lean#L520) |
| Lemma 2.32 | [`curvatureCorrespondence`](ComplexFiberBundle/Geometry/AssociatedBundles/CurvatureCorrespondence.lean#L407) |
| Lemma 2.35 | [`lemma235`](ComplexFiberBundle/Geometry/AssociatedBundles/FiniteSplittingOfReductiveAction.lean#L1764) |
| Corollary 2.36 | [`associatedConnections`](ComplexFiberBundle/Geometry/AssociatedBundles/AssociatedConnectionSpaces.lean#L348) |
| Theorem 2.37 | [`associatedCurvatureClass_eq_neg_tau_atiyah`](ComplexFiberBundle/Geometry/AssociatedBundles/AssociatedAtiyahClass.lean#L467) |

### 3. Holomorphic connections

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 3.1 | [`holomorphicConnectionsFormAffineSpace`](ComplexFiberBundle/Geometry/HolomorphicConnections/HolomorphicConnectionTorsor.lean#L693) |
| Corollary 3.2 | [`associatedHolomorphicConnectionMaps`](ComplexFiberBundle/Geometry/AssociatedBundles/InducedHolomorphicConnections.lean#L1278) |
| Lemma 3.3 | [`holomorphic_iff_relative_and_mixed_zero`](ComplexFiberBundle/Geometry/HolomorphicConnections/MixedCurvatureCriterion.lean#L440) |
| Example 3.4 | [`flatRealNonholomorphicConnection`](ComplexFiberBundle/Geometry/HolomorphicConnections/FlatRealNonholomorphicConnection.lean#L436) |
| Theorem 3.5 | [`theorem_3_5_fullDolbeault`](ComplexFiberBundle/Geometry/AtiyahClass/FullDolbeaultComparison.lean#L110) |
| Lemma 3.6 | [`rho_extension_eq_kodairaSpencer`](ComplexFiberBundle/Cohomology/KodairaSpencer/KodairaSpencerEdgeMap.lean#L530) |
| Corollary 3.8 | [`associatedImpliesEffective`](ComplexFiberBundle/Geometry/AssociatedBundles/EffectivePrincipalHolomorphicLifts.lean#L499) |
| Lemma 3.9 | [`flat_iff_adapted_holomorphic_coordinates`](ComplexFiberBundle/Geometry/HolomorphicConnections/HolomorphicFlatCoordinates.lean#L551) |
| Lemma 3.14 | [`inducedConnection_complete`](ComplexFiberBundle/Geometry/ParallelTransport/CompletenessOfAssociatedConnections.lean#L638) |
| Lemma 3.15 | [`transport_iff`](ComplexFiberBundle/Geometry/ParallelTransport/HolomorphicParallelTransport.lean#L178) |
| Lemma 3.16 | [`holomorphicTrivializationByTransport`](ComplexFiberBundle/Geometry/ParallelTransport/HolomorphicTrivializationByTransport.lean#L66) |
| Lemma 3.17 | [`lemma317_transport_eq`](ComplexFiberBundle/Geometry/ParallelTransport/PathIndependence.lean#L1052) |
| Proposition 3.19 | [`proposition319`](ComplexFiberBundle/Geometry/FlatBundles/ConstantTransitionMaps.lean#L14) |
| Lemma 3.20 | [`fiberwiseFlatIffHolomorphicHorizontal`](ComplexFiberBundle/Geometry/FlatBundles/HorizontalHolomorphicMorphisms.lean#L440) |
| Theorem 3.21 | [`holomorphicRiemannHilbert`](ComplexFiberBundle/Geometry/FlatBundles/HolomorphicRiemannHilbert.lean#L84) |
| Corollary 3.22 | [`ofVanishingMixedClass`](ComplexFiberBundle/Geometry/FlatBundles/RiemannHilbertForCurves.lean#L173) |
| Lemma 3.23 | [`flatCharacteristicClassIsTorsion`](ComplexFiberBundle/Geometry/WeilCriterion/FlatCharacteristicClassIsTorsion.lean#L120) |
| Corollary 3.24 | [`weilCriterion`](ComplexFiberBundle/Geometry/WeilCriterion/WeilCriterion.lean#L133) |
| Example 3.25 | [`example325`](ComplexFiberBundle/Geometry/HolomorphicConnections/IncompleteHolomorphicConnection.lean#L640) |

### 4. Relatively Kähler fibrations

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 4.3 | [`existsUniqueFiberwiseKahler`](ComplexFiberBundle/Geometry/KahlerFibrations/UnitaryAtlasMetric.lean#L207) |
| Lemma 4.6 | [`omegaCompatibleDbar`](ComplexFiberBundle/Geometry/KahlerFibrations/CompatibleDolbeaultOperator.lean#L735) |
| Lemma 4.8 | [`symplectic_iff_vertically_closed`](ComplexFiberBundle/Geometry/KahlerFibrations/VerticalClosureCriterion.lean#L716) |
| Lemma 4.9 | [`lemma49`](ComplexFiberBundle/Geometry/KahlerFibrations/KahlerConnectionTorsor.lean#L1225) |
| Proposition 4.10 | [`existenceOfKahlerConnections`](ComplexFiberBundle/Geometry/KahlerFibrations/ExistenceOfKahlerConnections.lean#L328) |
| Proposition 4.12 | [`uniquenessOfChernConnection`](ComplexFiberBundle/Geometry/ChernConnections/UniquenessOfChernConnection.lean#L1210) |
| Example 4.13 | [`atlasDependentChernConnection`](ComplexFiberBundle/Geometry/ChernConnections/AtlasDependentChernConnection.lean#L477) |
| Proposition 4.14 | [`kahlerCurvaturesOnManifolds`](ComplexFiberBundle/Geometry/KahlerFibrations/KahlerLiftCoefficientCriterion.lean#L899) |
| Example 4.15 | [`example415`](ComplexFiberBundle/Geometry/KahlerFibrations/DiskBundlePotential.lean#L822) |
| Example 4.16 | [`omegaRelativelyHolomorphicOfComplexNilpotentFibration`](ComplexFiberBundle/Geometry/KahlerFibrations/RelativeKahlerHorizontalBracket.lean#L686) |
| Example 4.17 | [`example417`](ComplexFiberBundle/Geometry/ChernConnections/HermitianNormSquareConnection.lean#L1752) |
| Lemma 4.19 | [`smoothOrbitLifting419`](ComplexFiberBundle/Geometry/KahlerFibrations/SmoothOrbitLifting.lean#L707) |
| Lemma 4.20 | [`smoothGUnitaryAtlas`](ComplexFiberBundle/Geometry/KahlerFibrations/SmoothUnitaryGroupAtlas.lean#L894) |
| Lemma 4.21 | [`fiberwiseKahlerReduction`](ComplexFiberBundle/Geometry/KahlerFibrations/FiberwiseKahlerReduction.lean#L1032) |
| Lemma 4.23 | [`associatedChernConnection`](ComplexFiberBundle/Geometry/ChernConnections/AssociatedChernConnection.lean#L320) |
| Proposition 4.24 | [`chernCouplingForReductiveGroup`](ComplexFiberBundle/Geometry/ChernConnections/ChernCouplingForReductiveGroups.lean#L41) |
| Lemma 4.26 | [`connection_coincidence`](ComplexFiberBundle/Geometry/ChernConnections/EqualityOfInducedConnections.lean#L872) |
| Corollary 4.27 | [`induced_form_relatively_holomorphic`](ComplexFiberBundle/Geometry/ChernConnections/AssociatedFiberwiseHolomorphicity.lean#L864) |
| Example 4.28 | [`polarized_full`](ComplexFiberBundle/Geometry/KahlerFibrations/RelativeConstantScalarCurvature.lean#L56) |

### 5. Nonlinear harmonic metrics

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 5.4 | [`pseudoCurvatureCorrespondence`](ComplexFiberBundle/Geometry/HiggsBundles/PseudocurvatureCorrespondence.lean#L387) |
| Lemma 5.8 | [`associatedConjugateHiggsField`](ComplexFiberBundle/Geometry/HiggsBundles/AssociatedConjugateHiggsField.lean#L402) |
| Lemma 5.11 | [`flatBundleIsomorphism`](ComplexFiberBundle/Geometry/FlatBundles/FlatBundleIsomorphism.lean#L435) |
| Lemma 5.12 | [`fiberwiseKahlerEquivalence`](ComplexFiberBundle/Geometry/HarmonicMetrics/EquivariantFiberMetric.lean#L464) |
| Corollary 5.13 | [`fiberwiseKahlerOrbitEquivalence`](ComplexFiberBundle/Geometry/HarmonicMetrics/OrbitMetricEquivalence.lean#L536) |
| Theorem 5.16 | [`donaldsonCorlette`](ComplexFiberBundle/Analysis/HarmonicMaps/DonaldsonCorlette.lean#L81) |
| Proposition 5.19 | [`nonlinearHiggsCorrespondence`](ComplexFiberBundle/Geometry/HarmonicMetrics/NonlinearHiggsCorrespondence.lean#L146) |
| Proposition 5.22 | [`nonlinearHodgeFunctor`](ComplexFiberBundle/Geometry/HarmonicMetrics/FaithfulHiggsFunctor.lean#L80) |
| Proposition 5.23 | [`monodromyAssociatedBundle`](ComplexFiberBundle/Geometry/FlatBundles/MonodromyAssociatedBundle.lean#L752) |
| Example 5.24 | [`veroneseMorphism`](ComplexFiberBundle/Geometry/HiggsBundles/VeroneseMorphism.lean#L199) |
| Example 5.25 | [`completeFlatBundleWithoutLieFactorization`](ComplexFiberBundle/Geometry/FlatBundles/PuncturedPlaneMonodromy.lean#L93) |
| Lemma 5.26 | [`closedPullbackSubgroup`](ComplexFiberBundle/Geometry/Mabuchi/ClosedPullbackOrbit.lean#L1043) |
| Proposition 5.27 | [`totallyGeodesicOrbit`](ComplexFiberBundle/Geometry/Mabuchi/TotallyGeodesicOrbit.lean#L91) |
| Proposition 5.28 | [`realFormFromGeodesicity`](ComplexFiberBundle/Geometry/Mabuchi/RealFormFromGeodesicity.lean#L59) |
| Example 5.29 | [`polarizedMabuchiOrbit`](ComplexFiberBundle/Geometry/Mabuchi/PolarizedMabuchiOrbit.lean#L41) |

### 6. Variation of nonabelian Hodge structure

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 6.1 | [`realBeta`](ComplexFiberBundle/Geometry/Twisting/RealLiftCorrection.lean#L515) |
| Lemma 6.6 | [`conjugateHamiltonians`](ComplexFiberBundle/Geometry/Twisting/ConjugateHamiltonianFields.lean#L324) |
| Lemma 6.8 | [`twistedSymplecticLifts_affine`](ComplexFiberBundle/Geometry/Twisting/TwistedLiftAffineSpace.lean#L161) |
| Proposition 6.9 | [`exists_twistedSymplecticConnection`](ComplexFiberBundle/Geometry/Twisting/TwistedLiftExistence.lean#L375) |
| Lemma 6.10 | [`twistedChernConnection_spec`](ComplexFiberBundle/Geometry/Twisting/TwistedChernConnection.lean#L467) |
| Lemma 6.11 | [`parallel_of_twisted_holomorphic`](ComplexFiberBundle/Geometry/Twisting/ParallelTwistedHolomorphicField.lean#L213) |
| Lemma 6.12 | [`lemma612QuaternionicTwistingMaps`](ComplexFiberBundle/Geometry/Twisting/QuaternionicTwistingMaps.lean#L243) |
| Lemma 6.14 | [`lemma614`](ComplexFiberBundle/Geometry/PeriodMaps/HolomorphicPeriodFunctions.lean#L14) |
| Proposition 6.15 | [`proposition615`](ComplexFiberBundle/Geometry/PeriodMaps/GaussManinLift.lean#L410) |
| Lemma 6.16 | [`lieBracket_higgsField`](ComplexFiberBundle/Geometry/PeriodMaps/PeriodHiggs.lean#L27) |
| Lemma 6.17 | [`matrix_higgs_hamiltonian`](ComplexFiberBundle/Geometry/PeriodMaps/PeriodHiggs.lean#L75) |
| Proposition 6.18 | [`proposition618_quotient`](ComplexFiberBundle/Geometry/PeriodMaps/RankOneDolbeaultDifference.lean#L289) |
| Lemma 6.19 | [`omega_restricts_to_fiber`](ComplexFiberBundle/Geometry/PeriodMaps/RestrictionOfPeriodForm.lean#L345) |
| Proposition 6.20 | [`symplecticConnection`](ComplexFiberBundle/Geometry/PeriodMaps/PeriodSymplecticConnection.lean#L560) |
| Lemma 6.21 | [`inverseTwistFactorization`](ComplexFiberBundle/Geometry/Twisting/InverseTwistFactorization.lean#L754) |
| Lemma 6.22 | [`lemma622`](ComplexFiberBundle/Geometry/HodgeVariation/DolbeaultDifferenceOfLifts.lean#L385) |
| Lemma 6.23 | [`barJReal`](ComplexFiberBundle/Geometry/Twisting/RealConjugateTwist.lean#L60) |
| Lemma 6.24 | [`chart_hamiltonian`](ComplexFiberBundle/Geometry/HodgeVariation/HamiltonianHiggsVectorField.lean#L179) |
| Proposition 6.25 | [`jointModuliDolbeaultDifference`](ComplexFiberBundle/Geometry/HodgeVariation/JointModuliDolbeaultDifference.lean#L115) |
| Lemma 6.27 | [`theta_grad_energy`](ComplexFiberBundle/Geometry/Energy/EnergyGradientIdentity.lean#L287) |
| Lemma 6.28 | [`product_energy_differential`](ComplexFiberBundle/Geometry/Energy/EnergyFirstVariation.lean#L264) |
| Proposition 6.29 | [`energyAndConnectionDifference`](ComplexFiberBundle/Geometry/Energy/EnergyAndConnectionDifference.lean#L133) |
| Lemma 6.31 | [`smoothHodgeComparison`](ComplexFiberBundle/Geometry/HodgeVariation/SmoothHodgeBundleIsomorphism.lean#L36) |
| Theorem 6.32 | [`harmonicityOfNonabelianHodgeVariation`](ComplexFiberBundle/Geometry/HodgeVariation/HarmonicityOfNonabelianHodgeVariation.lean#L26) |

## Building and importing

This project uses Lean 4.36.0 and Mathlib v4.36.0. Follow the [build instructions](../README.md#building-a-project) from a fresh checkout. To import all results, use the [library entry point](ComplexFiberBundle.lean).

~~~lean
import ComplexFiberBundle
~~~
