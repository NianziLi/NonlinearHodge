# Nonlinear Bochner–Kodaira–Nakano identity and nonlinear Hodge correspondence for morphisms

Nianzi Li and Mao Sheng · [arXiv:2607.13450](https://arxiv.org/abs/2607.13450)

[Main results](#main-results) · [Index of results](#index-of-results) · [Building and importing](#building-and-importing)

## Main results

| Manuscript | Result | Lean declaration |
| --- | --- | --- |
| Proposition 3.1 | The pointwise nonlinear Bochner–Kodaira–Nakano identity for smooth sections of complex fiber bundles. | [`pointwise`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L80) |
| Corollary 3.3 | The difference of the two section energies in terms of the degree and the horizontal part of the inducing form. | [`integrated`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L94) |
| Theorem 3.10 | A potential criterion for holomorphic sections to be horizontal and a vanishing theorem under strict positivity. | [`potential_rigidity`](NonlinearBKNMorphism/Analysis/Vanishing/Potential.lean#L197)<br>[`holomorphic_vanishing`](NonlinearBKNMorphism/Analysis/Vanishing/HolomorphicPotential.lean#L136) |
| Theorem 3.19 | A Schwarz lemma for holomorphic sections of flat bundles with isometric monodromy. | [`quotient_schwarz`](NonlinearBKNMorphism/Analysis/ChernLu/GeneralSchwarz.lean#L39) |
| Corollary 4.19 | The characterization of flat sections as Higgs sections of corrected degree zero over a compact semi-Kähler base. | [`sections`](NonlinearBKNMorphism/Geometry/Correspondence/IntrinsicCriteria.lean#L120) |
| Theorem 4.28 | The vertical linearization along a section that is both flat and Higgs is a harmonic bundle. | [`harmonic_bundle_along_section`](NonlinearBKNMorphism/Geometry/Correspondence/KillingPullback.lean#L107) |
| Theorem 5.27 | The degree criterion for flatness of Higgs sub-fibrations, including ramified multisections. | [`immersed_degree`](NonlinearBKNMorphism/Geometry/Correspondence/FamilyDegrees.lean#L94)<br>[`lift_degree`](NonlinearBKNMorphism/Geometry/Correspondence/FamilyDegrees.lean#L118) |
| Theorem 5.35 | The conjugate energy identity and the implication from flat to Higgs sub-fibrations by fiber integration. | [`dc_identity`](NonlinearBKNMorphism/Geometry/Correspondence/CanonicalConjugate.lean#L108)<br>[`dc_flat_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/CanonicalConjugate.lean#L144) |
| Theorem 6.10 | The degree and anomaly identities for fiberwise holomorphic morphisms between nonlinear harmonic bundles. | [`energy`](NonlinearBKNMorphism/Geometry/Correspondence/SeparateMorphisms.lean#L96)<br>[`anomaly`](NonlinearBKNMorphism/Geometry/Correspondence/SeparateMorphisms.lean#L148) |
| Theorem 1.13 | The bijection between flat morphisms and degree-zero Higgs morphisms under the Hamiltonian action and compactness hypotheses. | [`morphism_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/DegreeZeroLocus.lean#L108) |

The formalization follows the revised manuscript. In Example 3.7 the degree formula uses the given relatively cscK form. The proof of [`relative_of_local_paths`](NonlinearBKNMorphism/Geometry/HarmonicMetric/CscKPotentials.lean#L114) constructs a global representative from local potentials and smooth paths of solutions on overlaps. The local deformation theory is an input from [Dervan and Sektnan, Lemma 3.8](https://arxiv.org/pdf/1907.11014#page=16).

In Example 6.13 the morphism is written in the flat coordinate `z`. The Kähler form for the Higgs complex structure uses the [unitary coordinate](NonlinearBKNMorphism/Examples/Morphisms/NoncompactMetric.lean#L128) `ξ = exp(−φ) z`.

## Index of results

The links below point to the Lean declarations for the numbered theorems, propositions, lemmas, corollaries and examples in each section.

### 1. Introduction

| Manuscript | Lean declaration |
| --- | --- |
| Theorem 1.1 | [`pointwise`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L80)<br>[`integrated`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L94) |
| Theorem 1.2 | [`potential_rigidity`](NonlinearBKNMorphism/Analysis/Vanishing/Potential.lean#L197)<br>[`holomorphic_degree`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L121) |
| Theorem 1.3 | [`complete_quotient_schwarz`](NonlinearBKNMorphism/Analysis/Schwarz/CompleteEstimates.lean#L73)<br>[`schwarz_section`](NonlinearBKNMorphism/Analysis/ChernLu/NormalSchwarz.lean#L77) |
| Theorem 1.4 | [`faithful_hodge`](NonlinearBKNMorphism/Geometry/Correspondence/GeometricFunctor.lean#L123)<br>[`exists_faithful`](NonlinearBKNMorphism/Geometry/Correspondence/CompactFunctor.lean#L106)<br>[`metricComparison`](NonlinearBKNMorphism/Geometry/Correspondence/SimpsonComparison.lean#L77) |
| Theorem 1.5 | [`fano_simpson_sections_independent`](NonlinearBKNMorphism/Geometry/Correspondence/FanoIndependent.lean#L66)<br>[`fano_linearization`](NonlinearBKNMorphism/Geometry/HarmonicMetric/FanoLinearization.lean#L132) |
| Theorem 1.8 | [`identities_with_alpha`](NonlinearBKNMorphism/Geometry/Correspondence/ComomentIdentities.lean#L114)<br>[`conjugate_full`](NonlinearBKNMorphism/Geometry/Correspondence/HamiltonianStability.lean#L238) |
| Corollary 1.9 | [`sections`](NonlinearBKNMorphism/Geometry/Correspondence/IntrinsicCriteria.lean#L120)<br>[`closed_power_section_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/ClosedPowerSection.lean#L271) |
| Theorem 1.11 | [`subfibration_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/SourceCriterion.lean#L167)<br>[`multisection_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/Subfibration.lean#L86) |
| Theorem 1.12 | [`correspondence_of_either`](NonlinearBKNMorphism/Geometry/Correspondence/BalancedMorphism.lean#L107)<br>[`correspondenceAll`](NonlinearBKNMorphism/Geometry/Correspondence/MorphismAll.lean#L114) |
| Theorem 1.13 | [`morphism_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/DegreeZeroLocus.lean#L108)<br>[`exists_harmonic_reduction`](NonlinearBKNMorphism/Geometry/Correspondence/MonodromyExistence.lean#L104)<br>[`independent`](NonlinearBKNMorphism/Geometry/Correspondence/DegreeZeroLocus.lean#L81) |

### 2. Differential calculus of sections

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 2.4 | [`covariantDerivative_local`](NonlinearBKNMorphism/Geometry/Sections/FirstOrderComplex.lean#L167) |
| Lemma 2.8 | [`section_affine`](NonlinearBKNMorphism/Geometry/Sections/FirstOrderOperators.lean#L267) |
| Lemma 2.11 | [`dbar_bracket_vertical`](NonlinearBKNMorphism/Geometry/Vertical/Canonical.lean#L56)<br>[`mixed_bracket_in`](NonlinearBKNMorphism/Geometry/Vertical/IntrinsicDolbeault.lean#L68) |
| Lemma 2.13 | [`verticalDbar_leibniz`](NonlinearBKNMorphism/Geometry/Vertical/DolbeaultLaws.lean#L173)<br>[`verticalDbar_smooth`](NonlinearBKNMorphism/Geometry/Vertical/DolbeaultSmooth.lean#L102) |
| Lemma 2.15 | [`connection_unique`](NonlinearBKNMorphism/Geometry/Vertical/Connection.lean#L94)<br>[`horizontal_quotient`](NonlinearBKNMorphism/Geometry/Vertical/HorizontalQuotient.lean#L126) |
| Lemma 2.16 | [`verticalDbar_eq_anti`](NonlinearBKNMorphism/Geometry/Vertical/AntiGerm.lean#L117) |
| Lemma 2.17 | [`vert_conn_metric`](NonlinearBKNMorphism/Geometry/Vertical/Metric.lean#L109)<br>[`metric_complex`](NonlinearBKNMorphism/Geometry/Vertical/ComplexMetric.lean#L87) |
| Corollary 2.18 | [`vert_conn_is_chern`](NonlinearBKNMorphism/Geometry/Vertical/Metric.lean#L134)<br>[`chern_unique`](NonlinearBKNMorphism/Geometry/Vertical/ChernValue.lean#L118) |
| Lemma 2.20 | [`pullback_dbar_holomorphic`](NonlinearBKNMorphism/Geometry/Vertical/Pullback.lean#L145)<br>[`integrable_anti`](NonlinearBKNMorphism/Geometry/Vertical/IntegrableVertical.lean#L117) |
| Corollary 2.21 | [`pullback_chern`](NonlinearBKNMorphism/Geometry/Vertical/PullbackMetric.lean#L83)<br>[`metric_along`](NonlinearBKNMorphism/Geometry/Vertical/MetricAlong.lean#L119) |
| Proposition 2.22 | [`second_intrinsic`](NonlinearBKNMorphism/Geometry/Correspondence/VerticalCharts.lean#L54)<br>[`intrinsic_second_derivative`](NonlinearBKNMorphism/Geometry/Linearization/SectionChart.lean#L169) |
| Proposition 2.26 | [`intrinsic_pseudoCurvature11`](NonlinearBKNMorphism/Geometry/Linearization/SectionChart.lean#L204)<br>[`pseudoCurvature11`](NonlinearBKNMorphism/Geometry/Linearization/SecondDerivative.lean#L142) |
| Corollary 2.27 | [`mixed_vanish_iff`](NonlinearBKNMorphism/Geometry/Linearization/SecondDerivative.lean#L177)<br>[`restriction_criterion`](NonlinearBKNMorphism/Geometry/Linearization/HolomorphicRestriction.lean#L272) |
| Proposition 2.28 | [`pseudoCurvature20`](NonlinearBKNMorphism/Geometry/Linearization/HiggsSection.lean#L56)<br>[`wedge`](NonlinearBKNMorphism/Geometry/Linearization/HiggsWedge.lean#L127) |
| Lemma 2.29 | [`canonicalIdentification`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L59)<br>[`verticalIso_natural`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L66) |
| Lemma 2.30 | [`vectorConnection`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L138)<br>[`Connection`](NonlinearBKNMorphism/Geometry/ClassicalBundles/VectorConnection.lean#L53) |
| Lemma 2.31 | [`vectorPullback`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L150)<br>[`connectionSquare`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L252) |
| Lemma 2.33 | [`higgs_section_iff`](NonlinearBKNMorphism/Geometry/ClassicalBundles/VectorBundleComparison.lean#L100)<br>[`vectorHiggsSection_iff`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L160) |
| Lemma 2.34 | [`vectorLinearizedHiggs`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Vector.lean#L96)<br>[`linearized_eq`](NonlinearBKNMorphism/Geometry/ClassicalBundles/VectorLinearHiggs.lean#L53) |
| Lemma 2.35 | [`principalSectionDerivative`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Principal.lean#L271)<br>[`firstOrderInFrame`](NonlinearBKNMorphism/Geometry/ClassicalBundles/PrincipalFrame.lean#L136) |
| Lemma 2.36 | [`principal_comparison_of_cover`](NonlinearBKNMorphism/Geometry/ClassicalBundles/PrincipalCovered.lean#L40)<br>[`principalPullback`](NonlinearBKNMorphism/Geometry/ClassicalBundles/Principal.lean#L180) |
| Lemma 2.37 | [`ad_pseudo_of_principal`](NonlinearBKNMorphism/Geometry/ClassicalBundles/AdPseudoCover.lean#L111)<br>[`translatedLinearHiggs`](NonlinearBKNMorphism/Geometry/ClassicalBundles/PrincipalFrame.lean#L165) |
| Proposition 2.38 | [`flat_section_linearization`](NonlinearBKNMorphism/Geometry/Linearization/RealGeometry.lean#L82)<br>[`linearized_curvature`](NonlinearBKNMorphism/Geometry/Linearization/RealCurvature.lean#L60) |
| Proposition 2.40 | [`linearized_higgs_bundle`](NonlinearBKNMorphism/Geometry/Linearization/HiggsAtlas.lean#L313)<br>[`higgs_linearization`](NonlinearBKNMorphism/Geometry/Linearization/FanoHiggsTangent.lean#L78) |

### 3. Nonlinear Bochner–Kodaira–Nakano identity

| Manuscript | Lean declaration |
| --- | --- |
| Proposition 3.1 | [`nonlinearBKN`](NonlinearBKNMorphism/Analysis/Bochner/Operators.lean#L79)<br>[`pointwise`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L80) |
| Corollary 3.3 | [`nonlinearBKNEnergy`](NonlinearBKNMorphism/Analysis/Bochner/Operators.lean#L88)<br>[`integrated`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L94) |
| Lemma 3.5 | [`topological_invariance`](NonlinearBKNMorphism/Cohomology/Sections/Cohomology.lean#L71)<br>[`section_degree_continuous_homotopy`](NonlinearBKNMorphism/Cohomology/Sections/ContinuousDegree.lean#L70) |
| Example 3.7 | [`degree_comparison`](NonlinearBKNMorphism/Geometry/HarmonicMetric/VerticalDegree.lean#L143)<br>[`degree_normalized`](NonlinearBKNMorphism/Geometry/HarmonicMetric/VerticalDegree.lean#L133)<br>[`degree_relative_cscK`](NonlinearBKNMorphism/Geometry/HarmonicMetric/RelativeCscK.lean#L117)<br>[`associated_orbit_degree`](NonlinearBKNMorphism/Geometry/HarmonicMetric/AssociatedOrbitDegree.lean#L87) |
| Lemma 3.8 | [`potential_identity`](NonlinearBKNMorphism/Analysis/Vanishing/Potential.lean#L156)<br>[`potentialOne`](NonlinearBKNMorphism/Analysis/Vanishing/PotentialForm.lean#L27) |
| Theorem 3.10 | [`potential_rigidity`](NonlinearBKNMorphism/Analysis/Vanishing/Potential.lean#L197)<br>[`holomorphic_vanishing`](NonlinearBKNMorphism/Analysis/Vanishing/HolomorphicPotential.lean#L136) |
| Theorem 3.12 | [`holomorphic_energy`](NonlinearBKNMorphism/Analysis/Vanishing/Degree.lean#L87)<br>[`holomorphic_degree`](NonlinearBKNMorphism/Analysis/Bochner/InducingForm.lean#L121) |
| Proposition 3.14 | [`extension_defect`](NonlinearBKNMorphism/Analysis/ChernLu/Chart.lean#L39)<br>[`zero_iff_split`](NonlinearBKNMorphism/Analysis/ChernLu/ExtensionQuotient.lean#L163) |
| Corollary 3.15 | [`integrated_of_balanced`](NonlinearBKNMorphism/Analysis/ChernLu/GreenFormula.lean#L139)<br>[`submersion_estimates`](NonlinearBKNMorphism/Analysis/ChernLu/SubmersionFormula.lean#L61) |
| Lemma 3.16 | [`chern_lu`](NonlinearBKNMorphism/Analysis/ChernLu/Relative.lean#L186)<br>[`quotient_chern_lu`](NonlinearBKNMorphism/Analysis/ChernLu/GeneralChernLu.lean#L140) |
| Lemma 3.18 | [`quadraticOmoriYau`](NonlinearBKNMorphism/Analysis/Schwarz/OmoriYau.lean#L172) |
| Theorem 3.19 | [`relativeYauSchwarz`](NonlinearBKNMorphism/Analysis/Schwarz/Relative.lean#L99)<br>[`quotient_schwarz`](NonlinearBKNMorphism/Analysis/ChernLu/GeneralSchwarz.lean#L39) |
| Theorem 3.21 | [`complete_quotient_royden`](NonlinearBKNMorphism/Analysis/Schwarz/CompleteEstimates.lean#L85)<br>[`complete_royden`](NonlinearBKNMorphism/Analysis/Schwarz/CompleteEstimates.lean#L123) |
| Corollary 3.22 | [`flatBundleFixedPoints`](NonlinearBKNMorphism/Analysis/Schwarz/Applications.lean#L44)<br>[`quotient_exists`](NonlinearBKNMorphism/Analysis/ChernLu/GeneralFixedPoints.lean#L95) |
| Corollary 3.23 | [`period_milnor_wood`](NonlinearBKNMorphism/Analysis/ChernLu/PeriodToledo.lean#L78)<br>[`area_from_genus`](NonlinearBKNMorphism/Analysis/ChernLu/PeriodToledo.lean#L48) |

### 4. Nonlinear Hodge correspondence for sections

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 4.1 | [`section_higgs_norm_intrinsic`](NonlinearBKNMorphism/Geometry/Correspondence/ShiftedSection.lean#L62)<br>[`adapted_section_higgs_norm`](NonlinearBKNMorphism/Geometry/Correspondence/ShiftedSection.lean#L188) |
| Corollary 4.4 | [`higgs_comoment`](NonlinearBKNMorphism/Algebra/LieTheory/HamiltonianIdentity.lean#L104)<br>[`thetaCommutator`](NonlinearBKNMorphism/Geometry/Correspondence/RealPrimeIdentity.lean#L61) |
| Lemma 4.5 | [`minimal_coupling`](NonlinearBKNMorphism/Geometry/Coupling/Minimal.lean#L120)<br>[`bundle_coordinates`](NonlinearBKNMorphism/Geometry/Correspondence/ProductBox.lean#L62) |
| Corollary 4.6 | [`existsUnique_compact_coupling`](NonlinearBKNMorphism/Geometry/Coupling/CompactCoupling.lean#L80)<br>[`minimal_coupling`](NonlinearBKNMorphism/Geometry/Coupling/GlobalMinimal.lean#L155) |
| Lemma 4.8 | [`full_induced_forms_independent`](NonlinearBKNMorphism/Geometry/Coupling/FullDomain.lean#L111)<br>[`bundle_same_connection`](NonlinearBKNMorphism/Geometry/Coupling/GlobalDescent.lean#L316) |
| Lemma 4.9 | [`chart_curvature_decomposition`](NonlinearBKNMorphism/Geometry/Coupling/ChartCurvature.lean#L43)<br>[`related_operators`](NonlinearBKNMorphism/Geometry/Correspondence/PseudocurvatureOperators.lean#L183) |
| Lemma 4.10 | [`mixed_conjugation`](NonlinearBKNMorphism/Geometry/Correspondence/ConjugateSections.lean#L272)<br>[`prime_zero_of_pseudoFlat`](NonlinearBKNMorphism/Geometry/Correspondence/PseudocurvatureOperators.lean#L270) |
| Theorem 4.13 | [`kahler_identity`](NonlinearBKNMorphism/Algebra/LieTheory/HamiltonianIdentity.lean#L184)<br>[`degree_criterion`](NonlinearBKNMorphism/Geometry/Correspondence/StableSections.lean#L171) |
| Example 4.15 | [`example415`](NonlinearBKNMorphism/Geometry/Correspondence/NormalizedSection.lean#L709)<br>[`product_vanishing`](NonlinearBKNMorphism/Examples/Sections/ProductCurve.lean#L101) |
| Corollary 4.16 | [`shifted`](NonlinearBKNMorphism/Algebra/Hermitian/Normal.lean#L87)<br>[`sectionShift_eq`](NonlinearBKNMorphism/Geometry/Correspondence/ShiftedSection.lean#L107) |
| Theorem 4.17 | [`AdaptedCoordinates.RealFormData.conjugate_identity`](NonlinearBKNMorphism/Geometry/Correspondence/ConjugateIdentity.lean#L168)<br>[`section_flat_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/ParallelCriteria.lean#L153) |
| Example 4.18 | [`global_example418`](NonlinearBKNMorphism/Examples/EllipticSections/FlatNonHiggs.lean#L209)<br>[`translation_not_hamiltonian`](NonlinearBKNMorphism/Examples/Sections/Torus.lean#L90) |
| Corollary 4.19 | [`sections`](NonlinearBKNMorphism/Geometry/Correspondence/IntrinsicCriteria.lean#L120)<br>[`closed_power_section_correspondence`](NonlinearBKNMorphism/Geometry/Correspondence/ClosedPowerSection.lean#L271) |
| Example 4.20 | [`square_example`](NonlinearBKNMorphism/Examples/Sections/TranslationBundle.lean#L27)<br>[`no_elliptic_connection`](NonlinearBKNMorphism/Examples/EllipticSections/HorizontalComparison.lean#L119) |
| Example 4.21 | [`affine_line_translation`](NonlinearBKNMorphism/Examples/Sections/Translations.lean#L131)<br>[`no_affine_connection`](NonlinearBKNMorphism/Examples/EllipticSections/HorizontalComparison.lean#L138) |
| Example 4.22 | [`example_422`](NonlinearBKNMorphism/Examples/Subfibrations/HiggsExample.lean#L61)<br>[`harmonic_degree_criterion`](NonlinearBKNMorphism/Examples/Subfibrations/HiggsExample.lean#L47) |
| Lemma 4.23 | [`projective_zero_iff_flat`](NonlinearBKNMorphism/Geometry/Subbundles/DegreesOfLines.lean#L106)<br>[`projected_zero_iff_flat`](NonlinearBKNMorphism/Geometry/Subbundles/ProjectedDegree.lean#L86) |
| Lemma 4.24 | [`flat_characterization`](NonlinearBKNMorphism/Geometry/Subbundles/OperatorHarmonic.lean#L88)<br>[`flat_iff_higgs_zero`](NonlinearBKNMorphism/Geometry/Subbundles/OperatorCriterion.lean#L114) |
| Lemma 4.25 | [`deg_line_subbundle`](NonlinearBKNMorphism/Geometry/Subbundles/Projective.lean#L122)<br>[`hyperplane_degree`](NonlinearBKNMorphism/Geometry/Subbundles/HyperplaneDegree.lean#L53) |
| Lemma 4.26 | [`chern_isotropy`](NonlinearBKNMorphism/Geometry/Correspondence/ChernIsotropy.lean#L185)<br>[`isotropy_skew_covariant`](NonlinearBKNMorphism/Geometry/HarmonicMetric/Isotropy.lean#L73) |
| Lemma 4.27 | [`chern_section_adjoint`](NonlinearBKNMorphism/Geometry/Correspondence/ChernIsotropy.lean#L302)<br>[`conj_adjoint_covariant`](NonlinearBKNMorphism/Geometry/HarmonicMetric/Isotropy.lean#L114) |
| Theorem 4.28 | [`harmonic_bundle_along_section`](NonlinearBKNMorphism/Geometry/Correspondence/KillingPullback.lean#L107)<br>[`hE_harmonic`](NonlinearBKNMorphism/Geometry/HarmonicMetric/Atlas.lean#L147) |

### 5. Higgs sub-fibrations and flat sub-fibrations

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 5.3 | [`complete_kahler_of_locallySemiFinite`](NonlinearBKNMorphism/Geometry/Subfibrations/CompleteKahler.lean#L46)<br>[`complete_kahler_unramified`](NonlinearBKNMorphism/Geometry/Subfibrations/CompleteKahler.lean#L69) |
| Lemma 5.4 | [`adiabatic`](NonlinearBKNMorphism/Geometry/Subfibrations/ImmersedKahler.lean#L59)<br>[`adiabatic_of_induces`](NonlinearBKNMorphism/Geometry/Subfibrations/ImmersedKahler.lean#L117) |
| Lemma 5.6 | [`cartesian_geometry`](NonlinearBKNMorphism/Geometry/Subfibrations/CartesianGeometry.lean#L64)<br>[`forget_surjective`](NonlinearBKNMorphism/Geometry/Subfibrations/Cartesian.lean#L32) |
| Lemma 5.9 | [`horizontal_pullback`](NonlinearBKNMorphism/Geometry/Subfibrations/Cartesian.lean#L162)<br>[`pullRealForm_killing`](NonlinearBKNMorphism/Geometry/Subfibrations/CartesianKilling.lean#L112) |
| Lemma 5.11 | [`tangent_normal_rank`](NonlinearBKNMorphism/Geometry/Subfibrations/Cartesian.lean#L174)<br>[`integrable_bundles`](NonlinearBKNMorphism/Geometry/Correspondence/IntegratedSubbundles.lean#L47) |
| Example 5.14 | [`higgs_subbundle_iff`](NonlinearBKNMorphism/Geometry/Subfibrations/RelativeFrame.lean#L134)<br>[`fullRank_iff`](NonlinearBKNMorphism/Geometry/Subfibrations/FullRankInclusion.lean#L212) |
| Lemma 5.16 | [`closedImmersion_stabilizer_iff`](NonlinearBKNMorphism/Geometry/Subfibrations/Stabilizer.lean#L220)<br>[`complex_stabilizer_tangent_iff`](NonlinearBKNMorphism/Geometry/Subfibrations/ComplexStabilizer.lean#L81) |
| Proposition 5.17 | [`associated_higgs`](NonlinearBKNMorphism/Geometry/Subfibrations/Stabilizer.lean#L279)<br>[`higgsRestriction_iff`](NonlinearBKNMorphism/Geometry/Subfibrations/HiggsRestriction.lean#L177) |
| Proposition 5.19 | [`associated_flat`](NonlinearBKNMorphism/Geometry/Subfibrations/Stabilizer.lean#L292)<br>[`flatSubfibration`](NonlinearBKNMorphism/Geometry/Subfibrations/FlatReduction.lean#L250) |
| Lemma 5.21 | [`omega_positive`](NonlinearBKNMorphism/Geometry/Subfibrations/Tangential.lean#L32)<br>[`omega_trace`](NonlinearBKNMorphism/Geometry/Subfibrations/Tangential.lean#L43) |
| Lemma 5.23 | [`thetaDegree_vanishes`](NonlinearBKNMorphism/Geometry/Subfibrations/CanonicalDegree.lean#L83)<br>[`thetaDegree_split`](NonlinearBKNMorphism/Geometry/Subfibrations/HamiltonianSplit.lean#L216) |
| Lemma 5.25 | [`pull_hamiltonian`](NonlinearBKNMorphism/Geometry/Products/Comoment.lean#L31)<br>[`geometry_of_smooth_domain`](NonlinearBKNMorphism/Geometry/Subfibrations/SmoothHamiltonianPullback.lean#L124) |
| Lemma 5.26 | [`pull_harmonic_iff`](NonlinearBKNMorphism/Geometry/Products/Pullback.lean#L180)<br>[`harmonic_pullback`](NonlinearBKNMorphism/Geometry/Subfibrations/CartesianHarmonic.lean#L147) |
| Theorem 5.27 | [`immersed_degree`](NonlinearBKNMorphism/Geometry/Correspondence/FamilyDegrees.lean#L94)<br>[`lift_degree`](NonlinearBKNMorphism/Geometry/Correspondence/FamilyDegrees.lean#L118)<br>[`compact_degree`](NonlinearBKNMorphism/Geometry/Correspondence/Degree.lean#L105) |
| Example 5.28 | [`example528`](NonlinearBKNMorphism/Examples/Subfibrations/MultiSection.lean#L141)<br>[`criterion`](NonlinearBKNMorphism/Examples/Subfibrations/EulerFormula.lean#L159) |
| Example 5.29 | [`example529`](NonlinearBKNMorphism/Examples/Subfibrations/EllipticConic.lean#L171)<br>[`elliptic_conic`](NonlinearBKNMorphism/Examples/Subfibrations/EllipticConic.lean#L263) |
| Lemma 5.31 | [`geometric_degree_of_pull_classes`](NonlinearBKNMorphism/Cohomology/Transgression/GeometricDegree.lean#L91)<br>[`geometric_degree_mean_eq`](NonlinearBKNMorphism/Cohomology/Transgression/GeometricDegree.lean#L166) |
| Theorem 5.32 | [`proper_prime_identity`](NonlinearBKNMorphism/Geometry/Correspondence/ProperTransgression.lean#L163)<br>[`normalized_prime`](NonlinearBKNMorphism/Geometry/Correspondence/ProperComomentEnergy.lean#L123) |
| Lemma 5.33 | [`combined_transgressed_degree`](NonlinearBKNMorphism/Geometry/Subfibrations/SplitTransgression.lean#L242)<br>[`canonical_comparison`](NonlinearBKNMorphism/Cohomology/Transgression/CanonicalEnergies.lean#L147) |
| Theorem 5.34 | [`immersed_anomaly`](NonlinearBKNMorphism/Geometry/Correspondence/ParallelCriteria.lean#L92)<br>[`lift_flat_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/ParallelCriteria.lean#L110) |
| Theorem 5.35 | [`dc_identity`](NonlinearBKNMorphism/Geometry/Correspondence/CanonicalConjugate.lean#L108)<br>[`dc_flat_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/CanonicalConjugate.lean#L144)<br>[`normalized_flat_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/ProperComomentEnergy.lean#L146) |
| Proposition 5.37 | [`projective_transgressed_degree`](NonlinearBKNMorphism/Cohomology/Transgression/Cohomology.lean#L141)<br>[`projective_subbundle_degree`](NonlinearBKNMorphism/Examples/Projective537Degree.lean#L122) |
| Corollary 5.38 | [`split_adiabatic_exact`](NonlinearBKNMorphism/Examples/Projective538.lean#L184)<br>[`split_adiabatic_of_inclusion`](NonlinearBKNMorphism/Examples/ProjectiveHamiltonian.lean#L119) |

### 6. Higgs morphisms and flat morphisms

| Manuscript | Lean declaration |
| --- | --- |
| Lemma 6.1 | [`smooth_product_submersion`](NonlinearBKNMorphism/Geometry/Products/RealAtlas.lean#L102)<br>[`product_holomorphic_killing`](NonlinearBKNMorphism/Geometry/Products/ProductHolomorphicMember.lean#L389) |
| Lemma 6.2 | [`product_harmonic`](NonlinearBKNMorphism/Geometry/Products/Split.lean#L125)<br>[`product_parallel`](NonlinearBKNMorphism/Geometry/Products/Parallel.lean#L140) |
| Lemma 6.4 | [`graph_subfibration_iff`](NonlinearBKNMorphism/Geometry/Graphs/Morphism.lean#L115)<br>[`orthogonal_graph`](NonlinearBKNMorphism/Geometry/Graphs/UnitaryFrame.lean#L213) |
| Proposition 6.7 | [`higgs_iff_graph`](NonlinearBKNMorphism/Geometry/Graphs/Correspondence.lean#L181)<br>[`flat_iff_graph`](NonlinearBKNMorphism/Geometry/Graphs/Correspondence.lean#L218) |
| Proposition 6.8 | [`higgsTangent_iff_existsUnique`](NonlinearBKNMorphism/Geometry/Graphs/Induced.lean#L183)<br>[`flatTangent_iff_existsUnique`](NonlinearBKNMorphism/Geometry/Graphs/Induced.lean#L217)<br>[`InducedPair.integrable`](NonlinearBKNMorphism/Geometry/Correspondence/InducedPair.lean#L89) |
| Theorem 6.10 | [`energy`](NonlinearBKNMorphism/Geometry/Correspondence/SeparateMorphisms.lean#L96)<br>[`anomaly`](NonlinearBKNMorphism/Geometry/Correspondence/SeparateMorphisms.lean#L148)<br>[`flat_to_higgs`](NonlinearBKNMorphism/Geometry/Correspondence/SeparateMorphisms.lean#L137) |
| Example 6.12 | [`example_6_12`](NonlinearBKNMorphism/Examples/Morphisms/Translation.lean#L194)<br>[`metric_example612`](NonlinearBKNMorphism/Examples/EllipticSections/TranslationMetric.lean#L346) |
| Example 6.13 | [`example_6_13_harmonic`](NonlinearBKNMorphism/Examples/Morphisms/NoncompactHarmonicExample.lean#L109)<br>[`metric_integrable`](NonlinearBKNMorphism/Examples/Morphisms/NoncompactKahler.lean#L262)<br>[`higgs_kahler`](NonlinearBKNMorphism/Examples/Morphisms/NoncompactLogMetric.lean#L307) |
| Proposition 6.14 | [`geometric_graph_degree`](NonlinearBKNMorphism/Cohomology/Transgression/GeometricDegree.lean#L137)<br>[`morphism_subfib_transgressed_degree`](NonlinearBKNMorphism/Cohomology/GraphDegree/SmoothDegree.lean#L88) |

## Building and importing

This project uses Lean 4.36.0 and Mathlib v4.36.0. Follow the [build instructions](../README.md#building-a-project) from a fresh checkout. To import all results, use the [library entry point](NonlinearBKNMorphism.lean).

~~~lean
import NonlinearBKNMorphism
~~~
