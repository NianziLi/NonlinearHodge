# Connections, metrics and Higgs fields on complex fiber bundles

Nianzi Li and Mao Sheng · [arXiv:2602.13838](https://arxiv.org/abs/2602.13838)

This Lean formalization follows a revised manuscript. The numbering below refers to that manuscript and may differ from the arXiv version.

## Main results

| Manuscript | Result | Lean declaration |
| --- | --- | --- |
| Theorem 3.5 | The Dolbeault representative of the Atiyah class and its relation to mixed curvature for a relatively holomorphic connection. | [`theorem_3_5_fullDolbeault`](ComplexFiberBundle/Geometry/AtiyahClass/FullDolbeaultComparison.lean#L110) |
| Theorem 3.21 | The nonlinear Riemann–Hilbert equivalence between complete flat holomorphic bundles over a connected base and holomorphic actions of its fundamental group. | [`holomorphicRiemannHilbert`](ComplexFiberBundle/Geometry/FlatBundles/HolomorphicRiemannHilbert.lean#L84) |
| Corollary 3.24 | A Weil criterion for holomorphic connections over a compact Riemann surface in terms of degrees of indecomposable summands of the adjoint bundle and a torsion condition on the characteristic class. | [`weilCriterion`](ComplexFiberBundle/Geometry/WeilCriterion/WeilCriterion.lean#L133) |
| Proposition 4.14 | Curvature in unitary frames and a total reality criterion for simultaneous vanishing of the (2,0) and (0,2) components. | [`kahlerCurvaturesOnManifolds`](ComplexFiberBundle/Geometry/KahlerFibrations/KahlerLiftCoefficientCriterion.lean#L899) |
| Example in Section 5 | A complete flat holomorphic ℂ²-bundle over ℂ ∖ {1, 2, 3} whose monodromy does not factor through an effective holomorphic action of any complex Lie group of positive finite dimension. | [`completeFlatBundleWithoutLieFactorization`](ComplexFiberBundle/Geometry/FlatBundles/PuncturedPlaneMonodromy.lean#L93) |
| Proposition 5.22 | A faithful functor from flat bundles with reductive presentations of Kähler type to nonlinear Higgs objects, using harmonic metrics. | [`nonlinearHodgeFunctor`](ComplexFiberBundle/Geometry/HarmonicMetrics/FaithfulHiggsFunctor.lean#L80) |
| Theorem 6.32 | Twisted Simpson identities for rank-one and semisimple nonabelian Hodge variations over smooth projective families of curves of genus at least two. | [`harmonicityOfNonabelianHodgeVariation`](ComplexFiberBundle/Geometry/HodgeVariation/HarmonicityOfNonabelianHodgeVariation.lean#L26) |

For the semisimple part of Theorem 6.32, [`EnergyMetricTwist`](ComplexFiberBundle/Geometry/HodgeVariation/RelativeLeviTwist.lean#L41) specifies the inputs on the smooth loci, including the fixed-curve correspondence, compatible charts, normalized slices and the Hitchin potential.

## Building and importing

This project uses Lean 4.36.0 and Mathlib v4.36.0. Follow the [build instructions](../README.md#building-a-project) from a fresh checkout. To import all results, use the [library entry point](ComplexFiberBundle.lean).

~~~lean
import ComplexFiberBundle
~~~
