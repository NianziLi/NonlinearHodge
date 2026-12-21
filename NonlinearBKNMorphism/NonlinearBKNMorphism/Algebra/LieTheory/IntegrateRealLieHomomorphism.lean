import NonlinearBKNMorphism.Algebra.LieTheory.RealLieSection
import NonlinearBKNMorphism.Algebra.LieTheory.GroupGermContinuation

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the integration step used for the inclusion of the
compact real Lie algebra in the finite central covering argument.

The tangent spaces at the identities are represented in their identity
charts. The bracket is the derivative of the adjoint action, as in
RealFormDifferentialExtension. The graph is integrated locally by its
left-invariant fields. Inverting its first projection and continuing
along paths gives the global section of the covering. The second
projection has the prescribed differential.
-/

open Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Algebra.LieGroups.RealIntegration

namespace ComplexFiberBundle.Algebra.LieGroups

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

private theorem smoothHomOfUnitChart
    {E F U K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group U] [TopologicalSpace U] [ChartedSpace E U]
    [Group K] [TopologicalSpace K] [ChartedSpace F K]
    [LieGroup 𝓘(ℝ,E) ∞ U] [LieGroup 𝓘(ℝ,F) ∞ K]
    (f : U →* K) (hc : ContinuousAt f 1)
    (hs : ContDiffAt ℝ ∞ (coordMap E F f) (unitCoord E U)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  have h1 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f 1 := by
    apply contMDiffAt_iff.mpr
    refine ⟨hc,?_⟩
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun z : E => chartAt F (f 1)
      (f ((chartAt E (1 : U)).symm z))) (unitCoord E U)
    rw [map_one]
    exact hs
  intro x
  have c : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun _ : U => x⁻¹) := contMDiff_const
  have i : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (id : U → U) := contMDiff_id
  have l : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : U => x⁻¹ * y) := c.mul i
  have d : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f (x⁻¹ * x) := by
    rw [inv_mul_cancel]
    exact h1
  have r : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun _ : U => f x) := contMDiff_const
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞
      (fun y => f x * f (x⁻¹ * y)) x := (r x).mul (d.comp x (l x))
  simpa only [map_mul,map_inv,mul_inv_cancel_left] using h

/-- Every real Lie algebra homomorphism from the Lie algebra of a compact,
connected, simply connected real Lie group to that of a compact real Lie
group integrates to a smooth group homomorphism. The linear map and its
bracket equation express the Lie algebra homomorphism in identity charts. -/
theorem integrateRealLieHomomorphism
    (E F U K : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group U] [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    [IsManifold 𝓘(ℝ,E) ∞ U] [LieGroup 𝓘(ℝ,E) ∞ U]
    [CompactSpace U] [ConnectedSpace U] [SimplyConnectedSpace U]
    [Group K] [TopologicalSpace K] [T2Space K] [ChartedSpace F K]
    [IsManifold 𝓘(ℝ,F) ∞ K] [LieGroup 𝓘(ℝ,F) ∞ K] [CompactSpace K]
    (a : E →ₗ[ℝ] F)
    (ha : ∀ X Y : E, a (tangentBracket ℝ E U X Y) =
      tangentBracket ℝ F K (a X) (a Y)) :
    ∃ f : U →* K, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f ∧
      ∀ X : E, differential E F f X = a X := by
  letI : IsTopologicalGroup U := topologicalLie E U
  letI : IsTopologicalGroup K := topologicalLie F K
  let A : E →L[ℝ] F := ⟨a,a.continuous_of_finiteDimensional⟩
  obtain ⟨b,hb⟩ := localGraph (G := U) (K := K) A ha
  obtain ⟨f,hf⟩ := extendLocal E b hb.one hb.multiplication
  have cf : ContinuousAt f 1 :=
    (atLimit hb.cont hf.eq_of_nhds.symm).congr' hf.symm
  have eq : coordMap E F f =ᶠ[𝓝 (unitCoord E U)] coordMap E F b := by
    filter_upwards [(decodeLimit E U).eventually hf] with z hz
    exact congrArg (unitChart F K) hz
  have sf : ContDiffAt ℝ ∞ (coordMap E F f) (unitCoord E U) :=
    hb.smooth.congr_of_eventuallyEq eq
  have df : HasFDerivAt (coordMap E F f) A (unitCoord E U) :=
    hb.derivative.congr_of_eventuallyEq eq
  refine ⟨f,smoothHomOfUnitChart f cf sf,?_⟩
  intro X
  exact DFunLike.congr_fun df.fderiv X

end

end ComplexFiberBundle.Algebra.LieGroups