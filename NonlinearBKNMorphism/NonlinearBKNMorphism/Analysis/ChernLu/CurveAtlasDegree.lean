import NonlinearBKNMorphism.Analysis.ChernLu.CurveCoordinateVolume
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveDegreeFormula
import Batteries.Tactic.OpenPrivate

/-!
# Integrating a curvature density on a compact curve

Compare the finite partition integral of a complex coordinate density
to the exterior degree. Only the real part of the density is needed.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve
open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff ComplexConjugate

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open HiggsHamiltonianDescent LineCurvature SurfaceMarking
open private cutPlane_integrable from NonlinearBKNMorphism.Geometry.HodgeVariation.HiggsHamiltonianDescent
open private Cut.continuous from NonlinearBKNMorphism.Geometry.Energy.GlobalBeltramiPairing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Hermitian (baseComplex ℂ S) Ω)
    (h : ComplexAtlas S)

attribute [local instance] realAtlas
local notation "c" => chartAt ℂ

private theorem density_on_chart {D : S → ℂ → ℂ} (hd : Density h D)
    {ρ : S → ℝ} (he : ∀ x, (D x (c x x)).re = coordinateNorm Ω hΩ x (c x x) * ρ x)
    (i : S) {z : ℂ} (hz : z ∈ (c i).target) :
    (D i z).re = coordinateNorm Ω hΩ i z * ρ ((c i).symm z) := by
  let x := (c i).symm z
  have hx := (c i).map_target hz
  have hy := mem_chart_source ℂ x
  have ha := hd.1 i x x hx hy
  have hp := coordinateNorm_change Ω hΩ i x x hx hy
  have ht : c i x = z := (c i).right_inv hz
  change D i (c i x) = _ * D x (c x x) at ha
  rw [ht, mul_conj] at ha
  rw [ht] at hp
  rw [ha, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, he, hp, mul_assoc]
  have hj : (charts h).jac i x x = deriv ((c x) ∘ (c i).symm) (c i x) := rfl
  rw [← Complex.sq_norm,hj,ht]

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

private theorem cut_integral {D : S → ℂ → ℂ} (hd : Density h D)
    {ρ : S → ℝ} (hc : Continuous ρ)
    (he : ∀ x, (D x (c x x)).re = coordinateNorm Ω hΩ x (c x x) * ρ x)
    (p : Cut (charts h)) :
    (∫ z, cutPlane p (D p.i) z).re = ∫ x, p.w x * ρ x ∂wedgeVolume Ω hΩ := by
  have hi := cutPlane_integrable p (D p.i) (hd.2 p.i)
  let e := c p.i
  have ht : (∫ x in e.source, p.w x * ρ x ∂wedgeVolume Ω hΩ) =
      ∫ x, p.w x * ρ x ∂wedgeVolume Ω hΩ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [p.vanish x (fun h' => hx (p.inside h')),zero_mul]
  have hr : (∫ z, (cutPlane p (D p.i) z).re) = (∫ z, cutPlane p (D p.i) z).re :=
    integral_re hi
  rw [← hr, ← ht]
  unfold e
  rw [setIntegral_coordinateNorm Ω hΩ p.i (f := fun x => p.w x * ρ x) ((Cut.continuous p).mul hc),
    ← integral_indicator (c p.i).open_target.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ (c p.i).target
  · rw [cutPlane,Set.indicator_of_mem (show z ∈ ((charts h).e p.i).target from hz),
      Set.indicator_of_mem hz,Cut.c,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      density_on_chart Ω hΩ h hd he p.i hz]
    exact mul_left_comm _ _ _
  · rw [cutPlane,Set.indicator_of_notMem (show z ∉ ((charts h).e p.i).target from hz),
      Set.indicator_of_notMem hz, zero_re]

variable [CompactSpace S] {A : Type*} (U : AtlasPartition (charts h) A)

/-- A partition of unity on the atlas computes the integral against Ω
after dividing each local density by the conformal coefficient. -/
theorem atlasIntegral_real {D : S → ℂ → ℂ} (hd : Density h D)
    {ρ : S → ℝ} (hc : Continuous ρ)
    (he : ∀ x, (D x (c x x)).re = coordinateNorm Ω hΩ x (c x x) * ρ x) :
    (atlasIntegral U D).re = ∫ x, ρ x ∂wedgeVolume Ω hΩ := by
  obtain ⟨s,hone,hs⟩ := atlasIntegral_finite U
  have hi (a : A) : Integrable (fun x => (U.p a).w x * ρ x) (wedgeVolume Ω hΩ) := by
    rw [wedgeVolume_eq_metric]
    let _ := (baseMetric Ω hΩ).locallyFinite (Module.finBasis ℝ ℂ) (Module.finrank ℂ ℂ)
    exact ((Cut.continuous (U.p a)).mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hs D, re_sum]
  simp_rw [cut_integral Ω hΩ h hd hc he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hu : ∑ a ∈ s, (U.p a).w x = 1 := by
    simpa only [re_sum, Cut.c,ofReal_re,one_re] using congrArg Complex.re (hone x)
  dsimp only
  rw [← Finset.sum_mul,hu,one_mul]

/-- Comparison for an arbitrary smooth real two-form, specified only by
its values on the two preferred coordinate vectors. -/
theorem atlasIntegral_twoDegree {D : S → ℂ → ℂ} (hd : Density h D)
    (α : Subfibrations.TwoForm ℂ S) (hα : SmoothTwo α)
    (he : ∀ x, (D x (c x x)).re = val α x ![1,I]) :
    (atlasIntegral U D).re = twoDegree Ω hΩ α := by
  rw [twoDegree_eq_integral Ω hΩ (by simp), ← wedgeVolume_eq_metric hΩ]
  simp only [Module.finrank_self,Nat.cast_one,div_one]
  exact atlasIntegral_real Ω hΩ h U hd (continuous_two_trace Ω hΩ hα)
    (fun x => (he x).trans (trace_coordinateNorm Ω hΩ α x).symm)

end NonlinearBKNMorphism.ChernLu.Normal.Curve
