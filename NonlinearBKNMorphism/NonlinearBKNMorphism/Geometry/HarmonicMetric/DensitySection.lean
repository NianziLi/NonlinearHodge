import NonlinearBKNMorphism.Geometry.HarmonicMetric.DensityHorizontal
import NonlinearBKNMorphism.Geometry.Correspondence.FanoDeterminant

/-!
# The determinant on a section with an adjusted density

Only real smoothness is required for the original atlas on the total
space. The operator-adapted coordinates provide holomorphic frames
on the section. Changing their squared norms by exp w gives the same
degree on a balanced base.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}

local notation "IB" => 𝓘(ℝ,B)

open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Bochner Graphs.Hamiltonian
open NonlinearBKNMorphism.Vanishing Coupling Coupling.Global MeasureTheory

open VerticalDet

local instance weightedDetRealBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S
local instance weightedDetRealDim : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local instance weightedDetComplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

namespace VerticalDet

open Graphs Graphs.ComplexCoordinates Subfibrations

variable {D : QuotientDbar P} {θ : AlmostHiggsField P}
    (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
    (k : FiberwiseKahlerMetric P)
    (u : SmoothSection B E P.f) (hu : IsHiggsSection P u D θ)


variable (r : X → ℝ) (hr : ContMDiff 𝓘(ℝ,B × E) 𝓘(ℝ,ℝ) ∞ r)

local notation "K" => adaptedDet C hC k u hu

/-- The same determinant frames with the prescribed metric. -/
def adjustedDet : Bochner.Line.Atlas B S := {
  adaptedDet C hC k u hu with
  h s p := (K).h s p * Real.exp (r (u.map p))
  pos s p hp := mul_pos ((K).pos s p hp) (Real.exp_pos _)
  smooth s p hp := ((K).smooth s p hp).mul
    ((contMDiffAt_iff_contDiffAt.mpr (Real.contDiff_exp.contDiffAt)).comp p
      ((hr _).comp p (u.smooth p)))
  metric s t p hs ht := by
    rw [(K).metric s t p hs ht]
    exact mul_right_comm _ _ _ }

local notation "L" => adjustedDet C hC k u hu r hr

/-- The actual Chern form of the section determinant is obtained by pulling
back the adapted curvature, regardless of the original smooth charts on X. -/
theorem adjustedDet_chern : (L).c₁ = pullTwo B u.map (adjustedRicci C hC k r) := by
  let _ := complexAtlasSmooth B S
  funext s
  let i := u.map s
  let c := C.atPoint i
  have hi : i ∈ c.e.source := C.mem _
  have ho := c.e.open_source.preimage u.smooth.continuous
  have hc := holomorphic_smoothOn ho (g := c.e ∘ u.map)
    (fun _ hz => (section_in_chart C u hu i hz).mdifferentiableWithinAt)
  have hri := (hC i).contMDiffAt (c.e.open_source.mem_nhds hi)
  have he : (L).logWeight s =ᶠ[𝓝 s]
      adjustedLog C hC i k r ∘ (c.e ∘ u.map) := by
    filter_upwards [ho.mem_nhds (x := s) hi] with p hp
    change Real.log ((K).h s p * Real.exp (r (u.map p))) =
      logGram k (C.product hC i) (c.e (u.map p)) + r (c.e.symm (c.e (u.map p)))
    rw [Real.log_mul ((K).pos s p hp).ne' (Real.exp_pos _).ne',Real.log_exp,c.e.left_inv hp]
    rfl
  have hk := adjustedLog_smooth C hC i k r hr (c.e.map_source hi)
  have h := ddc_local he hk (hc.contMDiffAt (ho.mem_nhds (x := s) hi)) (hri.comp s (u.smooth s))
  change val (L).c₁ s = val (pullTwo B u.map (adjustedRicci C hC k r)) s
  apply two_ext
  intro v w
  rw [val_pull]
  refine ((L).c₁_eq_ddc ((L).center s) v w).trans ?_
  change -(4 * Real.pi)⁻¹ * (show B [⋀^Fin 2]→L[ℝ] ℝ from
    ddc B ((L).logWeight s) s) ![v,w] = _
  rw [h,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change -(4 * Real.pi)⁻¹ * levi (adjustedLog C hC i k r) (c.e (u.map s))
    (fun r => realD B (B × E) (c.e ∘ u.map) s (![v,w] r)) =
      adjustedRicci C hC k r (u.map s) ![realD B (B × E) u.map s v,realD B (B × E) u.map s w]
  rw [adjustedRicci_apply,realD_comp s (hri.mdifferentiableAt (by simp))
    ((u.smooth s).mdifferentiableAt (by simp))]
  congr 2
  funext r
  fin_cases r <;> rfl

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local notation "nB" => Module.finrank ℂ B
local notation "μ" => MetricTensor.volume (baseMetric Ω hΩ) (Module.finBasis ℝ B) nB

variable [CompactSpace S]

include hr in
theorem adjusted_degree (hn : 0 < nB) (hd : ClosedPowerOn Ω (nB - 1))
    {fr : S → Module.Basis (Fin nB) ℂ B} (hf : Unitary Ω fr) :
    degree μ fr (sectionForm u (fun x => bilinear (val (adjustedRicci C hC k r) x))) =
      twoDegree Ω hΩ (K).c₁ := by
  refine Eq.trans (b := twoDegree Ω hΩ (L).c₁) ?_ (twoDegree_eq_of_exact_sub Ω hΩ hn hd
    (L).smooth_c₁ (K).smooth_c₁ ((L).c₁_metric_exact (K) rfl rfl))
  let ρ := adjustedRicci C hC k r
  rw [adjustedDet_chern, ← section_degree_eq_twoDegree (P := P) u ρ Ω hΩ,
    wedgeDegree_eq_degree hΩ hn]
  unfold degree
  apply integral_congr_ae
  filter_upwards with s
  let T := bilinear (val (pullTwo B u.map ρ) s)
  have ht : T.IsAlt := fun a =>
    (val (pullTwo B u.map ρ) s).map_eq_zero_of_eq ![a,a] (i := 0) (j := 1) rfl (by decide)
  have he : sectionForm u (fun x => bilinear (val ρ x)) s = fun a b => T a b := by
    funext a b
    exact (val_pull u.map ρ s a b).symm
  rw [he,unitary_contraction hΩ hf (unitaryFrame_spec Ω hΩ) s T ht]

end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric

