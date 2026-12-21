import NonlinearBKNMorphism.Geometry.Mabuchi.ResidualChartTests
import NonlinearBKNMorphism.Geometry.Mabuchi.PrimitiveLocalIBP
import NonlinearBKNMorphism.Geometry.Mabuchi.DensityDivergence
import NonlinearBKNMorphism.Geometry.Mabuchi.PoissonTestTransport

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The same chart test, extended by zero after division by the volume
density, works for all the smooth residuals.  Only one global test may
be used when taking the weak limit. -/
theorem primitive_residual_pair (hA : Kahler A) (V : holomorphicFields n Y)
    (c : Patch n Y) (ψ : Coord n → ℝ) (hψ : Test c ψ)
    (m : ℕ) (v w : Fin m → Coord n) (φ : Fin m → Coord n → ℝ)
    (hφ : ∀ k, Test c (φ k))
    (htr : ∀ z ∈ c.dom, ∀ e, Adapted (A c z) e → ∀ B : Bilinear n, (∀ a, B a a = 0) →
      (∑ k, φ k z * B (v k) (w k)) = ψ z * ∑ i, B (e i) (Complex.I • e i)) :
    ∃ f : Scalar n Y, (∀ z ∈ c.dom, f.val (c.param z) = ψ z / symplecticDensity (A c z)) ∧
      (∀ y ∉ c.param '' c.dom, f.val y = 0) ∧
      ∀ u : Scalar n Y, poissonFieldPair A (residual hA V u) (poissonGrad hA f) =
        -(∑ k, ext (contractField A (residual hA V u) c) (v k) (w k) (φ k)) := by
  obtain ⟨f,hc,hout,hf⟩ := poisson_test_transport hA c hψ
  obtain ⟨e,_,he⟩ := smoothAdaptedChartFrame hA c
  let ρ : Coord n → ℝ := fun z => symplecticDensity (A c z)
  let η : Coord n → ℝ := fun z => ψ z / ρ z
  have hη : Test c η := density_test hA c hψ
  refine ⟨f,hc,hout,?_⟩
  intro u
  let W := residual hA V u
  have hW : ContDiffOn ℝ ∞ (W.val c) c.dom := smooth_residual_on hA V u c
  have hw (x : Coord n) (hx : x ∈ tsupport η) :
      ContDiffAt ℝ ∞ (fun y => ρ y • W.val c y) x :=
    (smooth_density_at hA c (hη.2.2 hx)).smul
      (hW.contDiffAt (c.openDom.mem_nhds (hη.2.2 hx)))
  have hα : ContDiffOn ℝ ∞ (contractField A W c) c.dom :=
    (hA.1 c).1.clm_apply hW
  rw [hf W, local_primitive_ibp hη.1 hη.2.1 hw,
    ext_sum_of_trace_test A c ψ hψ m v w φ hφ htr (contractField A W c) hα e he]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : z ∈ c.dom
  · have hp : ρ z ≠ 0 := (density_pos_at hA c hz).ne'
    dsimp only [η, ρ]
    rw [divergence_density (hA.1 c) c.openDom hW hz (he z hz),
      ← mul_assoc, div_mul_cancel₀ _ hp]
    rfl
  · have h0 : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hψ.2.2 h))
    simp [η,h0]

/-- Primitive vanishing for the distributional limit. In particular the chartwise
limit only needs local L² convergence and global orthogonality against
fixed smooth tests. This supplies the trace hypothesis for `WeakExactPrimitiveVanishing`. -/
theorem primitive_of_realizes (hA : Kahler A) (V : holomorphicFields n Y)
    {u : ℕ → Scalar n Y} {β : OneForm n Y}
    (hr : Realizes A (fun i => residual hA V (u i)) β)
    (hweak : ∀ f : Scalar n Y, Tendsto
      (fun i => poissonFieldPair A (residual hA V (u i)) (poissonGrad hA f)) atTop (𝓝 0)) :
    Primitive A β := by
  intro c ψ hψ m v w φ hφ htr
  obtain ⟨f,_,_,hf⟩ := primitive_residual_pair hA V c ψ hψ m v w φ hφ htr
  apply tendsto_nhds_unique (ext_sum_convergence hA hr c m v w φ hφ)
  have h := (hweak f).neg
  rw [neg_zero] at h
  apply h.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [hf, neg_neg]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
