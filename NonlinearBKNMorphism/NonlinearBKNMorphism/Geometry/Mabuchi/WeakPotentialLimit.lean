import NonlinearBKNMorphism.Geometry.Mabuchi.ScalarLocalLimit
import NonlinearBKNMorphism.Geometry.Mabuchi.CenteredPotentialLimit
import NonlinearBKNMorphism.Geometry.Mabuchi.ChartTraceRegularity

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional (Test)
open ComplexFiberBundle.Geometry.Mabuchi.LocalPoisson
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}
  [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- After the distributional exterior derivative of the residual vanishes,
componentwise centering yields a single weak potential on all of Y. The
second derivatives are transferred to chart tests before taking limits. -/
theorem weakPotentialLimit (hA : Kahler A) (V : holomorphicFields n Y)
    (u : ℕ → Scalar n Y) (hc : CauchySeq (fun i => poissonTestGrad hA (u i)))
    (ht : ∀ (c : Patch n Y) (ψ : Coord n → ℝ), ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ c.dom → ∀ a b : Coord n,
      Tendsto (fun i => ∫ z, ψ z * (2 * (lieTwo (A c) (V.val c) z a b -
        ddc (u i).val c z a b)) ∂chartLebesgue n) atTop (𝓝 0)) :
    ∃ f : Y → ℝ, ∀ c : Patch n Y,
      LocallyIntegrableOn (f ∘ c.param) c.dom (chartLebesgue n) ∧
      ∀ ψ : Coord n → ℝ, Test c ψ → ∀ a b : Coord n,
        (∫ z, (f ∘ c.param) z * ddcFlat ψ z a b ∂chartLebesgue n) =
        ∫ z, ψ z * lieTwo (A c) (V.val c) z a b ∂chartLebesgue n := by
  obtain ⟨v,f,hv,hf,htv⟩ := centeredPotentialLimit hA u hc
  refine ⟨f, ?_⟩
  intro c
  obtain ⟨hi,hl⟩ := scalarLocalLimit hA v f hf htv c
  refine ⟨hi, ?_⟩
  intro ψ hψ a b
  let D := fun z => ddcFlat ψ z a b
  let W := fun z => lieTwo (A c) (V.val c) z a b
  let I := ∫ z, ψ z * W z ∂chartLebesgue n
  have hsub : tsupport D ⊆ tsupport ψ := ddcFlat_support ψ a b
  have hK : HasCompactSupport D :=
    IsCompact.of_isClosed_subset hψ.2.1 (isClosed_tsupport _) hsub
  have hlim := hl D (ddcFlat_smooth hψ.1 a b) hK (hsub.trans hψ.2.2)
  have h₁ : Integrable (fun z => ψ z * W z) (chartLebesgue n) :=
    lieTwo_integrable hA V c hψ a b
  have he (i : ℕ) :
      (∫ z, ψ z * (2 * (W z - ddc (u i).val c z a b)) ∂chartLebesgue n) =
        2 * (I - (∫ z, D z * (v i).val (c.param z) ∂chartLebesgue n)) := by
    have hpoint : (fun z => ψ z * (2 * (W z - ddc (u i).val c z a b))) =
        fun z => 2 * (ψ z * W z - ψ z * ddc (v i).val c z a b) := by
      funext z
      by_cases hz : z ∈ tsupport ψ
      · rw [(hv i).2.1 c z (hψ.2.2 hz)]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hz]
    rw [hpoint, integral_const_mul, integral_sub h₁
      (ddc_integrable (v i) c hψ.1 hψ.2.1 hψ.2.2 a b),
      ddc_ibp (v i) c hψ.1 hψ.2.1 hψ.2.2 a b]
    have hswap : (fun z => ((v i).val ∘ c.param) z * ddcFlat ψ z a b) =
        fun z => D z * (v i).val (c.param z) := by
      funext z
      exact mul_comm _ _
    rw [hswap]
  have hzero : Tendsto (fun i => 2 * (I -
      (∫ z, D z * (v i).val (c.param z) ∂chartLebesgue n))) atTop (𝓝 0) :=
    (ht c ψ hψ.1 hψ.2.1 hψ.2.2 a b).congr' (Eventually.of_forall he)
  have heq := tendsto_nhds_unique hzero
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim))
  have hswap : (fun z => (f ∘ c.param) z * ddcFlat ψ z a b) =
      fun z => D z * f (c.param z) := by
    funext z
    exact mul_comm _ _
  rw [hswap]
  change _ = I
  linarith

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
