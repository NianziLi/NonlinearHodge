import ComplexFiberBundle.Geometry.HodgeVariation.CompactPartialDerivatives
import Mathlib.Analysis.Calculus.FDeriv.WithLp

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × ℂ → W} {b : B} {z : ℂ}

open MeasureTheory

variable {Ω : Set B} {K : Set ℂ} [CompactSpace K]
    [FiniteDimensional ℝ B]
    (hf : ∀ t ∈ Ω, ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f (t,w))

variable {ι : Type*} [Fintype ι]

include hf in
/-- The family of spatial derivatives, in a finite sum of L² spaces,
is Fréchet differentiable in its parameter. Its derivative is the same
array of spatial derivatives of the parameter velocity. -/
theorem hasDeriv_square (μ : Measure K) [IsFiniteMeasure μ] (dirs : ι → List ℂ)
    (ho : IsOpen Ω) :
    ∃ Y : B → PiLp 2 (fun _ : ι => Lp W 2 μ),
      ∀ t ∈ Ω, DifferentiableAt ℝ Y t ∧
        (∀ i, ∀ᵐ z : K ∂μ, Y t i z = spatial (dirs i) (fun w => f (t,w)) z.val) ∧
        ∀ v i, ∀ᵐ z : K ∂μ,
          fderiv ℝ Y t v i z = spatial (dirs i) (parameter f t v) z.val := by
  have h (i : ι) (t : B) (ht : t ∈ Ω) (z : ℂ) (hz : z ∈ K) :
      ContDiffAt ℝ ∞ (row (dirs i) f) (t,z) :=
    row_smooth (hf t ht z hz).self_of_nhds _
  let S : C(K,W) →L[ℝ] Lp W 2 μ := ContinuousMap.toLp 2 μ ℝ
  let Y := fun t => WithLp.toLp 2 (fun i => S (restrict (h i) t))
  refine ⟨Y,fun t ht => ?_⟩
  have hd (i : ι) : HasFDerivAt (fun x => S (restrict (h i) x))
      (S.comp (tangent (h i) ht).toContinuousLinearMap) t :=
    S.hasFDerivAt.comp t (hasDeriv_sup (h i) ho ht)
  have hy : DifferentiableAt ℝ Y t :=
    (differentiableAt_piLp 2).mpr fun i => (hd i).differentiableAt
  refine ⟨hy,?_,?_⟩
  · intro i
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ
      (restrict (h i) t)] with z hz
    exact hz.trans ((restrict_eq (h i) ht z).trans (row_eq (hf _ ht _ z.property) _))
  · intro v i
    have ha := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Y t) i).comp t hy.hasFDerivAt
    have hv : fderiv ℝ Y t v i = S (tangent (h i) ht v) :=
      DFunLike.congr_fun (ha.unique (hd i)) v
    rw [hv]
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ
      (tangent (h i) ht v)] with z hz
    exact hz.trans (commute (hf _ ht _ z.property) _ v)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
