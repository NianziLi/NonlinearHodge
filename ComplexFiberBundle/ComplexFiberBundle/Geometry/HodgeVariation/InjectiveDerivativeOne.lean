import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Filter Set Metric
open scoped Topology

namespace ComplexFiberBundle.Analysis.ComplexAnalysis

/-- The open mapping theorem makes the inverse continuous at the center.
Off that value it is differentiable because the critical point, if any,
is isolated. The center is therefore a removable singularity. -/
private theorem univalent_inverse {f : ℂ → ℂ} {x : ℂ}
    (ha : AnalyticAt ℂ f x) {U : Set ℂ} (hu : U ∈ 𝓝 x) (hi : Set.InjOn f U) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  have hnc : ¬ ∀ᶠ z in 𝓝 x, f z = f x := by
    intro he
    have hne : ∀ᶠ z in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
    obtain ⟨z,hz,hzu,hze⟩ := (hne.and
      (((show ∀ᶠ y in 𝓝 x, y ∈ U from hu).and he).filter_mono nhdsWithin_le_nhds)).exists
    exact hz (hi hzu (mem_of_mem_nhds hu) hze)
  have hop := ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hnc
  have hn : ∀ᶠ z in 𝓝[≠] x, deriv f z ≠ 0 := by
    apply ha.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    apply hnc
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem ha.eventually_analyticAt hz)
    have hd : DifferentiableOn ℂ f (ball x r) := fun _ h =>
      (show AnalyticAt ℂ f _ from (hs h).1).differentiableAt.differentiableWithinAt
    filter_upwards [ball_mem_nhds x hr] with z h
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
      hd (fun _ h' => (hs h').2) h (mem_ball_self hr)
  let g := Function.invFunOn f U
  have hl : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [hu] with z hz using hi.leftInvOn_invFunOn hz
  have hc : ContinuousAt g (f x) := by
    change map g (𝓝 (f x)) ≤ 𝓝 (g (f x))
    refine (map_mono hop).trans ?_
    rw [map_map,map_congr hl,map_id,show g (f x) = x from hl.self_of_nhds]
  refine ⟨g,Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc,hl⟩
  apply eventually_nhdsWithin_iff.mpr
  apply Filter.Eventually.filter_mono hop
  rw [eventually_map]
  filter_upwards [ha.eventually_analyticAt,eventually_nhdsWithin_iff.mp hn,
    eventually_mem_nhds_iff.mpr hu] with z hz hder hzu
  intro hne
  have hd : deriv f z ≠ 0 := hder (fun h => hne (congrArg f h))
  have left : ∀ᶠ w in 𝓝 z, g (f w) = w := by
    filter_upwards [hzu] with w hw using hi.leftInvOn_invFunOn hw
  exact (hz.hasStrictDerivAt.to_local_left_inverse hd left).hasDerivAt.differentiableAt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : E → F} {x : E}

/-- In complex dimension one, a locally injective analytic map has
a holomorphic left inverse on a neighborhood of the image point. -/
theorem analytic_left_inverse_dim_one (hE : Module.finrank ℂ E = 1)
    (hF : Module.finrank ℂ F = 1) (ha : AnalyticAt ℂ f x)
    {U : Set E} (hu : U ∈ 𝓝 x) (hi : Set.InjOn f U) :
    ∃ g : F → E, AnalyticAt ℂ g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id := by
  let e : ℂ ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self,hE])
  let k : F ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self,hF])
  obtain ⟨a,rfl⟩ := e.surjective x
  have hb : AnalyticAt ℂ (k ∘ f ∘ e) a :=
    (k.toContinuousLinearMap.analyticAt _).comp (ha.comp (e.toContinuousLinearMap.analyticAt _))
  have hi' : Set.InjOn (k ∘ f ∘ e) (e ⁻¹' U) :=
    fun _ h _ h' he => e.injective (hi h h' (k.injective he))
  obtain ⟨g,hg,hl⟩ := univalent_inverse hb (e.continuous.continuousAt hu) hi'
  change AnalyticAt ℂ g (k (f (e a))) at hg
  refine ⟨e ∘ g ∘ k,
    (e.toContinuousLinearMap.analyticAt _).comp (hg.comp (k.toContinuousLinearMap.analyticAt _)),?_⟩
  have hc : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e a)
  filter_upwards [hc.eventually hl] with z hz
  change g (k (f (e (e.symm z)))) = e.symm z at hz
  change e (g (k (f z))) = z
  rw [e.apply_symm_apply] at hz
  rw [hz,e.apply_symm_apply]

theorem injective_derivative_dim_one (hE : Module.finrank ℂ E = 1)
    (hF : Module.finrank ℂ F = 1) (ha : AnalyticAt ℂ f x)
    {U : Set E} (hu : U ∈ 𝓝 x) (hi : Set.InjOn f U) :
    Function.Injective (fderiv ℂ f x) := by
  obtain ⟨g,hg,hl⟩ := analytic_left_inverse_dim_one hE hF ha hu hi
  have hh : Function.LeftInverse (fderiv ℂ g (f x)) (fderiv ℂ f x) := by
    intro v
    have he := hl.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp x hg.differentiableAt ha.differentiableAt,fderiv_id] at he
    exact DFunLike.congr_fun he v
  exact hh.injective

theorem isUnit_derivative_dim_one {f : E → E} (hE : Module.finrank ℂ E = 1)
    (ha : AnalyticAt ℂ f x) {U : Set E} (hu : U ∈ 𝓝 x) (hi : Set.InjOn f U) :
    IsUnit (fderiv ℂ f x) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have hin : Function.Injective (fderiv ℂ f x).toLinearMap :=
    injective_derivative_dim_one hE hE ha hu hi
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hin,(LinearMap.injective_iff_surjective).mp hin⟩

end ComplexFiberBundle.Analysis.ComplexAnalysis
end
