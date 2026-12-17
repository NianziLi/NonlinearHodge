import ComplexFiberBundle.Geometry.HodgeVariation.AnalyticJacobian
import ComplexFiberBundle.Geometry.HodgeVariation.CriticalHypersurface
import ComplexFiberBundle.Geometry.HodgeVariation.InjectiveDerivativeOne

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
open RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- An injective holomorphic germ in equal finite dimensions has
injective complex differential. -/
theorem injective_derivative {f : E → F} {x : E}
    (dim : Module.finrank ℂ E = Module.finrank ℂ F)
    (ha : AnalyticAt ℂ f x) {U : Set E} (hu : U ∈ 𝓝 x) (hi : InjOn f U) :
    Function.Injective (fderiv ℂ f x) := by
  generalize hn : Module.finrank ℂ E = m
  induction m using Nat.strong_induction_on generalizing E F with
  | ind m ih =>
    by_cases h0 : Module.finrank ℂ E = 0
    · let _ : Subsingleton E := Module.finrank_zero_iff.mp h0
      exact fun _ _ _ => Subsingleton.elim _ _
    by_cases h1 : Module.finrank ℂ E = 1
    · exact injective_derivative_dim_one h1 (dim.symm.trans h1) ha hu hi
    have h2 : 1 < Module.finrank ℂ E := by omega
    let _ : Nontrivial E := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ E by omega)
    let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
    obtain ⟨V,hV,hVo,hx⟩ := _root_.mem_nhds_iff.mp
      (inter_mem hu (show {z | AnalyticAt ℂ f z} ∈ 𝓝 x from ha.eventually_analyticAt))
    have han : AnalyticOnNhd ℂ f V := fun y hy => (hV hy).2
    have hinj : InjOn f V := hi.mono fun y hy => (hV hy).1
    have good (y : E) (hy : y ∈ V) (hdy : fderiv ℂ f y ≠ 0) :
        Function.Injective (fderiv ℂ f y) := by
      apply slice_injective (han y hy) (hVo.mem_nhds hy) hinj hdy
      intro L R hL hR g hg W hW hwi
      have de := dimension_kernel hL
      have df := dimension_kernel hR
      exact ih (Module.finrank ℂ (LinearMap.ker L.toLinearMap)) (by omega)
        (by omega) hg hW hwi rfl
    by_cases hdx : fderiv ℂ f x = 0
    · obtain ⟨q,y,hy,hfy,hq,hqz,hdq⟩ := critical_equation hVo han hinj hx hdx
      obtain ⟨J,hJa,hJe⟩ := jacobian_equation (f := f) dim
      have hJy : J y = 0 := by
        by_contra hj
        have h := (hJe y).mp hj
        rw [hfy] at h
        obtain ⟨v,hv⟩ := exists_ne (0 : E)
        exact hv (h (show (0 : E →L[ℂ] F) v = (0 : E →L[ℂ] F) 0 from rfl))
      exfalso
      apply exclude_total_ramification (hVo.mem_nhds hy) hinj (han _ hy) h2
        (hJa y (han y hy)) hJy (hq y hy) (hqz y hy hfy) hdq
      filter_upwards [hVo.mem_nhds hy] with z hz
      intro hj
      have hd : fderiv ℂ f z = 0 := by
        by_contra h
        exact (hJe z).mpr (good z hz h) hj
      exact ⟨hqz z hz hd,hd⟩
    · exact good x hx hdx

/-- In equal source and target spaces this is invertibility in the
algebra of continuous endomorphisms. -/
theorem injective_derivative_isUnit {f : E → E} {x : E}
    (ha : AnalyticAt ℂ f x) {U : Set E} (hu : U ∈ 𝓝 x) (hi : InjOn f U) :
    IsUnit (fderiv ℂ f x) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have h := injective_derivative rfl ha hu hi
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h,
    LinearMap.injective_iff_surjective (f := (fderiv ℂ f x).toLinearMap) |>.mp h⟩

end ComplexFiberBundle.Analysis.ComplexAnalysis
end
