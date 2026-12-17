import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Inverse

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

/-- Restrict to a complex complement of the kernel and invert there. -/
theorem ordinarySection {m n : ℕ} {f : (Fin m → ℂ) → (Fin n → ℂ)} {a : Fin m → ℂ}
    (hf : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z) (hs : Function.Surjective (fderiv ℂ f a)) :
    ∃ g : (Fin n → ℂ) → (Fin m → ℂ), g (f a) = a ∧ ∀ᶠ y in 𝓝 (f a),
      f (g y) = y ∧ ContDiffAt ℝ ∞ g y ∧
        ∀ v, fderiv ℝ g y (Complex.I • v) = Complex.I • fderiv ℝ g y v := by
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hf
  have ha : AnalyticAt ℂ f a := differentiableOn_analyticOnNhd ho
    (fun x hx => (hU hx).differentiableWithinAt) _ hm
  let L := fderiv ℂ f a
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective (L.range_eq_top_of_surjective hs)
  let j := fun y => a + R y
  have hj : j 0 = a := by simp [j]
  have hj' : HasFDerivAt j R 0 := R.hasFDerivAt.const_add a
  have h₁ : AnalyticAt ℂ j 0 := analyticAt_const.add (R.analyticAt _)
  let T := f ∘ j
  have hT : T 0 = f a := congrArg f hj
  have ha' : AnalyticAt ℂ f (j 0) := by rwa [hj]
  have h₂ : AnalyticAt ℂ T 0 := ha'.comp h₁
  have hd : HasFDerivAt T (ContinuousLinearMap.id ℂ (Fin n → ℂ)) 0 := by
    have h := ha'.differentiableAt.hasFDerivAt.comp 0 hj'
    rw [hj] at h
    have he : L.comp R = ContinuousLinearMap.id ℂ (Fin n → ℂ) := hR
    rw [← he]
    exact h
  let i := ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)
  have hd' : HasStrictFDerivAt T i.toContinuousLinearMap 0 := by
    have h := h₂.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  let e := hd'.toOpenPartialHomeomorph T
  have hm' : 0 ∈ e.source := hd'.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt ℂ (⇑e.symm) (T 0) := by
    obtain ⟨q,h⟩ := h₂
    apply (e.hasFPowerSeriesAt_symm hm' (p:=q) h (i:=i) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℂ (Fin n → ℂ) (Fin n → ℂ)).injective
    exact (h.hasFDerivAt.unique hd).trans
      ((continuousMultilinearCurryFin1 ℂ (Fin n → ℂ) (Fin n → ℂ)).apply_symm_apply
        i.toContinuousLinearMap).symm
  have h₀ : e.symm (T 0) = 0 := e.left_inv hm'
  have h₃ : AnalyticAt ℂ (j ∘ e.symm) (T 0) :=
    (show AnalyticAt ℂ j (e.symm (T 0)) by rwa [h₀]).comp hi
  rw [← hT]
  refine ⟨j ∘ e.symm, by rw [Function.comp_apply, h₀, hj], ?_⟩
  filter_upwards [hd'.eventually_right_inverse, h₃.eventually_analyticAt] with y hy hy'
  refine ⟨hy, (hy'.contDiffAt (n := ∞)).restrict_scalars ℝ, ?_⟩
  intro v
  rw [(hy'.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (j ∘ e.symm) y) Complex.I v

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
