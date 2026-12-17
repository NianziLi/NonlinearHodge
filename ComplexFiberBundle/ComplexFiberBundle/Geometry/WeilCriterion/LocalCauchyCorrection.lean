import ComplexFiberBundle.Geometry.HodgeVariation.CauchyTransformAway

/-! # Cauchy solution and a smooth localized error with separated supports -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Convolution
open NonlinearHodge.PaperGeometry.LocalDolbeault NonlinearHodge.PaperGeometry.CauchyTransform

namespace ComplexFiberBundle.Cohomology.SerreDuality

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ → E} {χ : ℂ → ℂ} {z : ℂ}

def solve (a : ℂ → E) (z : ℂ) := ∫ w, cauchyKernel (z-w) • a w

def correction (χ : ℂ → ℂ) (a : ℂ → E) (z : ℂ) := -(dbar χ z 1) • solve a z

theorem solve_integrable (ha : Continuous a) (hk : HasCompactSupport a) (z : ℂ) :
    Integrable (fun w => cauchyKernel (z-w) • a w) volume :=
  hk.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℂ).flip ha
    locallyIntegrable_cauchyKernel z

theorem solve_eq (a : ℂ → E) :
    solve a = cauchyKernel ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] a := by
  funext z
  exact (convolution_eq_swap (μ := volume) (f := cauchyKernel) (g := a) (x := z)
    (ContinuousLinearMap.lsmul ℝ ℂ)).symm

theorem solve_continuous (ha : Continuous a) (hk : HasCompactSupport a) :
    Continuous (solve a) := by
  rw [solve_eq]
  exact hk.continuous_convolution_right _ locallyIntegrable_cauchyKernel ha

theorem solve_smooth (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    ContDiff ℝ ∞ (solve a) := by
  rw [solve_eq]
  exact hk.contDiff_convolution_right _ locallyIntegrable_cauchyKernel ha

variable [FiniteDimensional ℂ E]

theorem solve_projection (ha : Continuous a) (hk : HasCompactSupport a) (L : E →L[ℂ] ℂ) :
    L ∘ solve a = transform cauchyKernel (L ∘ a) := by
  funext z
  rw [Function.comp_apply,solve,← L.integral_comp_comm (solve_integrable ha hk z),
    transform,convolution_eq_swap]
  exact integral_congr_ae (Eventually.of_forall fun w => L.map_smul _ _)

theorem solve_dbar (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) (z : ℂ) :
    dbar (solve a) z 1 = a z := by
  let b := (Module.finBasis ℂ E).equivFunL
  apply b.injective
  funext i
  let L := (ContinuousLinearMap.proj i : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] ℂ).comp
    b.toContinuousLinearMap
  have hd := dbar_holomorphic_comp (f := solve a) (g := L) (x := z)
    L.differentiableAt ((solve_smooth ha hk).differentiable (by simp) z) 1
  rw [L.fderiv,solve_projection ha.continuous hk L] at hd
  have hl : ContDiff ℝ 1 (L ∘ a) :=
    ((L.restrictScalars ℝ).contDiff.comp ha).of_le (by simp)
  exact hd.symm.trans (dbar_cauchy_eq _ hl (hk.comp_left (map_zero L)) z)

theorem solve_away (ha : Continuous a) (hk : HasCompactSupport a)
    (hz : z ∉ tsupport a) : DifferentiableAt ℂ (solve a) z := by
  let b := (Module.finBasis ℂ E).equivFunL
  have h : DifferentiableAt ℂ (b ∘ solve a) z := by
    apply differentiableAt_pi.mpr
    intro i
    let L := (ContinuousLinearMap.proj i : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] ℂ).comp
      b.toContinuousLinearMap
    change DifferentiableAt ℂ (L ∘ solve a) z
    rw [solve_projection ha hk L]
    apply Geometry.HodgeVariation.DiskParametrix.away
      (L.continuous.comp ha) (hk.comp_left (map_zero L))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [hy]
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply]
    using b.symm.differentiableAt.comp z h

theorem solve_smooth_away (ha : Continuous a) (hk : HasCompactSupport a)
    (hz : z ∉ tsupport a) : ContDiffAt ℝ ∞ (solve a) z := by
  have h : DifferentiableOn ℂ (solve a) (tsupport a)ᶜ :=
    fun _ hy => (solve_away ha hk hy).differentiableWithinAt
  have ho := (isClosed_tsupport a).isOpen_compl
  exact ((h.contDiffOn (n := ∞) ho).contDiffAt (ho.mem_nhds hz)).restrict_scalars ℝ

omit [FiniteDimensional ℂ E] in
theorem correction_zero (he : ∀ z ∈ tsupport a, ∀ᶠ w in 𝓝 z, χ w = 1)
    (hz : z ∈ tsupport a) : correction χ a =ᶠ[𝓝 z] 0 := by
  have he' : χ =ᶠ[𝓝 z] fun _ => (1:ℂ) := he z hz
  filter_upwards [he'.eventuallyEq_nhds] with y hy
  rw [correction,dbar_congr_germ hy,dbar_eq_zero_of_differentiableAt (differentiableAt_const _)]
  simp

omit [FiniteDimensional ℂ E] in
theorem correction_compact (a : ℂ → E) (hc : HasCompactSupport χ) :
    HasCompactSupport (correction χ a) := by
  apply (hc.fderiv ℝ).mono
  intro z hz h
  apply hz
  change fderiv ℝ χ z = 0 at h
  simp [correction,dbar,antiPart_apply,h]

theorem correction_smooth (ha : Continuous a) (hk : HasCompactSupport a)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (he : ∀ z ∈ tsupport a, ∀ᶠ w in 𝓝 z, χ w = 1) :
    ContDiff ℝ ∞ (correction χ a) ∧ HasCompactSupport (correction χ a) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,correction_compact _ hc⟩
  intro z
  by_cases hz : z ∈ tsupport a
  · exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq (correction_zero he hz)
  have hf := (contDiff_infty_iff_fderiv.mp hχ).2
  have hd : ContDiff ℝ ∞ (fun w => dbar χ w 1) := by
    simp only [dbar,antiPart_apply]
    exact (contDiff_const (c := (2:ℂ)⁻¹)).smul ((hf.clm_apply (contDiff_const (c := (1:ℂ)))).add
      ((contDiff_const (c := Complex.I)).smul
        (hf.clm_apply (contDiff_const (c := Complex.I • (1:ℂ))))))
  exact hd.contDiffAt.neg.smul (solve_smooth_away ha hk hz)

theorem correction_dbar (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hχ : ContDiff ℝ ∞ χ) (he : ∀ z ∈ tsupport a, ∀ᶠ w in 𝓝 z, χ w = 1) (z : ℂ) :
    dbar (fun w => χ w • solve a w) z 1 = a z - correction χ a z := by
  have hv : χ z • a z = a z := by
    by_cases hz : z ∈ tsupport a
    · rw [(he z hz).self_of_nhds,one_smul]
    have h : a z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds
    rw [h,smul_zero]
  have hx := hχ.differentiable (by simp) z
  have hs := (solve_smooth ha hk).differentiable (by simp) z
  have ev := (isBoundedBilinearMap_smul (𝕜 := ℂ) (A := ℂ) (E := E)).hasFDerivAt
    (χ z,solve a z)
  have h := dbar_holomorphic_comp (f := fun y => (χ y,solve a y)) ev.differentiableAt
    (hx.prodMk hs) 1
  rw [ev.fderiv,dbar_prodMk hx hs,solve_dbar ha hk] at h
  simpa [correction,Function.comp_def,hv,add_comm] using h

/-- The same localized solution operator works on continuous compactly
supported data and on smooth data. The correction vanishes on a neighborhood
of the support of the data, even when the data are merely continuous. -/
theorem localCauchyCorrection (ha : Continuous a) (hk : HasCompactSupport a)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (he : ∀ z ∈ tsupport a, ∀ᶠ w in 𝓝 z, χ w = 1) :
    Continuous (solve a) ∧
    (∀ z ∉ tsupport a, DifferentiableAt ℂ (solve a) z) ∧
    ContDiff ℝ ∞ (correction χ a) ∧ HasCompactSupport (correction χ a) ∧
    Disjoint (tsupport a) (tsupport (correction χ a)) ∧
    (ContDiff ℝ ∞ a → ContDiff ℝ ∞ (solve a) ∧
      (∀ z, dbar (solve a) z 1 = a z) ∧
      ∀ z, dbar (fun w => χ w • solve a w) z 1 = a z - correction χ a z) := by
  obtain ⟨sm,cp⟩ := correction_smooth ha hk hχ hc he
  refine ⟨solve_continuous ha hk,fun _ hz => solve_away ha hk hz,sm,cp,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ hz =>
      notMem_tsupport_iff_eventuallyEq.mpr (correction_zero he hz)
  · intro h
    exact ⟨solve_smooth h hk,solve_dbar h hk,correction_dbar h hk hχ he⟩

end ComplexFiberBundle.Cohomology.SerreDuality
