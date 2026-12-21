import NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
namespace ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

variable {n : ℕ}

/-- Positivity of a form on the complex lines implies that the real
matrix represents an isomorphism, including in complex dimension zero. -/
theorem localDensity_pos (A : Bilinear n)
    (h : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    0 < symplecticDensity A := by
  let b := realFrame n
  let D : Coord n →ₗ[ℝ] Coord n :=
    b.equivFun.symm.toLinearMap.comp
      (LinearMap.pi fun i => (A.flip (b i)).toLinearMap)
  have hD (v : Coord n) (i : Fin n × Bool) : b.repr (D v) i = A v (b i) := by
    change b.equivFun (b.equivFun.symm (fun j => A v (b j))) i = _
    rw [LinearEquiv.apply_symm_apply]
  have hi : Function.Injective D := by
    intro v w hvw
    have hz : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have ha : (A (v - w)).toLinearMap = 0 := by
      apply b.ext
      intro i
      change A (v - w) (b i) = 0
      rw [← hD, hz, map_zero]
      rfl
    by_contra hne
    have hp := h (v - w) (sub_ne_zero.mpr hne)
    exact hp.ne' (LinearMap.congr_fun ha _)
  have hm : formMatrix A = LinearMap.toMatrix b b D := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact (hD (b j) i).symm
  unfold symplecticDensity
  rw [hm, LinearMap.det_toMatrix]
  apply Real.sqrt_pos.mpr
  apply abs_pos.mpr
  let e := LinearEquiv.ofBijective D ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hinv : e.symm.toLinearMap.comp D = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply v
  intro hz
  have hd : LinearMap.det e.symm.toLinearMap * LinearMap.det D = 1 := by
    rw [← LinearMap.det_comp, hinv, LinearMap.det_id]
  rw [hz, mul_zero] at hd
  exact zero_ne_one hd

/-- Continuity holds on the whole space of forms, even at degenerate forms. -/
theorem localDensity_continuous (n : ℕ) :
    Continuous (fun A : Bilinear n => symplecticDensity A) := by
  unfold symplecticDensity
  apply Continuous.sqrt
  apply Continuous.abs
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply continuous_finsetSum
  intro σ _
  apply Continuous.mul continuous_const
  apply continuous_finsetProd
  intro i _
  exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private theorem measurableParam (c : Patch n Y) : Measurable c.param := by
  let p : Coord n → RealCoord n := fun z j => if j.2 then (z j.1).im else (z j.1).re
  have hm : Continuous p := by
    apply continuous_pi
    rintro ⟨i,b⟩
    cases b
    · exact Complex.continuous_re.comp (continuous_apply i)
    · exact Complex.continuous_im.comp (continuous_apply i)
  have he : (c.param ∘ complexify) ∘ p = c.param := by
    funext z
    apply congrArg c.param
    funext i
    exact Complex.re_add_im (z i)
  rw [← he]
  exact c.meas.comp hm.measurable

variable [T2Space Y] [BorelSpace Y]

/-- On the image of a compact coordinate set, the volume measure is the
pushforward of the corresponding restricted weighted Haar measure. -/
theorem volumeRestrictChart {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {K : Set (Coord n)} (hk : IsCompact K) (hi : K ⊆ c.dom) :
    (kahlerVolume om).restrict (c.param '' K) =
      Measure.map c.param (((chartLebesgue n).restrict K).withDensity
        (fun x => ENNReal.ofReal (symplecticDensity (om c x)))) := by
  have hc : ContinuousOn c.param K := fun x hx =>
    (c.hol x (hi hx)).continuousAt.continuousWithinAt
  have hm := (hk.image_of_continuousOn hc).measurableSet
  obtain ⟨r,hr⟩ := c.inverse
  ext S hS
  have hs : S ∩ c.param '' K ⊆ c.param '' c.dom :=
    inter_subset_right.trans (image_mono hi)
  have he : c.dom ∩ c.param ⁻¹' (S ∩ c.param '' K) = c.param ⁻¹' S ∩ K := by
    ext x
    constructor
    · rintro ⟨hx,hxS,z,hz,hzx⟩
      have eq : z = x :=
        (hr z (hi hz)).1.symm.trans ((congrArg r hzx).trans (hr x hx).1)
      exact ⟨hxS,eq ▸ hz⟩
    · exact fun hx => ⟨hi hx.2,hx.1,x,hx.2,rfl⟩
  rw [Measure.restrict_apply hS, volume_in_chart ho c (hS.inter hm) hs, he,
    Measure.map_apply (measurableParam c) hS,
    withDensity_apply _ (measurableParam c hS),
    Measure.restrict_restrict (measurableParam c hS)]

/-- A local integral identity for arbitrary continuous functions.
Only the values of the density and the function on the chart matter. -/
theorem volumeIntegralChart {om : Forms n Y} (ho : Kahler om) (c : Patch n Y)
    {K : Set (Coord n)} (hk : IsCompact K) (hi : K ⊆ c.dom)
    (F : Y → ℝ) (hF : Continuous F) :
    (∫ y in c.param '' K, F y ∂kahlerVolume om) =
      ∫ x in K, symplecticDensity (om c x) * F (c.param x) ∂chartLebesgue n := by
  have hc : ContinuousOn (fun x => symplecticDensity (om c x)) K :=
    (localDensity_continuous n).comp_continuousOn ((ho.1 c).1.continuousOn.mono hi)
  have hm : AEMeasurable (fun x => ENNReal.ofReal (symplecticDensity (om c x)))
      ((chartLebesgue n).restrict K) :=
    (hc.aemeasurable hk.measurableSet).ennreal_ofReal
  rw [volumeRestrictChart ho c hk hi,
    integral_map (measurableParam c).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  have hp := localDensity_pos (om c x) (((ho.1 c).2.2 x (hi hx)).2.2.1)
  rw [ENNReal.toReal_ofReal hp.le,smul_eq_mul]

end ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
end
