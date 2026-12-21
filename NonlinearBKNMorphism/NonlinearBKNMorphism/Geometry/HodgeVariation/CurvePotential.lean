import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveTensors
import NonlinearBKNMorphism.Geometry.HodgeVariation.CanonicalPoisson
import NonlinearBKNMorphism.Geometry.HodgeVariation.CurveStokes
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor

variable {z : ℂ} {f g : ℂ → ℂ}

def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := star (dbar (star ∘ f) z 1)

theorem dz_star (f : ℂ → ℂ) (z : ℂ) : dz (star ∘ f) z = star (dbar f z 1) := by
  simp [dz,Function.comp_def]

theorem dz_congr (e : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  have h : star ∘ f =ᶠ[𝓝 z] star ∘ g := e.mono fun _ ht => congrArg star ht
  rw [dz,dz,dbar_congr_germ h]

theorem dz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun t => f t - g t) z = dz f z - dz g z := by
  have hs : star ∘ (fun t => f t - g t) = (star ∘ f) - (star ∘ g) := by
    funext t; simp
  have hf' : DifferentiableAt ℝ (star ∘ f) z := conjCLE.differentiableAt.comp z hf
  have hg' : DifferentiableAt ℝ (star ∘ g) z := conjCLE.differentiableAt.comp z hg
  simp only [dz,hs,dbar,fderiv_sub hf' hg',antiPart_apply,sub_apply,
    smul_sub,sub_add_sub_comm,star_sub]

theorem dz_hol (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  change star (dbar (conjCLE ∘ f) z 1) = _
  rw [dbar,fderiv_comp z conjCLE.differentiableAt (hf.restrictScalars ℝ),conjCLE.hasFDerivAt.fderiv]
  simp only [antiPart_apply,smul_eq_mul,mul_one,ContinuousLinearMap.comp_apply,
    PlanarDolbeault.hol_fderiv hf,one_mul]
  change star ((2:ℂ)⁻¹ * (star (deriv f z) + I * star (I * deriv f z))) = _
  rw [star_mul,star_inv₀,star_add,star_star,star_mul,star_star,star_ofNat,Complex.star_def,Complex.conj_I,mul_neg,mul_right_comm I (deriv f z),I_mul_I]
  ring

theorem dz_smooth (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dz f) z := by
  have hs : ContDiffAt ℝ ∞ (star ∘ f) z := conjCLE.contDiff.contDiffAt.comp z hf
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have hb : ContDiffAt ℝ ∞ (fun t => dbar (star ∘ f) t 1) z := by
    simp only [dbar,antiPart_apply,smul_eq_mul]
    exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
      (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))
  exact conjCLE.contDiff.contDiffAt.comp z hb

theorem dbar_hol_of_zero (hf : DifferentiableAt ℝ f z) (he : dbar f z 1 = 0) :
    DifferentiableAt ℂ f z := by
  apply differentiableAt_of_dbar_eq_zero hf
  ext v
  have hv := antiPart_smul (fderiv ℝ f z) v 1
  rw [smul_eq_mul,mul_one] at hv
  exact hv.trans (by rw [show antiPart (fderiv ℝ f z) 1 = 0 from he,smul_zero]; rfl)

theorem harmonic_germ (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w)
    (he : ∀ᶠ w in 𝓝 z, dbar (dz f) w 1 = 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z ∧ ∀ᶠ w in 𝓝 z, (f w).re = (F w).re := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hf.and he)
  have hh : DifferentiableOn ℂ (dz f) (ball z r) := by
    intro w hw
    exact (dbar_hol_of_zero ((dz_smooth (h hw).1).differentiableAt (by simp))
      (h hw).2).differentiableWithinAt
  obtain ⟨F,hF⟩ := hh.isExactOn_ball
  have hF' : DifferentiableOn ℂ F (ball z r) :=
    fun _ hw => (hF _ hw).differentiableAt.differentiableWithinAt
  have hG : DifferentiableOn ℂ (star ∘ (fun t => f t - F t)) (ball z r) := by
    intro w hw
    have hf' := (h hw).1.differentiableAt (by simp)
    have hF'' := (hF w hw).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    apply dbar_hol_of_zero (conjCLE.differentiableAt.comp _ (hf'.sub (hF''.restrictScalars ℝ)))
    apply star_injective
    change dz (fun t => f t - F t) w = star (0:ℂ)
    rw [dz_sub hf' (hF''.restrictScalars ℝ),dz_hol hF'',(hF _ hw).deriv,sub_self,star_zero]
  refine ⟨_, (hF'.analyticOnNhd isOpen_ball z (mem_ball_self hr)).add
    (hG.analyticOnNhd isOpen_ball z (mem_ball_self hr)),?_⟩
  exact Eventually.of_forall fun w => by simp

theorem local_ddbar {U : Set ℂ} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ ∀ᶠ w in 𝓝 z, dbar (dz u) w 1 = f w := by
  obtain ⟨r,hr,_,g,hg,he⟩ := CauchyGreen.local_primitive ho hf hz
  have hs : ContDiff ℝ ∞ (star ∘ g) := conjCLE.contDiff.comp hg
  obtain ⟨R,hR,_,v,hv,hv'⟩ := CauchyGreen.local_primitive isOpen_univ hs.contDiffOn (mem_univ z)
  refine ⟨star ∘ v,conjCLE.contDiff.comp hv,?_⟩
  have hq : dz (star ∘ v) =ᶠ[𝓝 z] g := by
    filter_upwards [ball_mem_nhds z hR] with w hw
    rw [dz_star,hv' _ hw,Function.comp_apply,star_star]
  filter_upwards [ball_mem_nhds z hr,eventually_eventually_nhds.mpr hq] with w hw hw'
  rw [dbar_congr_germ hw',he _ hw]

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end


noncomputable section
open Filter Topology Set Metric Complex
open scoped ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem coeff_star (p q : ℤ) (f : X → ℂ) (i : X) :
    coeff q p (star ∘ f) i = star ∘ coeff p q f i := by
  funext z
  simp only [coeff,Function.comp_apply,star_mul,star_zpow₀,star_star]
  ring

def conjTensor (p q : ℤ) (f : ↥(forms X p q)) : ↥(forms X q p) :=
  ⟨star ∘ f.val,by
    intro i x hx
    rw [coeff_star]
    exact conjCLE.contDiff.contDiffAt.comp _ (smooth p q f i x hx)⟩

def conjugate (_h : ComplexAtlas X) (p q : ℤ) :
    ↥(forms X p q) ≃ₗ⋆[ℂ] ↥(forms X q p) where
  toFun := conjTensor p q
  invFun := conjTensor q p
  left_inv f := Subtype.ext (funext fun x => star_star (f.val x))
  right_inv f := Subtype.ext (funext fun x => star_star (f.val x))
  map_add' f g := Subtype.ext (funext fun x => star_add (f.val x) (g.val x))
  map_smul' c f := Subtype.ext (funext fun x => by
    change star (c * f.val x) = star c * star (f.val x)
    rw [star_mul,mul_comm])

@[simp] theorem conjugate_apply (h : ComplexAtlas X) (p q : ℤ)
    (f : ↥(forms X p q)) (x : X) :
    (conjugate h p q f).val x = star (f.val x) := rfl

def gradient (h : ComplexAtlas X) : ↥(forms X 0 0) →ₗ[ℂ] ↥(forms X 1 0) where
  toFun f := conjugate h 0 1 (delta h 0 (conjugate h 0 0 f))
  map_add' f g := by simp only [map_add]
  map_smul' c f := by
    simp only [map_smulₛₗ,starRingEnd_apply,star_star,RingHom.id_apply]

def dd (h : ComplexAtlas X) : ↥(forms X 0 0) →ₗ[ℂ] ↥(forms X 1 1) :=
  (delta h 1).comp (gradient h)

@[simp] theorem coeff00 (f : X → ℂ) (i : X) :
    coeff 0 0 f i = f ∘ (chartAt ℂ i).symm := by
  funext z; simp [coeff]

theorem gradient_at (h : ComplexAtlas X) (f : ↥(forms X 0 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    dz (f.val ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) =
      coeff 1 0 (gradient h f).val i (chartAt ℂ i x) := by
  have ht := delta_at h 0 (conjugate h 0 0 f) i x hx
  rw [coeff00] at ht
  change _ = coeff 1 0 (star ∘ (delta h 0 (conjugate h 0 0 f)).val) i _
  rw [coeff_star,Function.comp_apply,← ht]
  rfl

theorem gradient_germ (h : ComplexAtlas X) (f : ↥(forms X 0 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    dz (f.val ∘ (chartAt ℂ i).symm) =ᶠ[𝓝 (chartAt ℂ i x)]
      coeff 1 0 (gradient h f).val i := by
  let e := chartAt ℂ i
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
  have he := gradient_at h f i (e.symm z) (e.map_target hz)
  change dz _ (e (e.symm z)) = coeff _ _ _ _ (e (e.symm z)) at he
  rwa [e.right_inv hz] at he

theorem dd_at (h : ComplexAtlas X) (f : ↥(forms X 0 0)) (i x : X)
    (hx : x ∈ (chartAt ℂ i).source) :
    dbar (dz (f.val ∘ (chartAt ℂ i).symm)) (chartAt ℂ i x) 1 =
      coeff 1 1 (dd h f).val i (chartAt ℂ i x) := by
  rw [dbar_congr_germ (gradient_germ h f i x hx)]
  exact delta_at h 1 (gradient h f) i x hx

theorem smooth00_germ (f : ↥(forms X 0 0)) (x : X) :
    ∀ᶠ z in 𝓝 (chartAt ℂ x x), ContDiffAt ℝ ∞ (f.val ∘ (chartAt ℂ x).symm) z := by
  let e := chartAt ℂ x
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))] with z hz
  have he := smooth 0 0 f x (e.symm z) (e.map_target hz)
  rw [coeff00] at he
  change ContDiffAt ℝ ∞ _ (e (e.symm z)) at he
  rwa [e.right_inv hz] at he

theorem gradient_harmonic_near (h : ComplexAtlas X) (f : ↥(forms X 0 0)) (x : X)
    (he : ∀ᶠ y in 𝓝 x, (dd h f).val y = 0) :
    HarmonicGerm x (fun y => (f.val y).re) := by
  let e := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  have hm : ∀ᶠ z in 𝓝 (e x), (dd h f).val (e.symm z) = 0 :=
    (e.continuousAt_symm (e.map_source hx)).eventually (by rw [e.left_inv hx]; exact he)
  have hb : ∀ᶠ z in 𝓝 (e x), dbar (dz (f.val ∘ e.symm)) z 1 = 0 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),hm] with z hz hz'
    have ht := dd_at h f x (e.symm z) (e.map_target hz)
    change dbar _ (e (e.symm z)) 1 = coeff _ _ _ _ (e (e.symm z)) at ht
    rw [e.right_inv hz] at ht
    rw [ht]
    change (_ : ℂ) * (dd h f).val (e.symm z) = 0
    rw [hz',mul_zero]
  obtain ⟨F,hF,hfe⟩ := harmonic_germ (smooth00_germ f x) hb
  refine ⟨F,hF,?_⟩
  filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually hfe] with y hy hy'
  change (f.val (e.symm (e y))).re = _ at hy'
  rwa [e.left_inv hy] at hy'

theorem gradient_harmonic (h : ComplexAtlas X) (f : ↥(forms X 0 0))
    (he : delta h 1 (gradient h f) = 0) (x : X) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (chartAt ℂ x x) ∧
      ∀ᶠ y in 𝓝 x, (f.val y).re = (F (chartAt ℂ x y)).re := by
  apply gradient_harmonic_near h f x
  change dd h f = 0 at he
  rw [he]
  exact Eventually.of_forall fun _ => rfl

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.CurveTensor
end
