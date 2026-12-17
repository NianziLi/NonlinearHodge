import ComplexFiberBundle.Topology.Surfaces.SecantDeformation

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

def reparam (θ : ℝ → ℝ) (z : ℂ) : ℂ := (θ z.re : ℂ) + Complex.I * z.im
def collarExp (z : ℂ) : ℂ := Complex.exp (Complex.I * z)

lemma reparam_re (θ : ℝ → ℝ) (z : ℂ) : (reparam θ z).re = θ z.re := by
  simp [reparam]

lemma reparam_im (θ : ℝ → ℝ) (z : ℂ) : (reparam θ z).im = z.im := by
  simp [reparam]

def verticalBand : Set ℂ := {z | z.re ∈ Ioo (0:ℝ) 1}

lemma verticalBand_open : IsOpen verticalBand := isOpen_Ioo.preimage Complex.continuous_re

variable {θ : ℝ → ℝ} {x : ℂ} {L : SecantLaw}

lemma reparam_cont (hc : ContinuousOn θ (Icc 0 1)) : ContinuousOn (reparam θ) verticalBand := by
  have hf := hc.comp Complex.continuous_re.continuousOn
    (show MapsTo Complex.re verticalBand (Icc 0 1) from fun _ h => Ioo_subset_Icc_self h)
  exact (Complex.continuous_ofReal.comp_continuousOn hf).add
    (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)).continuousOn

lemma reparam_inj (hi : StrictMonoOn θ (Icc 0 1)) : InjOn (reparam θ) verticalBand := by
  intro z hz w hw he
  have hr := congrArg Complex.re he
  have hm := congrArg Complex.im he
  rw [reparam_re,reparam_re] at hr
  rw [reparam_im,reparam_im] at hm
  exact Complex.ext (hi.injOn (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hw) hr) hm

def blendRe (θ : ℝ → ℝ) (x : ℂ) (t : I) (u : ℝ) :=
  (1 - t.val) * (θ x.re + (u - x.re)) + t.val * θ u

lemma blendRe_mono (hm : StrictMonoOn θ (Icc 0 1)) (x : ℂ) (t : I) :
    StrictMonoOn (blendRe θ x t) (Icc 0 1) := by
  intro u hu v hv hlt
  have h₁ := hm hu hv hlt
  have h₂ : θ x.re + (u - x.re) < θ x.re + (v - x.re) := by linarith
  rcases t.property.1.eq_or_lt with ht|ht
  · simpa [blendRe,← ht] using h₂
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left h₁ ht)

lemma adjust_argument (hc : ContinuousOn θ (Icc 0 1)) (hm : StrictMonoOn θ (Icc 0 1))
    (hx : x ∈ verticalBand) :
    Adjust x (reparam θ x) (tangentAffine x (reparam θ x) 1) (reparam θ) := by
  let H : ℂ → I → ℂ := fun z t => reparam (blendRe θ x t) z
  have ht : Continuous (fun p : ℂ × I => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hr : Continuous (fun p : ℂ × I => p.1.re) := Complex.continuous_re.comp continuous_fst
  have h₁ : ContinuousOn (fun p : ℂ × I => θ p.1.re) (verticalBand ×ˢ univ) :=
    hc.comp hr.continuousOn fun _ h => Ioo_subset_Icc_self h.1
  have h₂ : ContinuousOn (fun p : ℂ × I => blendRe θ x p.2 p.1.re) (verticalBand ×ˢ univ) :=
    ((continuous_const.sub ht).mul
      (continuous_const.add (hr.sub continuous_const))).continuousOn.add
        (ht.continuousOn.mul h₁)
  have h₃ : ContinuousOn (Function.uncurry H) (verticalBand ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn h₂).add (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_fst))).continuousOn
  have hh (t : I) : H x t = reparam θ x := by
    apply Complex.ext
    · change (reparam (blendRe θ x t) x).re = _
      rw [reparam_re,reparam_re]
      unfold blendRe
      ring
    · exact (reparam_im _ _).trans (reparam_im _ _).symm
  let D : LocalDeformation x (reparam θ x) :=
    ⟨H,verticalBand,verticalBand_open.mem_nhds hx,hh,h₃,fun t => reparam_inj (blendRe_mono hm x t)⟩
  refine ⟨D,?_,?_⟩
  · funext z
    change reparam (blendRe θ x 0) z = _
    apply Complex.ext
    · simp only [reparam_re,tangentAffine,one_mul,Complex.add_re,Complex.sub_re]
      simp [blendRe]
    · simp [reparam_im,tangentAffine]
  · funext z
    change reparam (blendRe θ x 1) z = _
    apply Complex.ext
    · simp [reparam_re,blendRe]
    · rw [reparam_im,reparam_im]

lemma collar_deriv (u : ℂ) :
    HasStrictDerivAt collarExp (collarExp u * Complex.I) u := by
  have ha : AnalyticAt ℂ collarExp u :=
    (analyticAt_const.mul analyticAt_id).cexp
  have hd : HasDerivAt collarExp (collarExp u * Complex.I) u := by
    simpa [collarExp] using! ((hasDerivAt_id' u).const_mul Complex.I).cexp
  rw [← hd.deriv]
  exact ha.hasStrictDerivAt

theorem collar_angle (L : SecantLaw) (hc : ContinuousOn θ (Icc 0 1))
    (hm : StrictMonoOn θ (Icc 0 1)) (hx : x ∈ verticalBand)
    {V : Set ℂ} (hv : V ∈ 𝓝 (collarExp (reparam θ x)))
    {g : ℂ → ℂ} (hg : ContinuousOn g V) (hi : InjOn g V) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), L.angle (secants (g ∘ collarExp ∘ reparam θ) x r) =
      L.angle (secants g (collarExp (reparam θ x)) r) := by
  let u := reparam θ x
  let y := collarExp u
  let d := y * Complex.I
  let k := tangentAffine u y d
  have hd : d ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have h₁ := adjust_rotations x y hd
  have h₂ := (adjust_argument hc hm hx).post (tangent_cont u y d) (tangent_inj u y hd)
  have h₃ := (adjust_derivative (collar_deriv u) hd
    (show Continuous collarExp by unfold collarExp; fun_prop)).pre
      (verticalBand_open.mem_nhds hx) (reparam_cont hc) (reparam_inj hm) rfl
  have he : k ∘ tangentAffine x u 1 = tangentAffine x y d := by
    funext z
    simp [k,Function.comp_apply,tangentAffine]
  filter_upwards [h₁.angle L hv hg hi,h₂.angle L (show V ∈ 𝓝 (k u) by
    simpa [k,tangentAffine] using hv) hg hi,h₃.angle L hv hg hi] with r a b c
  have hs : secants (g ∘ tangentAffine x y 1) x r = secants g y r := by
    funext t
    simp only [secants,nearEnd,farEnd,Function.comp_apply,tangentAffine,one_mul,
      add_sub_cancel_left,show ∀ z : ℂ, x-z-x = -z by intro z; ring,← sub_eq_add_neg]
  change L.angle (secants (g ∘ k ∘ tangentAffine x u 1) x r) =
    L.angle (secants (g ∘ k ∘ reparam θ) x r) at b
  rw [he] at b
  rw [hs] at a
  exact c.symm.trans (b.symm.trans a.symm)

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
