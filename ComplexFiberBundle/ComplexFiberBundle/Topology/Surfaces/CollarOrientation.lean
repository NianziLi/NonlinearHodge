import ComplexFiberBundle.Topology.Surfaces.SecantGerms
import ComplexFiberBundle.Topology.Surfaces.AngularCoordinates
import ComplexFiberBundle.Topology.Surfaces.SecantAngle

noncomputable section
open Set Metric Filter
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The actual continuous-logarithm definition of the angular invariant. -/
def logSecants : SecantLaw where
  angle := increment
  nz := fun hc hn he => (Opposes.mk hc hn he).ne_zero
  flip := fun hc hn he => (Opposes.mk hc hn he).reverse
  eq := fun ac an ae bc bn be _ hd hh =>
    (Opposes.mk ac an ae).compare (Opposes.mk bc bn be) hd hh

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {x : ℂ} {θ : ℝ → ℝ} {L : SecantLaw} {c d : ℝ}

/-- An angle for F in a positive collar is the same as its angle in
the ambient disk, even for a merely continuous strictly increasing
angular parameter. -/
theorem collar_compatible {F G : ℂ → S} (hx : x ∈ verticalBand)
    (hc : ContinuousOn θ (Icc 0 1)) (hm : StrictMonoOn θ (Icc 0 1))
    (hf : ContinuousOn F (ball 0 1)) (hi : InjOn F (ball 0 1))
    (hy : collarExp (reparam θ x) ∈ ball 0 1)
    (he : G =ᶠ[𝓝 x] F ∘ collarExp ∘ reparam θ)
    (ha : HasSecantAngle L G x c)
    (hb : HasSecantAngle L F (collarExp (reparam θ x)) d) : c = d := by
  let y := collarExp (reparam θ x)
  let a := F y
  let e := chartAt ℂ a
  have hex : G x = F y := he.self_of_nhds
  have ht : F y ∈ e.source := mem_chart_source ℂ _
  have ht' : G x ∈ e.source := by rw [hex];exact ht
  let V := ball 0 1 ∩ F ⁻¹' e.source
  have hv : V ∈ 𝓝 y := inter_mem (isOpen_ball.mem_nhds hy)
    (hf.continuousAt (isOpen_ball.mem_nhds hy) (e.open_source.mem_nhds ht))
  have hce : ContinuousOn (e ∘ F) V :=
    e.continuousOn.comp (hf.mono inter_subset_left) (fun _ h => h.2)
  have hie : InjOn (e ∘ F) V :=
    e.injOn.comp (hi.mono inter_subset_left) (fun _ h => h.2)
  obtain ⟨R,hR,h₁⟩ := Metric.mem_nhds_iff.mp he
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ),
      secants (e ∘ G) x r = secants ((e ∘ F) ∘ collarExp ∘ reparam θ) x r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)]
      with r hr hr'
    funext t
    have h₃ : G (nearEnd x r t) = (F ∘ collarExp ∘ reparam θ) (nearEnd x r t) :=
      h₁ (mem_ball.mpr (by rw [near_dist x (show 0 < r from hr) t];exact hr'))
    have h₄ : G (farEnd x r t) = (F ∘ collarExp ∘ reparam θ) (farEnd x r t) :=
      h₁ (mem_ball.mpr (by rw [far_dist x (show 0 < r from hr) t];exact hr'))
    exact congrArg₂ (· - ·) (congrArg e h₃) (congrArg e h₄)
  obtain ⟨r,h₃,h₄,h₅,h₆⟩ := ((ha a ht').and (h₂.and ((collar_angle L hc hm hx hv hce hie).and
    (hb a ht)))).exists
  exact h₃.symm.trans ((congrArg L.angle h₄).trans (h₅.trans h₆))

lemma collar_inside (θ : ℝ → ℝ) {z : ℂ} (hz : 0 < z.im) :
    collarExp (reparam θ z) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,collarExp,Complex.norm_exp,Real.exp_lt_one_iff]
  simpa [Complex.mul_re,reparam_im] using hz

lemma verticalBand_preconnected : IsPreconnected verticalBand := by
  have h : Convex ℝ verticalBand := by
    intro x hx y hy a b ha hb he
    change (a • x + b • y).re ∈ Ioo (0:ℝ) 1
    rw [Complex.add_re,Complex.smul_re,Complex.smul_re]
    exact convex_Ioo (0:ℝ) 1 (show x.re ∈ Ioo (0:ℝ) 1 from hx)
      (show y.re ∈ Ioo (0:ℝ) 1 from hy) ha hb he
  exact h.isPreconnected

/-- Two positive collars cannot occur on opposite sides of a common seam
in a complex curve. The interior disk and the seam chart are related
only by the two displayed equalities. -/
theorem no_positive_collar_pair [IsManifold 𝓘(ℂ,ℂ) ⊤ S] {F H : ℂ → S} {φ : ℝ → ℝ}
    (hf : ContinuousOn F (ball 0 1)) (hi : InjOn F (ball 0 1))
    (hh : ContinuousOn H verticalBand) (hj : InjOn H verticalBand)
    (hθ : ContinuousOn θ (Icc 0 1)) (hφ : ContinuousOn φ (Icc 0 1))
    (hm : StrictMonoOn θ (Icc 0 1)) (hn : StrictMonoOn φ (Icc 0 1))
    (hu : ∀ z ∈ verticalBand, 0 < z.im → H z = F (collarExp (reparam θ z)))
    (hl : ∀ z ∈ verticalBand, z.im < 0 → H z = F (collarExp (reparam φ (star z)))) :
    False := by
  let z : ℂ := ⟨1/2,1⟩
  have hz : z ∈ verticalBand := by
    change (1/2:ℝ) ∈ Ioo 0 1
    constructor <;> norm_num
  have hz' : star z ∈ verticalBand := by
    change (1/2:ℝ) ∈ Ioo 0 1
    constructor <;> norm_num
  have hzi : 0 < z.im := zero_lt_one
  obtain ⟨a,_,ha⟩ := logSecants.region_angle isOpen_ball isPreconnected_ball hf hi
    ⟨0,mem_ball_self zero_lt_one⟩
  obtain ⟨b,hb,hb'⟩ := logSecants.region_angle verticalBand_open verticalBand_preconnected
    hh hj ⟨z,hz⟩
  have hc : ∀ᶠ w in 𝓝 z, w ∈ verticalBand ∧ 0 < w.im :=
    inter_mem (verticalBand_open.mem_nhds hz)
      ((isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_im).mem_nhds hzi)
  have h₁ : b = a := by
    refine collar_compatible hz hθ hm hf hi (collar_inside θ hzi) ?_
      (hb' z hz) (ha _ (collar_inside θ hzi))
    filter_upwards [hc] with w hw
    exact hu w hw.1 hw.2
  have hneg := (hb' _ hz').reflect verticalBand_open hh hj hz'
  rw [star_star] at hneg
  have h₂ : -b = a := by
    refine collar_compatible hz hφ hn hf hi (collar_inside φ hzi) ?_
      hneg (ha _ (collar_inside φ hzi))
    filter_upwards [hc] with w hw
    have hw' : star w ∈ verticalBand := by
      change (star w).re ∈ Ioo (0:ℝ) 1
      simpa only [Complex.star_def,Complex.conj_re] using (show w.re ∈ Ioo (0:ℝ) 1 from hw.1)
    have him : (star w).im < 0 := by
      simpa only [Complex.star_def,Complex.conj_im,neg_lt_zero] using hw.2
    change H (star w) = F (collarExp (reparam φ w))
    rw [hl _ hw' him,star_star]
  exact hb (by linarith)

/-- The half-turn angle is an odd multiple of π. This statement does
not require a differentiable embedding or a choice of complex chart. -/
theorem secant_angle_odd [IsManifold 𝓘(ℂ,ℂ) ⊤ S] {U : Set ℂ} {F : ℂ → S}
    (hu : IsOpen U) (hp : IsPreconnected U) (hne : U.Nonempty)
    (hc : ContinuousOn F U) (hi : InjOn F U) :
    ∃ m : ℤ, ∀ z ∈ U, HasSecantAngle logSecants F z
      (Real.pi + (m:ℝ) * (2 * Real.pi)) := by
  obtain ⟨c,_,h⟩ := logSecants.region_angle hu hp hc hi hne
  obtain ⟨z,hz⟩ := hne
  let e := chartAt ℂ (F z)
  have ht : F z ∈ e.source := mem_chart_source ℂ _
  have hv : U ∩ F ⁻¹' e.source ∈ 𝓝 z :=
    inter_mem (hu.mem_nhds hz) (hc.continuousAt (hu.mem_nhds hz) (e.open_source.mem_nhds ht))
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨r,he,hr,hr'⟩ := ((h z hz (F z) ht).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), r < R from
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)))).exists
  have ca := e.continuousOn.comp (hc.mono (hs.trans inter_subset_left))
    (fun _ hy => (hs hy).2)
  have hn (t : I) : nearEnd z r t ∈ ball z R := mem_ball.mpr (by rw [near_dist _ hr];exact hr')
  have hf (t : I) : farEnd z r t ∈ ball z R := mem_ball.mpr (by rw [far_dist _ hr];exact hr')
  have hnz (t : I) : secants (e ∘ F) z r t ≠ 0 := sub_ne_zero.mpr (fun h' =>
    near_far _ hr t (hi (hs (hn t)).1 (hs (hf t)).1 (e.injOn (hs (hn t)).2 (hs (hf t)).2 h')))
  have ha : Opposes (secants (e ∘ F) z r) := ⟨secants_cont ca hn hf,hnz,secants_ends _ _ _⟩
  obtain ⟨m,hm⟩ := ha.odd_pi
  have he' : c = Real.pi + (m:ℝ) * (2 * Real.pi) := he.symm.trans hm
  exact ⟨m,fun u hu => he' ▸ h u hu⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
