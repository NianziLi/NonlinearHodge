import Mathlib
import ComplexFiberBundle.Geometry.HodgeVariation.WeakBarData

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U : Set ℂ} {u f g : ℂ → ℂ}

/-- Smooth compactly supported complex tests subordinate to U. -/
structure BarTest (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  sub : tsupport f ⊆ U

theorem BarTest.mul (hf : BarTest U f) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    BarTest U (f * g) := by
  refine ⟨?_,hf.compact.mul_right,(tsupport_mul_subset_left (f := f) (g := g)).trans hf.sub⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ U
  · exact hf.smooth.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds h))
  · have he : f*g =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hn => h (hf.sub (tsupport_mul_subset_left (f := f) (g := g) hn))
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem BarTest.conjugate (hf : BarTest U f) : BarTest U (fun z => conj (f z)) := by
  have hs : tsupport (fun z => conj (f z)) ⊆ tsupport f := by
    exact tsupport_comp_subset (g := fun z : ℂ => conj z) (by simp) _
  exact ⟨Complex.conjCLE.contDiff.comp hf.smooth,
    IsCompact.of_isClosed_subset hf.compact (isClosed_tsupport _) hs,hs.trans hf.sub⟩

theorem BarTest.bar (hf : BarTest U f) : BarTest U (dbar f) := by
  have hs : tsupport (dbar f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro z hz
    by_contra h
    exact hz (by simp [dbar,fderiv_of_notMem_tsupport ℝ h])
  refine ⟨?_,IsCompact.of_isClosed_subset hf.compact (isClosed_tsupport _) hs,hs.trans hf.sub⟩
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
  exact (contDiff_const (c := (2:ℂ)⁻¹)).smul ((hd.clm_apply (contDiff_const (c := (1:ℂ)))).add
    ((contDiff_const (c := I)).smul (hd.clm_apply (contDiff_const (c := I)))))

theorem BarTest.mul_memLp (hf : BarTest U f)
    (hu : ∀ K, IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K)) :
    MemLp (f * u) 2 volume := by
  have hu' : MemLp ((tsupport f).indicator u) 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet.nullMeasurableSet).mpr
      (hu _ hf.compact hf.sub)
  have he : f * u = fun z => f z * (tsupport f).indicator u z := by
    funext z
    by_cases h : z ∈ tsupport f
    · simp [h]
    · simp [h,image_eq_zero_of_notMem_tsupport h]
  rw [he]
  exact (hf.smooth.continuous.memLp_top_of_hasCompactSupport hf.compact volume).mul hu'

theorem BarTest.integral_zero (hf : BarTest U f) : (∫ z, dbar f z) = 0 := by
  have hi : Integrable (dbar f) volume :=
    hf.bar.smooth.continuous.integrable_of_hasCompactSupport hf.bar.compact
  have hre (u : ℂ → ℂ) (h : BarTest U u) (hi : Integrable (dbar u) volume) :
      (∫ z, dbar u z).re = 0 := by
    have e := integral_real_dbar u (h.smooth.of_le (by simp)) _ h.compact
      (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
    exact (integral_re hi).symm.trans e
  have hI : BarTest U (fun z => I * f z) :=
    ⟨contDiff_const.mul hf.smooth, hf.compact.mul_left (f := fun _ => I), (tsupport_mul_subset_right (f := fun _ => I)).trans hf.sub⟩
  have he : dbar (fun z => I * f z) = fun z => I * dbar f z := by
    funext z
    rw [dbar_mul (f := fun _ => I) (differentiableAt_const _) (hf.smooth.differentiable (by simp) z),
      dbar_hol (differentiableAt_const _),zero_mul,zero_add]
  have him := hre _ hI (he.symm ▸ hi.const_mul I)
  rw [he,integral_const_mul] at him
  exact Complex.ext (hre _ hf hi) (by simpa using him)

theorem WeakBar.of_smooth (hu : ContDiff ℝ ∞ u) : WeakBar U u (dbar u) := by
  intro φ hφ hc hs
  have h : BarTest U (fun z => u z * φ z) :=
    ⟨hu.mul hφ,hc.mul_left (f := u),(tsupport_mul_subset_right (f := u)).trans hs⟩
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h.integral_zero
  rw [dbar_mul (hu.differentiable (by simp) z) (hφ.differentiable (by simp) z),add_comm]

theorem WeakBar.cutoff (h : WeakBar U u g) (hf : BarTest U f) :
    WeakBar univ (f * u) (dbar f * u + f * g) := by
  intro φ hφ hc _
  specialize h (fun z => f z * φ z) (hf.smooth.mul hφ) (hf.compact.mul_right (f' := φ))
    ((tsupport_mul_subset_left (g := φ)).trans hf.sub)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
  rw [dbar_mul (hf.smooth.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
end
