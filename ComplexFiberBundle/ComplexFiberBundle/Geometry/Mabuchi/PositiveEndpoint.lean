import ComplexFiberBundle.Geometry.Mabuchi.DdcCyclic
import ComplexFiberBundle.Geometry.Mabuchi.DdcOverlap
import ComplexFiberBundle.Geometry.Mabuchi.WeakEnvelope

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u : Y → ℝ}

/-- The factor one half converts the unscaled differential to i∂∂̄. -/
theorem deformed_half (Ω : Forms n Y) (u : Y → ℝ) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) (a b : Coord n) :
    deformed Ω (1/2) u c z a b = Ω c z a b + ddc u c z a b := by
  rw [deformed, indicator_of_mem hz]
  change Ω c z a b + 1 / 2 * delta (u ∘ c.param) z a b = _
  rw [delta_apply,ddc]
  ring

private lemma smooth_scale_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coord n → E} {z : Coord n} (a : ℝ) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun y => a • f y) z := contDiffAt_const.smul hf

/-- On each patch the zero extension agrees locally with the smooth
deformation. Closedness follows by adding the two cyclic identities. -/
theorem local_kahler_of_positive (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (c : Patch n Y) (hp : ∀ z ∈ c.dom, ∀ w : Coord n, w ≠ 0 →
      0 < Ω c z w (Complex.I • w) + ddc u c z w (Complex.I • w)) :
    LocalKahler c.dom (deformed Ω (1/2) u c) := by
  have hg (z : Coord n) (hz : z ∈ c.dom) :
      deformed Ω (1/2) u c =ᶠ[𝓝 z] perturb Ω u (1/2) c := by
    filter_upwards [c.openDom.mem_nhds hz] with x hx
    exact indicator_of_mem hx _
  have h₁ (z : Coord n) (hz : z ∈ c.dom) : ContDiffAt ℝ ∞ (Ω c) z :=
    (hΩ.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have h₂ (z : Coord n) (hz : z ∈ c.dom) : ContDiffAt ℝ ∞ (u ∘ c.param) z :=
    (hu.2 c).contDiffAt (c.openDom.mem_nhds hz)
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have ht : ContDiffAt ℝ ∞ (perturb Ω u (1/2) c) z :=
      (h₁ z hz).add (smooth_scale_at (1/2) (delta_smooth_at (h₂ z hz)))
    exact (ht.congr_of_eventuallyEq (hg z hz)).contDiffWithinAt
  · intro z hz
    exact indicator_of_notMem hz _
  intro z hz
  obtain ⟨halt,hJ,_,hcy⟩ := (hΩ.1 c).2.2 z hz
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    rw [deformed_half Ω u c hz,halt,ddc]
    simp
  · intro a b
    rw [deformed_half Ω u c hz,deformed_half Ω u c hz,hJ]
    exact congrArg (fun r : ℝ => Ω c z a b + r/2) (delta_invariant (h₂ z hz) a b)
  · intro a ha
    rw [deformed_half Ω u c hz]
    exact hp z hz a ha
  · intro a b d
    have hd : fderiv ℝ (deformed Ω (1/2) u c) z = fderiv ℝ (Ω c) z +
        (1/2:ℝ) • fderiv ℝ (delta (u ∘ c.param)) z := by
      rw [(hg z hz).fderiv_eq]
      exact (((h₁ z hz).differentiableAt (by simp)).hasFDerivAt.add
        (((delta_smooth_at (h₂ z hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
          (1/2:ℝ))).fderiv
    rw [hd]
    simp only [add_apply,smul_apply,smul_eq_mul]
    linear_combination hcy a b d + (1/2:ℝ) * delta_cyclic (h₂ z hz) a b d

/-- Strict coordinate positivity supplies the entire Kähler form required
of an endpoint, including its transformation law under all patch overlaps. -/
theorem endpoint_of_positive (hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hp : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ w : Coord n, w ≠ 0 →
      0 < Ω c z w (Complex.I • w) + ddc u c z w (Complex.I • w)) : Endpoint Ω u := by
  refine ⟨hΩ,hu,deformed Ω (1/2) u,⟨fun c => local_kahler_of_positive hΩ hu c (hp c),?_⟩,
    fun c _ hz => deformed_half Ω u c hz⟩
  intro c d z g hz hw hg he a b
  rw [deformed_half Ω u c hz,deformed_half Ω u d hw,hΩ.2 c d z g hz hw hg he,
    ddc_overlap c d hz hw hg he ((hu.2 d).contDiffAt (d.openDom.mem_nhds hw))]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
