import NonlinearBKNMorphism.Geometry.HarmonicMetric.KahlerVariation

/-!
# Constancy of a cscK path with a rigid normalization

If a set on which the potential is fixed determines the real potentials
of holomorphic gradients, each time derivative vanishes. This gives
constancy on the entire interval for both the potentials and the forms.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

set_option maxHeartbeats 1100000

variable (η : ℝ → Forms n Y) (Ω : Forms n Y) (p : ℝ → Y → ℝ)
    (ho : ∀ t, Kahler (η t))
    (hs : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => η q.1 c q.2) (univ ×ˢ c.dom))
    (hp : ∀ c : Patch n Y, ContDiffOn ℝ ∞
      (fun q : ℝ × Coord n => p q.1 (c.param q.2)) (univ ×ˢ c.dom))
    (he : ∀ t, ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v w,
      η t c x v w = Ω c x v w + 2 * ddc (p t) c x v w)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ r : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η t c) x = r)

    (cover : ∀ y : Y, ∃ c : Patch n Y, ∃ x ∈ c.dom, c.param x = y)
    (rigid : ∃ H : Set Y, (∀ y ∈ H, ∀ t : ℝ, p t y = p 0 y) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u : Y → ℝ,
        (∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom) →
        (∀ y ∈ H, u y = 0) →
        ∀ W : Patch n Y → Coord n → Coord n, PoissonFieldLaw W →
          (∀ c, ContDiffOn ℂ ∞ (W c) c.dom) →
          (∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
            η t c x (W c x) (Complex.I • v) = fderiv ℝ (u ∘ c.param) x v) →
          ∀ y, u y = 0)

include ho hs hp he hc rigid

include cover in
theorem variation_constant (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    p t = p 0 ∧ η t = η 0 := by
  obtain ⟨H,hH,hR⟩ := rigid
  have hzero (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) (y : Y) :
      deriv (fun r => p r y) s = 0 := by
    obtain ⟨hu,W,hW,hw,hg⟩ := holomorphic_gradient η Ω p ho hs hp he hc s h
    refine hR s h (fun z => deriv (fun r => p r z) s) hu ?_ W hW hw hg y
    intro z hz
    rw [show (fun r => p r z) = (fun _ : ℝ => p 0 z) from funext (hH z hz),deriv_const]
  have heq : p t = p 0 := by
    funext y
    obtain ⟨c,x,hx,rfl⟩ := cover y
    have hdiff : Differentiable ℝ (fun s => p s (c.param x)) := by
      intro s
      have hf := (hp c).contDiffAt ((isOpen_univ.prod c.openDom).mem_nhds
        (show (s,x) ∈ (univ : Set ℝ) ×ˢ c.dom from ⟨mem_univ _,hx⟩))
      exact (hf.differentiableAt (by simp)).comp s (f := fun r => (r,x))
        (differentiableAt_id.prodMk (differentiableAt_const x))
    refine constant_of_has_deriv_right_zero hdiff.continuous.continuousOn ?_ t ht
    intro s h
    exact (hzero s (mem_Icc_of_Ico h) (c.param x) ▸
      (hdiff s).hasDerivAt : HasDerivAt (fun r => p r (c.param x)) 0 s).hasDerivWithinAt
  refine ⟨heq,?_⟩
  funext c x
  by_cases hx : x ∈ c.dom
  · ext v w
    rw [he t c x hx,he 0 c x hx,heq]
  · exact (((ho t).1 c).2.1 x hx).trans (((ho 0).1 c).2.1 x hx).symm

include cover in
theorem variation_trivial : η 1 = η 0 :=
  (variation_constant η Ω p ho hs hp he hc cover rigid 1 (right_mem_Icc.mpr zero_le_one)).2

/-- The ordinary manifold hypotheses provide the covering patches. -/
theorem variation_trivial_of_rigid : η 1 = η 0 :=
  variation_trivial η Ω p ho hs hp he hc (fun y => patchCover y) rigid

end NonlinearBKNMorphism.Polarized.Jumping
end
