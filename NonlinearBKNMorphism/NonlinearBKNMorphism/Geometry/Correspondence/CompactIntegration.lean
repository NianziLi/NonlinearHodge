import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integration over compact parameter spaces

Only the first variable needs a differential structure. Near each parameter
the family is the restriction of a smooth function through a continuous
map to an ambient space. This property is inherited by each partial
derivative. In particular differentiation of every order, and the exterior
derivative on forms, commute with compact averaging.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open MeasureTheory Filter Set
open scoped Topology ContDiff

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K]
    {U : Set E} {f : E → K → F}

/-- A continuous parameter need only admit a local smooth ambient
description. The parameter map itself need not be differentiable. -/
def SmoothFamily (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : Set E) (f : E → K → F) : Prop :=
  ∀ k : K, ∃ (a : K → W) (g : E → W → F), ContinuousAt a k ∧
    ContDiffOn ℝ ∞ g.uncurry (U ×ˢ univ) ∧
    ∀ᶠ l in 𝓝 k, ∀ x ∈ U, f x l = g x (a l)

namespace SmoothFamily

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : SmoothFamily W U f) (ho : IsOpen U)

include h ho

theorem continuous : ContinuousOn f.uncurry (U ×ˢ univ) := by
  rintro ⟨x,k⟩ hx
  obtain ⟨a,g,ha,hg,he⟩ := h k
  have hc : ContinuousAt (fun z : E × K => (z.1,a z.2)) (x,k) :=
    continuousAt_fst.prodMk (ha.comp continuousAt_snd)
  have ht : ContinuousAt g.uncurry (x,a k) :=
    hg.continuousOn.continuousAt ((ho.prod isOpen_univ).mem_nhds ⟨hx.1,mem_univ _⟩)
  apply ContinuousAt.continuousWithinAt
  apply (ht.comp (f := fun z : E × K => (z.1,a z.2)) hc).congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd (p := (x,k))).eventually he,
    (continuousAt_fst (p := (x,k))).eventually (ho.eventually_mem hx.1)]
    with z hz hu using hz z.1 hu

omit ho in
theorem slice (k : K) : ContDiffOn ℝ ∞ (fun x => f x k) U := by
  obtain ⟨a,g,_,hg,he⟩ := h k
  have hs : ContDiffOn ℝ ∞ (fun x : E => (x,a k)) U :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  exact (hg.comp hs (fun x hx => ⟨hx,mem_univ _⟩)).congr
    (fun x hx => he.self_of_nhds x hx)

theorem derivative :
    SmoothFamily W U (fun x k => fderiv ℝ (fun y => f y k) x) := by
  intro k
  obtain ⟨a,g,ha,hg,he⟩ := h k
  refine ⟨a,fun x z => fderiv ℝ (fun y => g y z) x,ha,?_,?_⟩
  · exact ContDiffOn.fderiv_left (f := g) ho (n := ∞) (by simpa using hg)
  · filter_upwards [he] with l hl x hx
    exact ((show EqOn (fun y => f y l) (fun y => g y (a l)) U from
      fun y hy => hl y hy).eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq

variable [MeasurableSpace K] [OpensMeasurableSpace K] [CompactSpace K]
    (μ : Measure K) [IsFiniteMeasure μ]

theorem integrable {x : E} (hx : x ∈ U) : Integrable (f x) μ :=
  (continuousOn_univ.mp ((h.continuous ho).uncurry_left x hx)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_derivative {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ k, f y k ∂μ)
      (∫ k, fderiv ℝ (fun y => f y k) x ∂μ) x := by
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (𝕜 := ℝ)
    (F := f) (ho.mem_nhds hx) isCompact_univ MeasurableSet.univ
    (measure_ne_top μ _) (Subset.rfl) (h.continuous ho)
    (fun k _ => (h.slice k).differentiableOn (by simp)) ((h.derivative ho).continuous ho)
  rw [Measure.restrict_univ] at hd
  exact hd

theorem integral_smooth : ContDiffOn ℝ ∞ (fun x => ∫ k, f x k ∂μ) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (h.integral_derivative ho μ hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun x hx => (h.integral_derivative ho μ hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    exact (ih (h.derivative ho)).congr (fun x hx => (h.integral_derivative ho μ hx).fderiv)

omit h in
theorem integral_extDeriv {n : ℕ} {Ω : E → K → E [⋀^Fin n]→L[ℝ] ℝ}
    (hΩ : SmoothFamily W U Ω) {x : E} (hx : x ∈ U) :
    extDeriv (fun z => ∫ k, Ω z k ∂μ) x =
      ∫ k, extDeriv (fun z => Ω z k) x ∂μ := by
  unfold extDeriv ContinuousAlternatingMap.alternatizeUncurryFin
  rw [(hΩ.integral_derivative ho μ hx).fderiv]
  symm
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).integral_comp_comm
    ((hΩ.derivative ho).integrable ho μ hx)

end SmoothFamily
end NonlinearBKNMorphism.ProjectiveMonodromy
