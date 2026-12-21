import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A uniqueness set for vector-valued holomorphic maps

A set need not be a submanifold. It suffices that the velocities of
real curves in the set span the complex tangent space in the indicated
two-term sense. Successively differentiating along the curves annihilates
all Fréchet derivatives, and the line Taylor formula then gives a germ
of vanishing.
-/

noncomputable section
namespace NonlinearBKNMorphism.TotallyReal

open NonlinearHodge.PaperGeometry Filter Set Metric
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A U : Set E} {f : E → F}

def tangent (A : Set E) (x : E) : Set E :=
  {v | ∃ c : ℝ → E, c 0 = x ∧ (∀ t, c t ∈ A) ∧ HasDerivAt c v 0}

/-- Vanishing on the real set kills its curve velocities. -/
theorem apply_tangent (ho : IsOpen U) (hz : ∀ x ∈ A ∩ U, f x = 0)
    {x : E} (hx : x ∈ U) (hf : DifferentiableAt ℂ f x)
    {v : E} (hv : v ∈ tangent A x) : fderiv ℂ f x v = 0 := by
  obtain ⟨c,rfl,ha,hc⟩ := hv
  have he : f ∘ c =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually (ho.eventually_mem hx)] with t ht
    exact hz _ ⟨ha t,ht⟩
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hc
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq he)

/-- Complex linearity upgrades the assertion to the full differential. -/
theorem differential (ho : IsOpen U) (hz : ∀ x ∈ A ∩ U, f x = 0)
    {x : E} (hx : x ∈ U) (hf : DifferentiableAt ℂ f x)
    (ht : ∀ v : E, ∃ a ∈ tangent A x, ∃ b ∈ tangent A x, v = a + Complex.I • b) :
    fderiv ℂ f x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨a,ha,b,hb,rfl⟩ := ht v
  rw [map_add,map_smul,apply_tangent ho hz hx hf ha,apply_tangent ho hz hx hf hb,
    smul_zero,add_zero]
  rfl

theorem jets (ho : IsOpen U) (hf : ContDiffOn ℂ ∞ f U)
    (hz : ∀ x ∈ A ∩ U, f x = 0)
    (ht : ∀ x ∈ A ∩ U, ∀ v : E, ∃ a ∈ tangent A x, ∃ b ∈ tangent A x,
      v = a + Complex.I • b) (n : ℕ) :
    ∀ x ∈ A ∩ U, iteratedFDeriv ℂ n f x = 0 := by
  induction n with
  | zero =>
    intro x hx
    apply norm_eq_zero.mp
    simp [hz x hx]
  | succ n ih =>
    intro x hx
    have hs : ContDiffAt ℂ ∞ f x := hf.contDiffAt (ho.mem_nhds hx.2)
    have hd := (hs.iteratedFDeriv_right (i := n) (m := ∞)
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤))).differentiableAt (by simp)
    apply norm_eq_zero.mp
    rw [← norm_fderiv_iteratedFDeriv,differential ho ih hx.2 hd (ht x hx)]
    exact norm_zero (E := E →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem eq_zero (ho : IsOpen U) (hc : IsPreconnected U) (hne : (A ∩ U).Nonempty)
    (hf : DifferentiableOn ℂ f U) (hz : ∀ x ∈ A ∩ U, f x = 0)
    (ht : ∀ x ∈ A ∩ U, ∀ v : E, ∃ a ∈ tangent A x, ∃ b ∈ tangent A x,
      v = a + Complex.I • b) : ∀ x ∈ U, f x = 0 := by
  let _ := FiniteDimensional.completeSpace ℂ F
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho hf
  have hs := MultiComplexRegularity.differentiableOn_contDiffOn_complex ho hf
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx.2
  have he : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hv : ‖y - x‖ < r := by rwa [← dist_eq_norm]
    have h := MultiComplex.hasSum_line (hs.mono hu) hv
    simp only [jets ho hs hz ht _ x hx,zero_apply,smul_zero,
      add_sub_cancel] at h
    exact h.unique hasSum_zero
  exact fun _ h => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx.2 he h

end NonlinearBKNMorphism.TotallyReal

