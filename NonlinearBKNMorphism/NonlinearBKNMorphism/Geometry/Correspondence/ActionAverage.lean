import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner averaging for a local holomorphic action

The action is written in one chart around a fixed point. The equations
are required only on a common open neighborhood. The argument uses left
Haar measure and averages the translates by the inverse group elements.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace Set
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A compact family of local action maps in coordinates. Values outside
the common chart domain are arbitrary, subject to the local action law. -/
structure LocalHolAction (K : Type*) [Group K] [TopologicalSpace K] (p : E) (U : Set E) where
  act : K → E → E
  isOpen : IsOpen U
  mem : p ∈ U
  fix : ∀ k, act k p = p
  one : ∀ x ∈ U, act 1 x = x
  mul : ∀ g h, ∀ x ∈ U, act g (act h x) = act (g * h) x
  cont : ContinuousOn (fun z : E × K => act z.2 z.1) (U ×ˢ univ)
  hol : ∀ k, DifferentiableOn ℂ (act k) U
  deriv : ContinuousOn (fun z : E × K => fderiv ℂ (act z.2) z.1) (U ×ˢ univ)

namespace LocalHolAction

variable {K : Type*} [Group K] [TopologicalSpace K] {p : E} {U : Set E}
    (a : LocalHolAction K p U)

def tangent (k : K) : E →L[ℂ] E := fderiv ℂ (a.act k) p

theorem diff (k : K) {x : E} (hx : x ∈ U) : DifferentiableAt ℂ (a.act k) x :=
  (a.hol k).differentiableAt (a.isOpen.mem_nhds hx)

theorem tangent_mul (g h : K) :
    a.tangent (g * h) = (a.tangent g).comp (a.tangent h) := by
  have e : a.act (g * h) =ᶠ[𝓝 p] a.act g ∘ a.act h := by
    filter_upwards [a.isOpen.mem_nhds a.mem] with x hx using (a.mul g h x hx).symm
  have hg : DifferentiableAt ℂ (a.act g) (a.act h p) := a.diff g (by rw [a.fix]; exact a.mem)
  unfold tangent
  rw [e.fderiv_eq, fderiv_comp p hg (a.diff h a.mem), a.fix]

theorem tangent_one : a.tangent 1 = ContinuousLinearMap.id ℂ E := by
  have e : a.act 1 =ᶠ[𝓝 p] id := by
    filter_upwards [a.isOpen.mem_nhds a.mem] with x hx using a.one x hx
  unfold tangent
  rw [e.fderiv_eq, fderiv_id]

theorem tangent_cont : Continuous a.tangent := by
  rw [← continuousOn_univ]
  exact a.deriv.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ => ⟨a.mem, mem_univ _⟩)

/-- The integrand for left Haar measure. -/
def term (x : E) (k : K) := a.tangent k (a.act k⁻¹ x - p)

theorem term_deriv (k : K) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => a.term y k)
      ((a.tangent k).comp (fderiv ℂ (a.act k⁻¹) x)) x :=
  (a.tangent k).hasFDerivAt.comp x ((a.diff k⁻¹ hx).hasFDerivAt.sub_const p)

variable [IsTopologicalGroup K]

theorem term_cont :
    ContinuousOn a.term.uncurry (U ×ˢ univ) := by
  have h : ContinuousOn (fun z : E × K => a.act z.2⁻¹ z.1) (U ×ˢ univ) :=
    a.cont.comp (continuous_fst.prodMk continuous_snd.inv).continuousOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  exact (a.tangent_cont.comp continuous_snd).continuousOn.clm_apply (h.sub continuousOn_const)

theorem term_deriv_cont :
    ContinuousOn (fun z : E × K => fderiv ℂ (fun y => a.term y z.2) z.1) (U ×ˢ univ) := by
  have h : ContinuousOn (fun z : E × K => fderiv ℂ (a.act z.2⁻¹) z.1) (U ×ˢ univ) :=
    a.deriv.comp (continuous_fst.prodMk continuous_snd.inv).continuousOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  exact ((a.tangent_cont.comp continuous_snd).continuousOn.clm_comp h).congr
    (fun z hz => (a.term_deriv z.2 hz.1).fderiv)

variable [CompactSpace K]

section Integration

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsProbabilityMeasure μ]

/-- The Bochner coordinate before restriction to an invariant neighborhood. -/
def average (x : E) := ∫ k, a.term x k ∂μ

theorem average_deriv {x : E} (hx : x ∈ U) :
    HasFDerivAt (a.average μ)
      (∫ k, fderiv ℂ (fun y => a.term y k) x ∂μ) x := by
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv (μ := μ) (𝕜 := ℂ)
    (F := a.term) (a.isOpen.mem_nhds hx) isCompact_univ MeasurableSet.univ
    (measure_ne_top μ _) (Subset.rfl) a.term_cont
    (fun k _ y hy => (a.term_deriv k hy).differentiableAt.differentiableWithinAt)
    a.term_deriv_cont
  rw [Measure.restrict_univ] at hd
  exact hd

theorem average_hol : DifferentiableOn ℂ (a.average μ) U :=
  fun _ hx => (a.average_deriv μ hx).differentiableAt.differentiableWithinAt

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure μ] in
theorem average_zero : a.average μ p = 0 := by
  simp [average, term, a.fix]

variable [FiniteDimensional ℂ E]

theorem average_identity : fderiv ℂ (a.average μ) p = ContinuousLinearMap.id ℂ E := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have e (k : K) : fderiv ℂ (fun y => a.term y k) p = ContinuousLinearMap.id ℂ E := by
    rw [(a.term_deriv k a.mem).fderiv]
    change (a.tangent k).comp (a.tangent k⁻¹) = _
    rw [← a.tangent_mul, mul_inv_cancel, a.tangent_one]
  rw [(a.average_deriv μ a.mem).fderiv]
  simp [e]

theorem average_equivariant [IsMulLeftInvariant μ] {x : E} (hx : x ∈ U) (g : K) :
    a.average μ (a.act g x) = a.tangent g (a.average μ x) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  have hi : Integrable (a.term x) μ :=
    (continuousOn_univ.mp (a.term_cont.uncurry_left x hx)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold average
  rw [← integral_mul_left_eq_self (μ := μ) (a.term (a.act g x)) g,
    ← (a.tangent g).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with k
  unfold term
  rw [a.tangent_mul, a.mul _ _ x hx, mul_inv_rev, inv_mul_cancel_right,
    ContinuousLinearMap.comp_apply]

end Integration

variable [FiniteDimensional ℂ E]

/-- The normalized Haar average is holomorphic and intertwines the action
with its derivative at the fixed point, with identity first jet. -/
theorem exists_average :
    ∃ f : E → E, DifferentiableOn ℂ f U ∧ f p = 0 ∧
      fderiv ℂ f p = ContinuousLinearMap.id ℂ E ∧
      ∀ x ∈ U, ∀ k, f (a.act k x) = a.tangent k (f x) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let μ := haarMeasure (⊤ : PositiveCompacts K)
  let : IsProbabilityMeasure μ :=
    ⟨by simpa only [PositiveCompacts.coe_top] using
      (haarMeasure_self (K₀ := (⊤ : PositiveCompacts K)))⟩
  exact ⟨a.average μ, a.average_hol μ, a.average_zero μ, a.average_identity μ,
    fun _ hx k => a.average_equivariant μ hx k⟩

end LocalHolAction
end NonlinearBKNMorphism.ProjectiveMonodromy
