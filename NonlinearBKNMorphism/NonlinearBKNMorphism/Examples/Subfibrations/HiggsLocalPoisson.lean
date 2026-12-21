import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGeometricCriterion
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Topology.TietzeExtension

/-!
# Local primitives of real densities on a complex curve

The equation is normalized as Δu = 2F. Overlap compatibility of F
makes the local statement invariant under the original chart changes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian _root_.Metric
open scoped Topology ContDiff ContinuousMap

variable {S ι : Type*} [TopologicalSpace S] {E : Bundle S ι}
    {F G : ι → ℂ → ℝ} {p q : S → ℝ} {x : S}

/-- The Poisson equation at a point, tested in all charts through it. -/
def SolvesAt (E : Bundle S ι) (F : ι → ℂ → ℝ) (p : S → ℝ) (x : S) : Prop :=
  ∀ i, x ∈ (E.e i).source →
    ContDiffAt ℝ ∞ (p ∘ (E.e i).symm) (E.e i x) ∧
    Δ (p ∘ (E.e i).symm) (E.e i x) = 2 * F i (E.e i x)

theorem Density.solves_of_chart (hF : E.Density F) {j : ι} (hj : x ∈ (E.e j).source)
    (hp : ContDiffAt ℝ ∞ (p ∘ (E.e j).symm) (E.e j x))
    (he : Δ (p ∘ (E.e j).symm) (E.e j x) = 2 * F j (E.e j x)) : E.SolvesAt F p x := by
  intro i hi
  let g := E.e j ∘ (E.e i).symm
  let f := p ∘ (E.e j).symm
  have h : g (E.e i x) = E.e j x := by simp only [g,Function.comp_apply,(E.e i).left_inv hi]
  have ht : Tendsto (E.e i).symm (𝓝 (E.e i x)) (𝓝 x) := by
    simpa only [(E.e i).left_inv hi] using
      ((E.e i).continuousAt_symm ((E.e i).map_source hi)).tendsto
  have hfg : p ∘ (E.e i).symm =ᶠ[𝓝 (E.e i x)] f ∘ g := by
    filter_upwards [ht.eventually ((E.e j).open_source.eventually_mem hj)] with z hz
    simp only [f,g,Function.comp_apply,(E.e j).left_inv hz]
  have hc : AnalyticAt ℂ g (E.e i x) := E.analytic _ _ _ hi hj
  have hf : ContDiffAt ℝ ∞ f (g (E.e i x)) := h.symm ▸ hp
  refine ⟨(hf.comp _ (hc.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq hfg,?_⟩
  rw [(laplacian_congr_nhds hfg).eq_of_nhds,laplacian_hol hc hf,h,hF.change i j x hi hj]
  change normSq (E.jac i j x) * Δ (p ∘ (E.e j).symm) (E.e j x) = _
  rw [he,mul_left_comm]

theorem SolvesAt.linear (hp : E.SolvesAt F p x) (hq : E.SolvesAt G q x) (a b : ℝ) :
    E.SolvesAt (a • F + b • G) (a • p + b • q) x := by
  intro i hi
  obtain ⟨hs,hd⟩ := hp _ hi
  obtain ⟨ht,he⟩ := hq _ hi
  have h₁ : ContDiffAt ℝ ∞ (a • (p ∘ (E.e i).symm)) (E.e i x) := contDiffAt_const.smul hs
  have h₂ : ContDiffAt ℝ ∞ (b • (q ∘ (E.e i).symm)) (E.e i x) := contDiffAt_const.smul ht
  refine ⟨h₁.add h₂,?_⟩
  rw [show (a • p + b • q) ∘ (E.e i).symm =
    a • (p ∘ (E.e i).symm) + b • (q ∘ (E.e i).symm) from rfl,
    (h₁.of_le (m := 2) (by simp)).laplacian_add (h₂.of_le (by simp)),
    laplacian_smul _ (hs.of_le (by simp)),laplacian_smul _ (ht.of_le (by simp)),hd,he]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem solved_everywhere (h : ∀ x, E.SolvesAt F p x) : E.SmoothFunction p ∧
    ∀ i z, z ∈ (E.e i).target → Δ (p ∘ (E.e i).symm) z = 2 * F i z := by
  have hh (i : ι) (z : ℂ) (hz : z ∈ (E.e i).target) :
      ContDiffAt ℝ ∞ (p ∘ (E.e i).symm) z ∧ Δ (p ∘ (E.e i).symm) z = 2 * F i z := by
    simpa only [(E.e i).right_inv hz] using h _ i ((E.e i).map_target hz)
  exact ⟨fun i z hz => (hh i z hz).1,fun i z hz => (hh i z hz).2⟩

theorem harmonic_difference (hp : ∀ᶠ y in 𝓝 x, E.SolvesAt F p y)
    (hq : ∀ᶠ y in 𝓝 x, E.SolvesAt F q y) {i : ι} (hi : x ∈ (E.e i).source) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (E.e i x) ∧
      ∀ᶠ y in 𝓝 x, p y - q y = (f (E.e i y)).re := by
  let g := p ∘ (E.e i).symm - q ∘ (E.e i).symm
  have ht : Tendsto (E.e i).symm (𝓝 (E.e i x)) (𝓝 x) := by
    simpa only [(E.e i).left_inv hi] using
      ((E.e i).continuousAt_symm ((E.e i).map_source hi)).tendsto
  have h : HarmonicAt g (E.e i x) := by
    refine ⟨((hp.self_of_nhds _ hi).1.sub (hq.self_of_nhds _ hi).1).of_le (by simp),?_⟩
    filter_upwards [ht.eventually hp,ht.eventually hq,
      (E.e i).open_target.mem_nhds ((E.e i).map_source hi)] with z h₁ h₂ hz
    have h₁' := h₁ i ((E.e i).map_target hz)
    have h₂' := h₂ i ((E.e i).map_target hz)
    rw [(E.e i).right_inv hz] at h₁' h₂'
    rw [show g = p ∘ (E.e i).symm - q ∘ (E.e i).symm from rfl,
      (h₁'.1.of_le (m := 2) (by simp)).laplacian_sub (h₂'.1.of_le (by simp)),
      h₁'.2,h₂'.2,sub_self,Pi.zero_apply]
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h.eventually
  have hl : HarmonicOnNhd g (ball (E.e i x) r) := fun _ hz => hb hz
  obtain ⟨f,hf,he⟩ := hl.exists_analyticOnNhd_ball_re_eq
  refine ⟨f,hf _ (mem_ball_self hr),?_⟩
  filter_upwards [((E.e i).continuousAt hi).preimage_mem_nhds (ball_mem_nhds _ hr),
    (E.e i).open_source.mem_nhds hi] with y hy hy'
  refine Eq.trans ?_ (he (show E.e i y ∈ ball (E.e i x) r from hy)).symm
  simp only [g,Pi.sub_apply,Function.comp_apply,(E.e i).left_inv hy']

variable [T2Space S] [CompactSpace S]

theorem Density.local_continuous (hF : E.Density F) {i : ι} (hi : x ∈ (E.e i).source)
    {f : ℂ → ℝ} (hf : Continuous f)
    (he : ∀ᶠ z in 𝓝 (E.e i x), ContDiffAt ℝ ∞ f z ∧ Δ f z = 2 * F i z) :
    ∃ p : C(S,ℝ), ∀ᶠ y in 𝓝 x, E.SolvesAt F p y := by
  obtain ⟨K,hk,hc,hsub⟩ := exists_mem_nhds_isClosed_subset ((E.e i).open_source.mem_nhds hi)
  have hcont : ContinuousOn (f ∘ E.e i) K := hf.comp_continuousOn ((E.e i).continuousOn.mono hsub)
  obtain ⟨p,hp⟩ := ContinuousMap.exists_restrict_eq hc
    (⟨_,continuousOn_iff_continuous_domRestrict.mp hcont⟩ : C(K,ℝ))
  have hpe : (p : S → ℝ) =ᶠ[𝓝 x] f ∘ E.e i :=
    Eventually.mono hk fun y hy => DFunLike.congr_fun hp ⟨y,hy⟩
  refine ⟨p,?_⟩
  filter_upwards [hpe.eventuallyEq_nhds,((E.e i).continuousAt hi).eventually he,
    (E.e i).open_source.mem_nhds hi] with y hy hy' hyi
  have ht : Tendsto (E.e i).symm (𝓝 (E.e i y)) (𝓝 y) := by
    simpa only [(E.e i).left_inv hyi] using
      ((E.e i).continuousAt_symm ((E.e i).map_source hyi)).tendsto
  have hx : p ∘ (E.e i).symm =ᶠ[𝓝 (E.e i y)] f := by
    filter_upwards [ht.eventually hy,(E.e i).open_target.mem_nhds
      ((E.e i).map_source hyi)] with z hz hz'
    rw [Function.comp_apply,hz,Function.comp_apply,(E.e i).right_inv hz']
  exact hF.solves_of_chart hyi (hy'.1.congr_of_eventuallyEq hx)
    ((laplacian_congr_nhds hx).eq_of_nhds.trans hy'.2)

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
