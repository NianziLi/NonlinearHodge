import NonlinearBKNMorphism.Cohomology.Transgression.PushDerivative
import NonlinearBKNMorphism.Cohomology.Transgression.GlobalTransgression
import NonlinearBKNMorphism.Cohomology.Transgression.PowerPrimitive

/-!
# Closed and exact transgressions

Fiber integration commutes with exterior differentiation. In particular
it carries a primitive of the difference of the two exterior powers to a
global primitive of the difference of the corresponding transgressions.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.SubmersionAtlas

open MeasureTheory Filter Set Coupling.Global
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [TopologicalSpace S]
    [MeasurableSpace B] [MeasurableSpace V] [MeasurableSpace X]
    {μ : Measure X} {τ : Measure B} {ν : Measure V} {f : X → S}
    {q : OpenPartialHomeomorph S B}
    (P : SubmersionAtlas μ τ ν f q)
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    {k : ℕ} (e : Module.Basis (Fin (2*k)) ℝ V)
    (O α : Subfibrations.TwoForm (B × V) X)
    {l : ℕ} (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)
    (a : Fin l → B)

variable [ChartedSpace B S] [BorelSpace V] [ν.IsAddHaarMeasure]
    {P e O γ} (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

include hf in
theorem Orients.chartPush_exact (ho : P.Orients e O) (hg : P.RegularForm γ)
    {ρ σ : X → (B × V) [⋀^Fin (2*k+(l+1))]→L[ℝ] ℝ}
    (hr : P.RegularForm ρ) (hs : P.RegularForm σ)
    (hd : ∀ i t, t ∈ (P.patch i).chart.target →
      extDeriv (P.inProduct γ i) t = P.inProduct ρ i t - P.inProduct σ i t)
    {y : B} (hy : y ∈ q.target) :
    extDeriv (P.chartPush e O γ) y = P.chartPush e O ρ y - P.chartPush e O σ y := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [ho.chartPush_extDeriv hf hg hy,ContinuousAlternatingMap.sub_apply,
    ho.chartPush_apply u hr hy, ho.chartPush_apply u hs hy, pushForm,pushForm,
    ← fiberIntegral_sub (ho.form_regular u hr) (ho.form_regular u hs) hy]
  apply fiberIntegral_congr
  intro i z hz
  rw [hd i _ hz]
  unfold formCoeff relativeEval
  rw [ContinuousAlternatingMap.sub_apply,mul_sub]

end NonlinearBKNMorphism.Bochner.SubmersionAtlas

namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    {α β : Subfibrations.TwoForm (B × V) X}
    (hα : Subfibrations.SmoothTwo α) (cα : Subfibrations.ClosedTwo α)

include hf hα cα

omit hf in
theorem powerField_closed (m : ℕ) (p : S) (i : Fin (A.atlas p).count)
    (t : B × V) (ht : t ∈ ((A.atlas p).patch i).chart.target) :
    extDeriv ((A.atlas p).inProduct (powerField α m) i) t = 0 := by
  rw [powerField_inProduct]
  exact ClosedPowerOn.plot (closedPowerOn_of_closed hα cα m) hα ((A.atlas p).patch i).chart.open_target
    ((A.atlas p).inverse i) t ht

theorem volume_d_zero (p : S) (y : B) (hy : y ∈ (A.q p).target) :
    extDeriv ((A.atlas p).chartPush (l := 0) e O (powerField α k)) y = 0 :=
  (A.orients p).chartPush_closed hf (A.regular_power hα k p)
    (A.powerField_closed hα cα k p) hy

theorem raw_closed : Subfibrations.ClosedTwo (A.raw α) := by
  apply closedTwo_of_charts A.q A.mem A.forward A.inverse (A.raw_smooth_charts hα)
  intro p y hy
  have he : plot (A.raw α) (A.q p).symm =ᶠ[𝓝 y]
      ((k:ℝ)+1)⁻¹ • (A.atlas p).chartPush (l := 2) e O (powerField α (k+1)) := by
    filter_upwards [(A.q p).open_target.mem_nhds hy] with z hz
    exact A.plot_raw hα p hz
  rw [he.extDeriv_eq,extDeriv_smul,(A.orients p).chartPush_closed hf
    (A.regular_power hα (k+1) p) (A.powerField_closed hα cα (k+1) p) hy,
    smul_zero]

/-- Exact changes of closed two-forms induce exact changes of the
normalized transgressions. -/
theorem raw_exact_sub (hβ : Subfibrations.SmoothTwo β) (cβ : Subfibrations.ClosedTwo β)
    (h : ExactTwo (α - β)) : ExactTwo (A.raw α - A.raw β) := by
  obtain ⟨σ,hσ⟩ := exact_power_sub k hα cα hβ cβ h
  have hg : A.Regular σ := fun p i t ht =>
    (hσ _ _ ((A.atlas p).patch i).chart.open_target ((A.atlas p).inverse i) t ht).1
  let r := ((k:ℝ)+1)⁻¹
  let η : S → B →L[ℝ] ℝ := fun s => asOne.symm (r • A.pushforward (l := 1) σ s)
  have he (p : S) (y : B) (hy : y ∈ (A.q p).target) :
      (asOne ∘ plotOne η (A.q p).symm) y = r • (A.atlas p).chartPush (l := 1) e O σ y := by
    rw [← A.pushforward_chart hg p y hy]
    apply ContinuousAlternatingMap.ext
    intro v
    have hη : asOne (η ((A.q p).symm y)) =
        r • A.pushforward (l := 1) σ ((A.q p).symm y) := asOne.apply_symm_apply _
    exact DFunLike.congr_fun hη (D B B (A.q p).symm y ∘ v)
  refine ⟨η,primitiveOf_of_charts A.q A.mem A.forward A.inverse ?_ ?_⟩
  · intro p
    exact (((A.orients p).chartPush_smooth (hg p)).const_smul r).congr (he p)
  · intro p y hy
    have he' : asOne ∘ plotOne η (A.q p).symm =ᶠ[𝓝 y]
        r • (A.atlas p).chartPush (l := 1) e O σ := by
      filter_upwards [(A.q p).open_target.mem_nhds hy] with z hz
      exact he p z hz
    have hd (i : Fin (A.atlas p).count) (t : B × V)
        (ht : t ∈ ((A.atlas p).patch i).chart.target) :
        extDeriv ((A.atlas p).inProduct σ i) t =
          (A.atlas p).inProduct (powerField α (k+1)) i t -
          (A.atlas p).inProduct (powerField β (k+1)) i t := by
      rw [powerField_inProduct,powerField_inProduct]
      exact (hσ _ _ ((A.atlas p).patch i).chart.open_target ((A.atlas p).inverse i) t ht).2
    change extDeriv _ y = plot (A.raw α) (A.q p).symm y - plot (A.raw β) (A.q p).symm y
    rw [he'.extDeriv_eq,extDeriv_smul,(A.orients p).chartPush_exact hf (hg p)
      (A.regular_power hα (k+1) p) (A.regular_power hβ (k+1) p) hd hy,
      smul_sub,A.plot_raw hα p hy,A.plot_raw hβ p hy]

end NonlinearBKNMorphism.Bochner.FiberAtlas

