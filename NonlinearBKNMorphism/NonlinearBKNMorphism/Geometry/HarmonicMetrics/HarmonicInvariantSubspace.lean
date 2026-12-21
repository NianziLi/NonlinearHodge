import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SubspaceTraceForm
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.GramBasisComparison
import Batteries.Tactic.OpenPrivate

/-! Proposition 5.22, the invariant-subspace argument on a compact base.
For the functoriality assertion one must still apply this to matrix
representations encoding algebraic equations of the joint monodromy. -/

noncomputable section
open Filter Matrix
open scoped ContDiff Topology Manifold ComplexOrder Matrix.Norms.Frobenius
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow
open ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD transition)

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
open Siu

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open private lift_agreement smooth_change from
  NonlinearBKNMorphism.Geometry.HarmonicMetrics.SiuGlobalThreeForm

local instance flatSubTopology {n : ℕ} : TopologicalSpace (HMat n) := gramTopology
local instance flatSubModule {n : ℕ} : Module ℝ (HMat n) := gramModule

variable {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] {g : X → Bil E}
    {D Γ : Type*} [TopologicalSpace D] [SMul Γ D] [ContinuousConstSMul Γ D]
    {π : D → X} {H R : D → HMat n} {C : Matrix (Fin n) (Fin r) ℂ}

/-- A single real one-form on the base represents every local trace
in every local section of the cover. -/
theorem descend_subspace_trace (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    (hframe : ∀ γ : Γ, ∃ U V : HMat n, ∃ L : HMat r, U * V = 1 ∧ U * C = C * L ∧
        IsUnit L ∧ ∀ d, H (γ • d) = Uᴴ * H d * U)
    (hi : ∀ d, H d * R d = 1)
    (hloc : ∀ (p : X) (z : E), z ∈ (chartAt E p).target → ∀ τ : E → D,
      LiftGerm π p z τ → DifferentiableAt ℝ (H ∘ τ) z) :
    ∃ A : X → E →L[ℝ] ℝ, ∀ (p : X) (z : E), z ∈ (chartAt E p).target →
      ∀ τ : E → D, LiftGerm π p z τ →
      (fun w => (A ((chartAt E p).symm w)).comp (chartD p w)) =ᶠ[𝓝 z]
        subspaceTraceForm (H ∘ τ) (R ∘ τ) C := by
  choose σ hσ using fun p : X =>
    existsLiftGerm hc hs p ((chartAt E p).map_source (mem_chart_source E p))
  refine ⟨fun p => subspaceTraceForm (H ∘ σ p) (R ∘ σ p) C (chartAt E p p),?_⟩
  intro p z hz τ hτ
  unfold LiftGerm at hτ
  filter_upwards [(chartAt E p).open_target.mem_nhds hz,hτ.eventually_nhds] with w hw hτ'
  let q := (chartAt E p).symm w
  have hq : (chartAt E p).symm w ∈ (chartAt E q).source := mem_chart_source E q
  obtain ⟨γ,hγ⟩ := lift_agreement hc hπ ht hw hq hτ' (hσ q)
  obtain ⟨U,V,L,hU,hC,hL,hH⟩ := hframe γ
  have he : ∀ᶠ t in 𝓝 w, (H ∘ τ) t = Uᴴ * (H ∘ σ q) (transition p q t) * U := by
    filter_upwards [hγ] with t ht'
    rw [Function.comp_apply,ht',hH]
    rfl
  have hd := hloc q (chartAt E q q) ((chartAt E q).map_source
    (mem_chart_source E q)) (σ q) (hσ q)
  exact (subspaceTraceForm_frame (u := transition p q) (A := H ∘ σ q) (T := R ∘ σ q)
    (H := H ∘ τ) (R := R ∘ τ) ((smooth_change hw hq).differentiableAt (by simp))
    hd (hi _) (hi _) U V hU he hC hL).symm

variable [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- A monodromy-invariant subspace is preserved pointwise by the
logarithmic derivative of a harmonic metric. No invariant complement
of the subspace is assumed. -/
theorem harmonic_preserves_subspace (hg : IsSmoothRiemannianMetric E g)
    (hc : IsCoveringMap π) (hs : Function.Surjective π)
    (hπ : ∀ γ : Γ, ∀ d, π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b)
    (hC : Function.Injective C.mulVec)
    (hframe : ∀ γ : Γ, ∃ U V : HMat n, ∃ L : HMat r, U * V = 1 ∧ U * C = C * L ∧
        IsUnit L ∧ ∀ d, H (γ • d) = Uᴴ * H d * U)
    (hH : ∀ d, (H d).PosDef ∧ H d * R d = 1)
    (hh : sheetwiseEquation π g H R)
    {p : X} {z : E} (hz : z ∈ (chartAt E p).target)
    {τ : E → D} (hτ : LiftGerm π p z τ) (v : E) :
    ∃ M : HMat r, reductionForm (H ∘ τ) (R ∘ τ) z v * C = C * M := by
  obtain ⟨A,hA⟩ := descend_subspace_trace (E := E) (R := R)
    hc hs hπ ht hframe (fun d => (hH d).2)
    (fun q w hw σ hσ => (hh q w hw σ hσ).1.differentiableAt (by simp))
  let a := fun (q : X) (w : E) => (A ((chartAt E q).symm w)).comp (chartD q w)
  have ha (q : X) (w : E) (hw : w ∈ (chartAt E q).target) :
      ContDiffAt ℝ ∞ (a q) w := by
    obtain ⟨σ,hσ⟩ := existsLiftGerm hc hs q hw
    obtain ⟨dH,dR,_⟩ := hh q w hw σ hσ
    exact (subspaceTraceForm_smooth hC dH dR (hH _).1).congr_of_eventuallyEq (hA q w hw σ hσ)
  have hD (q : X) (w : E) (hw : w ∈ (chartAt E q).target)
      (σ : E → D) (hσ : LiftGerm π q w σ)
      (e : Fin (Module.finrank ℝ E) → E) (he : SpatialFrame (metricInChart g q) w e) :
      let P := subProjection (H (σ w)) C
      let B := reductionForm (H ∘ σ) (R ∘ σ) w
      (∑ i, (fderiv ℝ (a q) w (e i) (e i) -
        a q w (metricChristoffel (metricInChart g q) w (e i) (e i)))) =
        ∑ i, (P * B (e i) * (1 - P) * B (e i)).trace.re := by
    obtain ⟨dH,dR,harm⟩ := hh q w hw σ hσ
    have haσ : a q =ᶠ[𝓝 w] subspaceTraceForm (H ∘ σ) (R ∘ σ) C := hA q w hw σ hσ
    rw [haσ.fderiv_eq,haσ.self_of_nhds]
    exact subspaceTraceForm_divergence hC dH dR (Eventually.of_forall fun _ => (hH _).1)
      (hH _).2 e _ (harm e he)
  have hB (q : X) (w : E) (hw : w ∈ (chartAt E q).target)
      (σ : E → D) (hσ : LiftGerm π q w σ) (u : E) :
      let B := reductionForm (H ∘ σ) (R ∘ σ) w u
      Bᴴ * H (σ w) = H (σ w) * B :=
    B_selfAdjoint (H := H ∘ σ) (R := R ∘ σ) (Eventually.of_forall fun _ => (hH _).1)
      (hH _).2 ((hh q w hw σ hσ).1.differentiableAt (by simp)) u
  obtain ⟨e,he⟩ := spatialFrame_exists (g := metricInChart g p) (x := z)
    (fun _ _ => hg.1 _ _ _) (chart_positive hg.2.1 p hz)
  have hzero := form_trace_zero hg A a ha (fun _ _ _ => rfl) (by
    intro q w hw b hb
    obtain ⟨σ,hσ⟩ := existsLiftGerm hc hs q hw
    rw [hD q w hw σ hσ b hb]
    exact Finset.sum_nonneg fun i _ =>
      subProjection_trace_nonneg hC (hH _).1 (hB q w hw σ hσ (b i))) p z hz e he
  rw [hD p z hz τ hτ e he] at hzero
  let P := subProjection (H (τ z)) C
  let B := reductionForm (H ∘ τ) (R ∘ τ) z
  have h₀ (i : Fin (Module.finrank ℝ E)) : (1 - P) * B (e i) * C = 0 := by
    apply (subProjection_trace_zero hC (hH _).1 (hB p z hz τ hτ (e i))).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun j _ => subProjection_trace_nonneg hC (hH _).1 (hB p z hz τ hτ (e j)))).mp
        hzero.symm i (Finset.mem_univ _)
  have hv : (1 - P) * B v * C = 0 := by
    rw [← he.expand v,map_sum,Finset.mul_sum,Matrix.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,h₀,smul_zero]
  rw [sub_mul,one_mul,Matrix.sub_mul,sub_eq_zero] at hv
  refine ⟨(subGram (H (τ z)) C)⁻¹ * Cᴴ * H (τ z) * B v * C,hv.trans ?_⟩
  unfold P subProjection
  simp only [Matrix.mul_assoc]

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
