module
public import NonlinearBKNMorphism.Analysis.ChernLu.Green
import all NonlinearBKNMorphism.Analysis.ChernLu.Relative
import all NonlinearBKNMorphism.Analysis.Schwarz.Relative

/-!
# Extending the cotangent curvature estimate to vector coefficients
-/

public noncomputable section

open Complex MeasureTheory
open scoped Manifold ComplexConjugate

namespace NonlinearBKNMorphism.ChernLu.Frame

variable {E V T M ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [TopologicalSpace M] [ChartedSpace E M]
  {B : M → Module.Basis ι ℂ E} {v : M → ι → V} {p : M}
  (s : Frame B v p T)

/-- Lower bound on the scalar Hermitian quadratic form in a unitary coframe. -/
def LowerBound (K : ι → ι → ℂ) (c : ℝ) : Prop :=
  ∀ z : ι → ℂ, c * ∑ j, ‖z j‖ ^ 2 ≤
    ∑ j, (conj (z j) * ∑ k, K j k * z k).re

/-- K is the matrix of the contracted curvature on the first factor. -/
def CotangentMatrix (K : ι → ι → ℂ) : Prop :=
  let x := chartAt E p p
  ∀ (a : Columns ι V) (j : ι),
    (∑ i, (-I) • curv (s.P i) (s.Q i) (B p i) (I • B p i) x a : Columns ι V) j =
      ∑ k, K j k • a k

theorem tensor_lower_bound (e : OrthonormalBasis κ ℂ V)
    {K : ι → ι → ℂ} {c : ℝ} (h : LowerBound K c) (z : ι → V) :
    c * (∑ j, ‖z j‖ ^ 2) ≤
      ∑ j, (inner ℂ (z j) (∑ k, K j k • z k)).re := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ =>
    h (fun j => inner ℂ (e l) (z j))
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := κ))]
    at hsum
  simp only [e.sum_sq_norm_inner_right] at hsum
  refine hsum.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [← e.sum_inner_mul_inner (z j), re_sum]
  simp only [inner_sum, inner_smul_right, inner_conj_symm]

theorem base_lower_bound (e : OrthonormalBasis κ ℂ V)
    {K : ι → ι → ℂ} {c : ℝ} (hK : s.CotangentMatrix K) (hc : LowerBound K c) :
    c * Schwarz.energy v p ≤ s.base := by
  refine (tensor_lower_bound e hc (v p)).trans_eq ?_
  unfold base
  dsimp only
  rw [← re_sum, ← re_sum, ← sum_inner, ← conj_re (inner ℂ _ _), inner_conj_symm,
    PiLp.inner_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold CotangentMatrix at hK
  rw [hK]
  simp only [s.columns]

/-- In the flat product charts, zero energy means that the derivative of
the fibre map vanishes in every direction, independently of the basis. -/
theorem flat_iff_zero (t : Frame B v p V) (h : t.FlatChart) :
    fderiv ℂ t.u (chartAt E p p) = 0 ↔ Schwarz.energy v p = 0 := by
  rw [Schwarz.energy_zero]
  constructor
  · intro hd i
    rw [← h.2 i, hd]
    rfl
  · intro hz
    apply ContinuousLinearMap.ext
    intro r
    rw [← (B p).sum_repr r, map_sum]
    simp [h.2, hz]

variable [IsManifold 𝓘(ℝ,E) 2 M]

/-- Regularity of the energy is local even when the pointwise unitary
frames used to evaluate its individual columns vary discontinuously. -/
theorem energy_smooth (t : ∀ p, Frame B v p T)
    (ha : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (Schwarz.energy v) := by
  intro p
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (chartAt E p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  have hg := (((ha p).norm_sq (𝕜 := ℂ)).congr_of_eventuallyEq (t p).localNorm).contMDiffAt
  apply (hg.comp p hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
  simp [Function.comp_def, (chartAt E p).left_inv hq]

theorem schwarz_of_cotangent (t : ∀ p, Frame B v p V)
    (e : OrthonormalBasis κ ℂ V)
    (hh : ∀ p, (t p).Holomorphic) (hf : ∀ p, (t p).FlatChart)
    (hM : CompactSpace M ∨ Schwarz.OmoriYau B)
    {μ k : ℝ} (hm : 0 ≤ μ)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ LowerBound K (-μ))
    (hk : 0 < k) (hc : ∀ p r b, k * ‖r‖ ^ 2 * ‖b‖ ^ 2 ≤ -2 * (t p).bisectional r b) :
    Schwarz.TraceAndForm v (k⁻¹ * μ) ∧
      (μ = 0 → ∀ p, fderiv ℂ (t p).u (chartAt E p p) = 0) := by
  have h := relative_schwarz t hh hf hM (energy_smooth t fun p => (hh p).smooth) hm
    (fun p => by
      obtain ⟨_, hk', hl⟩ := hb p
      exact (t p).base_lower_bound e hk' hl) hk hc
  exact ⟨h.1, fun hz p => ((t p).flat_iff_zero (hf p)).mpr
    ((Schwarz.energy_zero v p).mpr (h.2 hz p))⟩

theorem royden_of_cotangent (t : ∀ p, Frame B v p V)
    (e : OrthonormalBasis κ ℂ V)
    (hh : ∀ p, (t p).Holomorphic) (hf : ∀ p, (t p).FlatChart)
    (hM : CompactSpace M ∨ Schwarz.OmoriYau B)
    {μ k : ℝ} (hm : 0 ≤ μ)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ LowerBound K (-μ))
    (R : M → Schwarz.KahlerTensor V) (hR : ∀ p x y, (t p).bisectional x y = -(R p).K x y)
    (hk : 0 < k) (hc : ∀ p x, k * ‖x‖ ^ 4 ≤ (R p).K x x)
    {d : ℕ} (hd : 0 < d)
    (hr : ∀ p, Module.finrank ℂ (Submodule.span ℂ (Set.range (v p))) ≤ d) :
    Schwarz.TraceAndForm v (μ * d / (k * (d + 1))) := by
  have hlu := chern_lu t hh hf
  rw [show (fun p => (t p).bisectional) = _ from funext fun p =>
    funext fun x => funext fun y => hR p x y] at hlu
  apply Schwarz.relativeYauRoyden B v R hM (energy_smooth t fun p => (hh p).smooth)
    hlu (fun p => (t p).grad_nonneg) hm _ hk hc hd hr
  intro p
  obtain ⟨_, hk', hl⟩ := hb p
  exact (t p).base_lower_bound e hk' hl


/-- Corollary 3.15 given the two Kähler Green formulas. The lower bound
is tested on scalar covectors and Griffiths seminegativity is tested on
arbitrary tangent and vertical vectors. The last conclusion holds for a
zero extension defect. -/
theorem compact_gap [MeasurableSpace M] [OpensMeasurableSpace M] [CompactSpace M]
    (ν : Measure M) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (t : ∀ p, Frame B v p T) (e : OrthonormalBasis κ ℂ V)
    (hG : Green ν t 0 0) (ha : ∀ p, ContDiffAt ℝ 2 (t p).a (chartAt E p p))
    (defect : M → ℝ) (he : ∀ p, defect p = (t p).barNorm)
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ p, ∃ K, (t p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (t p).GriffithsNonpositive)
    (hu : ∀ p, DifferentiableAt ℂ (t p).u (chartAt E p p)) :
    ((∫ p, (t p).primeNorm ∂ν) + (c/2) * (∫ p, Schwarz.energy v p ∂ν)
      ≤ ∫ p, defect p ∂ν) ∧ ((∀ p, defect p = 0) → ∀ p i, v p i = 0) := by
  have hl (p : M) : c * Schwarz.energy v p ≤ (t p).base := by
    obtain ⟨_, hk', hb'⟩ := hb p
    exact (t p).base_lower_bound e hk' hb'
  have hcont := (energy_smooth t ha).continuous
  have hi : Integrable (Schwarz.energy v) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun p => (t p).total) ν := by
    refine ((hG.intBar.sub hG.intPrime).const_mul 2).congr (Filter.Eventually.of_forall ?_)
    intro p
    simp only [Pi.sub_apply, trace_difference _ (ha p)]
    ring
  refine ⟨extension_defect_gap ν t hG ha defect he hl hcurv hu hi ht, ?_⟩
  intro hz
  exact horizontal_of_zero_defect ν t hG ha (fun p => (he p).symm.trans (hz p))
    hc hl hcurv hu hi ht hcont

end NonlinearBKNMorphism.ChernLu.Frame
