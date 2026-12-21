import NonlinearBKNMorphism.Analysis.ChernLu.TensorCurrent
import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Integrated relative BKN from local tensors

Continuity of both first-order energies is obtained by evaluating a
bilinear form against the inverse volume coefficients. Continuity of
the Lee terms follows from the divergence formula by subtracting the
trace of the alternating derivative.
-/

noncomputable section

namespace NonlinearBKNMorphism.ChernLu.Frame

open Complex Filter MeasureTheory Bochner
open scoped Topology Manifold ContDiff

section Norm

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

local instance : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

private def J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

private def project (a : ℝ) (N : E →L[ℝ] W) : E →L[ℝ] W :=
  (2 : ℝ)⁻¹ • (N + a • (J W).comp (N.comp (J E)))

private def square (M : E →L[ℝ] W) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ E W ℝ |>.flip (-(M.comp (J E))) |>.comp
    ((innerSLFlip ℝ (E := W)).comp M)

private theorem square_diag (a : ℝ) (ha : a ^ 2 = 1) (N : E →L[ℝ] W) (X : E) :
    square (project a N) X (I • X) - square (project a N) (I • X) X =
      2 * ‖project a N X‖ ^ 2 := by
  let M := project a N
  have hi : M (I • X) = -a • I • M X := by
    change (2:ℝ)⁻¹ • (N (I • X) + a • I • N (I • I • X)) =
      -a • I • (2:ℝ)⁻¹ • (N X + a • I • N (I • X))
    rw [smul_smul I I X, I_mul_I, neg_one_smul, map_neg, smul_neg, smul_neg]
    rw [smul_comm I ((2:ℝ)⁻¹), smul_comm (-a) ((2:ℝ)⁻¹)]
    rw [smul_add I, smul_comm I a, smul_smul I I _, I_mul_I, neg_one_smul]
    rw [smul_add (-a), smul_smul (-a) a, neg_mul, ← sq, ha]
    module
  have hn : ‖M (I • X)‖ ^ 2 = ‖M X‖ ^ 2 := by
    rw [hi, norm_smul, norm_smul, norm_neg, norm_I, one_mul, mul_pow,
      Real.norm_eq_abs, sq_abs, ha, one_mul]
  change inner ℝ (-(M (I • I • X))) (M X) - inner ℝ (-(M (I • X))) (M (I • X)) = _
  rw [smul_smul I I X, I_mul_I, neg_one_smul, map_neg, neg_neg, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, sub_neg_eq_add, ← two_mul]

private theorem norm_chart {y : E} {N : E → E →L[ℝ] W} (hN : ContDiffAt ℝ 1 N y)
    (a : ℝ) (X Y : E) :
    ContinuousAt (fun z => square (project a (N z)) X Y) y := by
  have hc (v : E) : ContinuousAt (fun z => project a (N z) v) y := by
    have h (w : E) := hN.continuousAt.clm_apply (continuousAt_const (y := w))
    exact ((h v).add (((h (I • v)).const_smul I).const_smul a)).const_smul (2:ℝ)⁻¹
  exact (hc (I • Y)).neg.inner (𝕜 := ℝ) (hc X)

end Norm

variable {E M T V : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [TopologicalSpace M] [ChartedSpace E M]
  {B : M → Module.Basis (Fin n) ℂ E} {v : M → Fin n → V}
  {t : ∀ p, Frame B v p T}
  [MeasurableSpace E] [MeasurableSpace M]
  {μ : Measure M} {ν : Measure E} {A : VolumeAtlas μ ν}

local notation "F" => Columns (Fin n) V
local notation "center" => (fun p : M => chartAt E p p)

namespace TensorCharts

variable (h : TensorCharts t A)
    {r w : Fin A.count → M → Fin n → E} {D : Fin A.count → Fin A.dim → Fin A.dim → E → ℝ}
    (ha : AdaptedAtlas A B r w)
    (inv : ∀ i p, p ∈ (A.patch i).chart.source → ∀ R : E →L[ℝ] E →L[ℝ] ℝ,
      (A.patch i).jac p * (∑ j, ∑ l, D i j l ((A.patch i).chart p) * R (A.basis j) (A.basis l)) =
        ∑ m, (R (r i p m) (w i p m) - R (w i p m) (r i p m)))
    (hd : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (D i j l) y)
    (hj : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)

private def normValue (t : ∀ p, Frame B v p T) (a : ℝ) (p : M) : ℝ :=
  ∑ j, ‖(2:ℝ)⁻¹ • ((t p).dx j (t p).a (center p) +
    a • I • (t p).dy j (t p).a (center p))‖ ^ 2

include ha inv in
private theorem value_at (a : ℝ) (hk : a ^ 2 = 1) (i : Fin A.count) (p : M)
    (hp : p ∈ (A.patch i).chart.source) :
    normValue t a p =
      (A.patch i).jac p * (∑ j, ∑ l, D i j l ((A.patch i).chart p) *
        square (project a (h.nabla i ((A.patch i).chart p))) (A.basis j) (A.basis l)) / 2 := by
  have ht := (h.change i p hp).self_of_nhds
  obtain ⟨U,_,hu⟩ := ht
  simp only [transition_center, ha.frameX i p hp, ha.frameY i p hp] at hu
  have hw (j : Fin n) : w i p j = I • r i p j := by
    rw [← ha.frameX i p hp, ← ha.frameY i p hp]
    exact (ha.complex i p hp).self_of_nhds _
  rw [inv i p hp, eq_div_iff (two_ne_zero : (2:ℝ) ≠ 0), mul_comm, normValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw j, square_diag a hk]
  have he : project a (h.nabla i ((A.patch i).chart p)) (r i p j) =
      U ((2:ℝ)⁻¹ • ((t p).dx j (t p).a (center p) + a • I • (t p).dy j (t p).a (center p))) := by
    let N := h.nabla i ((A.patch i).chart p)
    change (2:ℝ)⁻¹ • (N (r i p j) + a • I • N (I • r i p j)) = _
    rw [← hw, show N (r i p j) = _ from (hu j).1, show N (w i p j) = _ from (hu j).2]
    simp only [← IsScalarTower.algebraMap_smul ℂ (a : ℝ),
      ← IsScalarTower.algebraMap_smul ℂ ((2:ℝ)⁻¹), map_smul, map_add]
  rw [he, U.norm_map]

include h ha inv hd hj in
private theorem continuous_value (a : ℝ) (hk : a ^ 2 = 1) : Continuous (normValue t a) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hp⟩ := A.covers p
  let c := (A.patch i).chart
  have hy := c.map_source hp
  have hf : ContinuousAt (fun y => ∑ j, ∑ l, D i j l y *
      square (project a (h.nabla i y)) (A.basis j) (A.basis l)) (c p) := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => ?_
    exact (hd i j l _ hy).continuousAt.mul (norm_chart (h.derivative i _ hy) _ _ _)
  have hJ := (hj i).continuousAt (c.open_source.mem_nhds hp)
  apply ((hJ.mul (hf.comp (c.continuousAt hp))).div_const 2).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  exact h.value_at ha inv a hk i q hq

include h ha inv hd hj in
/-- The two energies are continuous even if the unitary basis varies
discontinuously between charts. -/
theorem continuous_norms :
    Continuous (fun p => (t p).primeNorm) ∧ Continuous (fun p => (t p).barNorm) := by
  constructor
  · refine (h.continuous_value ha inv hd hj (-1) (by norm_num)).congr fun p => ?_
    simp only [normValue, neg_one_smul, ← sub_eq_add_neg, primeNorm]
  · refine (h.continuous_value ha inv hd hj 1 (by norm_num)).congr fun p => ?_
    simp only [normValue, one_smul, barNorm]

private theorem divergence_continuous {X : (p : M) → TangentSpace 𝓘(ℝ,E) p}
    {ρ : M → ℝ} (hX : A.HasDivergence X ρ)
    (hj : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hp⟩ := A.covers p
  let c := (A.patch i).chart
  have hy := c.map_source hp
  have hf : ContinuousAt (fun y => ∑ j, fderiv ℝ (A.weighted X i j) y (A.basis j)) (c p) := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((hX.regular i j _ hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hJ := (hj i).continuousAt (c.open_source.mem_nhds hp)
  apply (hJ.mul (hf.comp (c.continuousAt hp))).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  exact hX.formula i q hq

include h ha inv hd hj in
private theorem continuous_trace (k : ℝ) : Continuous (traceFlux t k) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hp⟩ := A.covers p
  let c := (A.patch i).chart
  have hy := c.map_source hp
  have hf : ContinuousAt (fun y => ∑ j, ∑ l, D i j l y *
      fderiv ℝ (h.form k i) y (A.basis j) (A.basis l)) (c p) := by
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => ?_
    have hα := (h.form_smooth k i _ hy).continuousAt_fderiv one_ne_zero
    exact (hd i j l _ hy).continuousAt.mul
      ((hα.clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hJ := (hj i).continuousAt (c.open_source.mem_nhds hp)
  apply (hJ.mul (hf.comp (c.continuousAt hp))).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  rw [(h.currentAt ha k i q hq).trace t
    ((h.form_smooth k i _ (c.map_source hq)).differentiableAt one_ne_zero)]
  exact (inv i q hq _).symm

variable {g : HermitianVolume A n}
    (hg : AdaptedAtlas A B g.v g.w)
    (hD : ∀ i j l y, y ∈ (A.patch i).chart.target → ContDiffAt ℝ 1 (g.D i j l) y)

theorem hermitian_jacobian (g : HermitianVolume A n) (i : Fin A.count) :
    ContinuousOn (A.patch i).jac (A.patch i).chart.source := by
  intro p hp
  let c := (A.patch i).chart
  have hr := g.localData i _ (c.map_source hp)
  have h := (hr.smooth.continuousAt.comp (c.continuousAt hp)).inv₀ hr.pos.ne'
  apply (h.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  exact eq_inv_of_mul_eq_one_left (g.density i q hq)

variable [FiniteDimensional ℝ E]

include h hg hD in
theorem continuous_torsion (k : ℝ) :
    Continuous (torsionPair t g k) := by
  have hs := hermitian_divergence t (a := h.current hg hD k) (h.currentAt hg k)
  have hc := divergence_continuous hs (hermitian_jacobian g)
  have ht := h.continuous_trace hg g.inverse hD (hermitian_jacobian g) k
  exact (hc.sub ht).congr fun p => add_sub_cancel_left _ _

variable [BorelSpace E] [ν.IsAddHaarMeasure] [CompactSpace M] [OpensMeasurableSpace M]

include h hg hD in
/-- Both Green identities on a general Hermitian base. The norm and
torsion integrability conditions follow from the atlas. -/
theorem hermitian_green (hm : MetricFrames t) :
    Green μ t (torsionPair t g (-1)) (torsionPair t g 1) := by
  let _ := A.locallyFinite (hermitian_jacobian g)
  obtain ⟨hp,hq⟩ := h.continuous_norms hg g.inverse hD (hermitian_jacobian g)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact green_of_hermitian t hm (a := h.current hg hD (-1)) (b := h.current hg hD 1)
    (h.currentAt hg _) (h.currentAt hg _) (hi hp) (hi hq)
    (hi (h.continuous_torsion hg hD _)) (hi (h.continuous_torsion hg hD _))

include h hj in
/-- On a balanced base Stokes is applied to the two constructed
primitives, and there is no torsion term. -/
theorem balanced_green {q : Balanced A n} (hq : AdaptedAtlas A B q.v q.w)
    (hm : MetricFrames t) : Green μ t 0 0 := by
  let _ := A.locallyFinite hj
  obtain ⟨hp,hb⟩ := h.continuous_norms hq q.inverse q.smooth hj
  exact green_of_balanced t hm (a := h.primitive hq (-1)) (b := h.primitive hq 1)
    (h.currentAt hq _) (h.currentAt hq _)
    (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

variable {s : ∀ p, Frame B v p (E × V)} (u : ∀ p, GraphGauge (s p))

include u hg hD in
/-- Proposition 3.14 for the pullback of the extension defect, including
the signed Lee pairings. Only local first-order tensor data are used. -/
theorem integrated_tensor (a : TensorCharts s A) :
    (∫ p, (u p).gauge.defectNorm ∂μ) = (∫ p, (s p).primeNorm ∂μ) +
      (1/2 : ℝ) * (∫ p, (s p).total ∂μ) +
      ∫ p, (torsionPair s g (-1) p - torsionPair s g 1 p) ∂μ := by
  have hm : MetricFrames s := ⟨fun p => (u p).gauge.smooth, fun p => (u p).gauge.unitaryX,
    fun p => (u p).gauge.unitaryY⟩
  exact integrated μ s (a.hermitian_green hg hD hm) hm.smooth (fun p => (u p).gauge.defectNorm)
    (fun p => (u p).gauge.norm_eq)

variable [IsManifold 𝓘(ℝ,E) 2 M]

include u hj in
/-- Corollary 3.15 with no global current, continuity or integrability
inputs. The vector fields are evaluated by the unitary frame sums. -/
theorem gap_tensor {κ : Type*} [Fintype κ] {q : Balanced A n}
    (hq : AdaptedAtlas A B q.v q.w) (a : TensorCharts s A)
    (e : OrthonormalBasis κ ℂ V) {c : ℝ} (hc : 0 < c)
    (hbase : ∀ p, ∃ K, (s p).CotangentMatrix K ∧ LowerBound K c)
    (hcurv : ∀ p, (s p).GriffithsNonpositive) :
    ((∫ p, (s p).primeNorm ∂μ) + (c/2) * (∫ p, Schwarz.energy v p ∂μ) ≤
      ∫ p, (u p).gauge.defectNorm ∂μ) ∧
    ((∀ p j, DifferentiableAt ℂ ((u p).Γ j) (chartAt E p p, (u p).φ (chartAt E p p))) →
      ∀ p i, v p i = 0) := by
  let _ := A.openPos
  let _ := A.locallyFinite hj
  have hm : MetricFrames s := ⟨fun p => (u p).gauge.smooth, fun p => (u p).gauge.unitaryX,
    fun p => (u p).gauge.unitaryY⟩
  exact gap_in_charts μ s u e (a.balanced_green hj hq hm) hc hbase hcurv

end TensorCharts
end NonlinearBKNMorphism.ChernLu.Frame
