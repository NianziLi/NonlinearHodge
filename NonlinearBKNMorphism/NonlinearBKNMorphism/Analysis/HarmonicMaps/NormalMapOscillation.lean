import NonlinearBKNMorphism.Analysis.HarmonicMaps.CartanNormalCoordinates
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicTargetMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-! The local coordinate estimates for the normalization step in the
proof of Theorem 5.16 of G-harmonic metrics and Higgs bundles.
The domain metric is expressed in a smooth atlas orthonormal at each
chart center. The target uses the Cartan normal coordinates. -/

noncomputable section
open Filter Topology
open scoped BigOperators
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open NonlinearHodge.PaperGeometry.HarmonicReduction

namespace ComplexFiberBundle.Analysis.HarmonicMaps.ImageBounds

variable {S B ι : Type*} [TopologicalSpace S]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [Fintype ι]

/-- A smooth Riemannian metric in centered coordinates. Compatibility
expresses its coefficients as the pullback of the scalar product in
the chart centered at the point of evaluation. This permits arbitrary
smooth coordinate changes away from the center. -/
structure SourceCoordinates (S B : Type*) [TopologicalSpace S]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] where
  chart : S → OpenPartialHomeomorph S B
  center_mem : ∀ x, x ∈ (chart x).source
  center : ∀ x, chart x x = 0
  transition : ∀ x y b, b ∈ (chart x).target → (chart x).symm b ∈ (chart y).source →
    ∀ k : ℕ, ContDiffAt ℝ k ((chart y) ∘ (chart x).symm) b
  g : S → B → B →L[ℝ] B →L[ℝ] ℝ
  regular : ∀ x (k : ℕ), ContDiffOn ℝ k (g x) (chart x).target
  compatible : ∀ x b, b ∈ (chart x).target → ∀ u v,
    g x b u v = inner ℝ
      (fderiv ℝ ((chart ((chart x).symm b)) ∘ (chart x).symm) b u)
      (fderiv ℝ ((chart ((chart x).symm b)) ∘ (chart x).symm) b v)

namespace SourceCoordinates

variable (A : SourceCoordinates S B)

theorem zero_mem (x : S) : (0 : B) ∈ (A.chart x).target := by
  have e := (A.chart x).map_source (A.center_mem x)
  rwa [A.center x] at e

theorem symm_zero (x : S) : (A.chart x).symm 0 = x := by
  rw [← A.center x, (A.chart x).left_inv (A.center_mem x)]

theorem metric_at_center (x : S) (u v : B) :
    A.g x 0 u v = inner ℝ u v := by
  have hd : HasFDerivAt ((A.chart x) ∘ (A.chart x).symm)
      (ContinuousLinearMap.id ℝ B) 0 := by
    refine (ContinuousLinearMap.id ℝ B).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(A.chart x).open_target.mem_nhds (A.zero_mem x)] with b hb
    exact (A.chart x).right_inv hb
  simp only [A.compatible x 0 (A.zero_mem x), A.symm_zero, hd.fderiv,
    ContinuousLinearMap.id_apply]

/-- The Levi-Civita coefficients at the center, from the coordinate
Koszul formula in an orthonormal basis. -/
def christoffel (e : OrthonormalBasis ι ℝ B) (x : S) (u v : B) : B :=
  let dg := fderiv ℝ (A.g x) 0
  ∑ i, ((dg u v (e i) + dg v u (e i) - dg (e i) u v) / 2) • e i

private theorem transitionNorm (x : S) (b : B) (hb : b ∈ (A.chart x).target) :
    ‖fderiv ℝ ((A.chart ((A.chart x).symm b)) ∘ (A.chart x).symm) b‖ ≤
      ‖A.g x b‖ + 1 := by
  let R := fderiv ℝ ((A.chart ((A.chart x).symm b)) ∘ (A.chart x).symm) b
  let M := A.g x b
  change ‖R‖ ≤ ‖M‖ + 1
  refine R.opNorm_le_bound (by positivity) ?_
  intro v
  have he : M v v = inner ℝ (R v) (R v) := A.compatible x b hb v v
  rw [real_inner_self_eq_norm_sq] at he
  have hs : ‖R v‖^2 ≤ ‖M‖ * ‖v‖^2 := by
    calc
      ‖R v‖^2 = M v v := he.symm
      _ ≤ ‖M v v‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖M v‖ * ‖v‖ := (M v).le_opNorm v
      _ ≤ ‖M‖ * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (M.le_opNorm v) (norm_nonneg _)
      _ = ‖M‖ * ‖v‖^2 := by ring
  have hM : ‖M‖ ≤ (‖M‖+1)^2 := by nlinarith [norm_nonneg M, sq_nonneg ‖M‖]
  have hsq : ‖R v‖^2 ≤ ((‖M‖+1) * ‖v‖)^2 := by
    rw [mul_pow]
    exact hs.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
  by_contra! hgt
  have hp : 0 ≤ (‖M‖+1) * ‖v‖ := by positivity
  exact (not_lt_of_ge hsq) (by simpa only [pow_two] using mul_self_lt_mul_self hp hgt)

end SourceCoordinates

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : ExpChart G E} {K : Subgroup G} {h : TangentMetric c K V}

def representative (y : G ⧸ K) : G :=
  Classical.choose (show ∃ a : G, QuotientGroup.mk a = y from Quotient.exists_rep y)

theorem mk_representative (y : G ⧸ K) : QuotientGroup.mk (representative y) = y :=
  Classical.choose_spec (show ∃ a : G, QuotientGroup.mk a = y from Quotient.exists_rep y)

def centeredLog (m : CartanMetric c K h) (y z : G ⧸ K) : V :=
  m.coords ((representative y)⁻¹ • z)

theorem norm_centeredLog (m : CartanMetric c K h) (y z : G ⧸ K) :
    ‖centeredLog m y z‖ = m.d y z := by
  rw [centeredLog, m.norm_coords]
  have he := m.invariant (representative y) (QuotientGroup.mk (1 : G))
    ((representative y)⁻¹ • z)
  rw [CartanMetric.act_origin, mk_representative, smul_inv_smul] at he
  exact he.symm

def localExpression (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (f : S → G ⧸ K) (x : S) (b : B) : V :=
  centeredLog m (f x) (f ((A.chart x).symm b))

/-- Smoothness in the centered domain and Cartan target coordinates. -/
def SmoothMap (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (f : S → G ⧸ K) : Prop :=
  ∀ (x : S) (k : ℕ), ContDiffAt ℝ k (localExpression m A f x) 0

def hilbertNorm (e : OrthonormalBasis ι ℝ B) (T : B →L[ℝ] V) : ℝ :=
  Real.sqrt (∑ i, ‖T (e i)‖^2)

/-- Pointwise Hilbert-Schmidt norm of the differential. -/
def differentialNorm (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (e : OrthonormalBasis ι ℝ B) (f : S → G ⧸ K) (x : S) : ℝ :=
  hilbertNorm e (fderiv ℝ (localExpression m A f x) 0)

/-- The trace of the coordinate covariant Hessian. The domain inverse
metric is the identity at the chart center by metric_at_center.
The target coefficients vanish at the origin of its normal coordinates,
whose radial lines are the geodesics in CartanMetric.rayDistance. -/
def tensionNorm (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (e : OrthonormalBasis ι ℝ B) (f : S → G ⧸ K) (x : S) : ℝ := by
  classical
  exact ‖tension (fun i => e i) (fun i j => if i = j then 1 else 0)
    (A.christoffel e x) (fun _ _ => 0) (localExpression m A f x) 0‖

private theorem linearTrace (L : V →L[ℝ] V) {F : B → V}
    (hF : ContDiffAt ℝ 2 F 0) (e : ι → B) (a : ι → ι → ℝ) (C : B → B → B) :
    tension e a C (fun _ _ => 0) (L ∘ F) 0 =
      L (tension e a C (fun _ _ => 0) F 0) := by
  have dL : fderiv ℝ (fun y : V => L y) = fun _ => L :=
    funext fun y => (show HasFDerivAt (fun z : V => L z) L y from L.hasFDerivAt).fderiv
  have hz (r s : V) : covariantHessian (fun _ _ => 0) (fun _ _ => 0)
      (fun y : V => L y) (F 0) r s = 0 := by
    simp [covariantHessian, dL]
  have hc (u v : B) : covariantHessian C (fun _ _ => 0) (L ∘ F) 0 u v =
      L (covariantHessian C (fun _ _ => 0) F 0 u v) := by
    have he := covariantHessian_comp_add C (fun (_ _ : V) => (0 : V))
      (fun (_ _ : V) => (0 : V)) F (fun y => L y) (0 : B) u v hF
      L.contDiff.contDiffAt
    rw [hz, add_zero, dL] at he
    exact he
  simp only [tension, hc, map_sum, map_smul]

private theorem translatedExpression (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (f : S → G ⧸ K) (g : G) (x : S) :
    ∃ L : V →L[ℝ] V, (∀ v, ‖L v‖ = ‖v‖) ∧
      localExpression m A (fun y => g • f y) x = L ∘ localExpression m A f x := by
  obtain ⟨L,hL,he⟩ := m.recenter g (representative (f x)) (representative (g • f x))
    (by rw [mk_representative, mk_representative])
  exact ⟨L,hL,funext fun b => he (f ((A.chart x).symm b))⟩

theorem translatedSmooth (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (f : S → G ⧸ K) (hf : SmoothMap m A f) (g : G) :
    SmoothMap m A (fun y => g • f y) := by
  intro x k
  obtain ⟨L,_,he⟩ := translatedExpression m A f g x
  rw [he]
  exact L.contDiff.contDiffAt.comp (0 : B) (hf x k)

theorem translatedNorms (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (e : OrthonormalBasis ι ℝ B) (f : S → G ⧸ K) (hf : SmoothMap m A f)
    (g : G) (x : S) :
    differentialNorm m A e (fun y => g • f y) x = differentialNorm m A e f x ∧
    tensionNorm m A e (fun y => g • f y) x = tensionNorm m A e f x := by
  obtain ⟨L,hL,he⟩ := translatedExpression m A f g x
  have hF : ContDiffAt ℝ 2 (localExpression m A f x) 0 := by simpa using hf x 2
  have hd : fderiv ℝ (L ∘ localExpression m A f x) 0 =
      L.comp (fderiv ℝ (localExpression m A f x) 0) :=
    (L.hasFDerivAt.comp (0 : B) (hF.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  constructor
  · simp only [differentialNorm, he, hd, hilbertNorm, ContinuousLinearMap.comp_apply, hL]
  · unfold tensionNorm
    rw [he, linearTrace L hF, hL]

private theorem op_le_hilbert (e : OrthonormalBasis ι ℝ B) (T : B →L[ℝ] V) :
    ‖T‖ ≤ (Fintype.card ι : ℝ) * hilbertNorm e T := by
  classical
  have hn : 0 ≤ hilbertNorm e T := Real.sqrt_nonneg _
  have each (i : ι) : ‖T (e i)‖ ≤ hilbertNorm e T := by
    have hs : ‖T (e i)‖^2 ≤ ∑ j, ‖T (e j)‖^2 :=
      Finset.single_le_sum (f := fun j => ‖T (e j)‖^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [hilbertNorm, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs
  refine T.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hn) ?_
  intro v
  have hv : (∑ i, inner ℝ (e i) v • e i) = v := by
    simpa only [OrthonormalBasis.repr_apply_apply] using e.sum_repr v
  calc
    ‖T v‖ = ‖∑ i, inner ℝ (e i) v • T (e i)‖ := by
      have hT := congrArg T hv
      simp only [map_sum, map_smul] at hT
      rw [hT]
    _ ≤ ∑ i, ‖inner ℝ (e i) v • T (e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, hilbertNorm e T * ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ‖inner ℝ (e i) v‖ ≤ ‖v‖ := by
        simpa only [e.orthonormal.1 i, one_mul] using
          (norm_inner_le_norm (𝕜 := ℝ) (e i) v)
      rw [norm_smul, mul_comm]
      exact mul_le_mul (each i) hi (norm_nonneg _) hn
    _ = (Fintype.card ι : ℝ) * hilbertNorm e T * ‖v‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Change the domain chart while retaining the normal target chart
centered at the point of differentiation. -/
private theorem relativeDerivative (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (e : OrthonormalBasis ι ℝ B) (f : S → G ⧸ K) (hf : SmoothMap m A f)
    (x : S) (b : B) (hb : b ∈ (A.chart x).target) :
    ∃ T : B →L[ℝ] V,
      HasFDerivAt (fun u => centeredLog m (f ((A.chart x).symm b))
        (f ((A.chart x).symm u))) T b ∧
      ‖T‖ ≤ ((Fintype.card ι : ℝ) * differentialNorm m A e f ((A.chart x).symm b)) *
        (‖A.g x b‖+1) := by
  let y := (A.chart x).symm b
  let r : B → B := (A.chart y) ∘ (A.chart x).symm
  let F := localExpression m A f y
  have hr : DifferentiableAt ℝ r b :=
    (A.transition x y b hb (A.center_mem y) 1).differentiableAt (by norm_num)
  have hr0 : r b = 0 := A.center y
  have hF : HasFDerivAt F (fderiv ℝ F 0) (r b) := by
    rw [hr0]
    exact ((hf y 2).differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨(fderiv ℝ F 0).comp (fderiv ℝ r b),?_,?_⟩
  · refine (hF.comp b hr.hasFDerivAt).congr_of_eventuallyEq ?_
    have he : ∀ᶠ u in 𝓝 b, (A.chart x).symm u ∈ (A.chart y).source :=
      ((A.chart x).symm.continuousAt hb).tendsto.eventually
        ((A.chart y).open_source.mem_nhds (A.center_mem y))
    filter_upwards [he] with u hu
    change centeredLog m (f y) (f ((A.chart x).symm u)) =
      centeredLog m (f y) (f ((A.chart y).symm ((A.chart y) ((A.chart x).symm u))))
    rw [(A.chart y).left_inv hu]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (op_le_hilbert e (fderiv ℝ F 0)) (A.transitionNorm x b hb)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

private theorem nearbyDistance (m : CartanMetric c K h) (F : B → G ⧸ K)
    (L : ℝ) (b : B)
    (der : ∃ T : B →L[ℝ] V,
      HasFDerivAt (fun u => centeredLog m (F b) (F u)) T b ∧ ‖T‖ ≤ L) :
    ∀ᶠ u in 𝓝 b, m.d (F b) (F u) ≤ (L+1) * ‖u-b‖ := by
  obtain ⟨T,hT,hL⟩ := der
  let H := fun u => centeredLog m (F b) (F u)
  have hz : H b = 0 := norm_eq_zero.mp ((norm_centeredLog m _ _).trans (m.diag _))
  have he : ∀ᶠ w in 𝓝 (0 : B), ‖H (b+w) - H b - T w‖ ≤ (1 : ℝ) * ‖w‖ :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hT).def zero_lt_one
  have su : Tendsto (fun u : B => u-b) (𝓝 b) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun u : B => u-b) from continuous_id.sub continuous_const).tendsto b
  filter_upwards [su.eventually he] with u hu
  change ‖H (b + (u-b)) - H b - T (u-b)‖ ≤ (1 : ℝ) * ‖u-b‖ at hu
  rw [show b + (u-b) = u by rw [add_comm, sub_add_cancel], hz, sub_zero, one_mul] at hu
  calc
    m.d (F b) (F u) = ‖H u‖ := (norm_centeredLog m _ _).symm
    _ = ‖H u - T (u-b) + T (u-b)‖ := by rw [sub_add_cancel]
    _ ≤ ‖H u - T (u-b)‖ + ‖T (u-b)‖ := norm_add_le _ _
    _ ≤ ‖u-b‖ + L * ‖u-b‖ := add_le_add hu
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
    _ = (L+1) * ‖u-b‖ := by ring

variable [FiniteDimensional ℝ B]

/-- The radial mean-value estimate on a compact coordinate ball.
At a nonzero maximum of distance minus a linear radial penalty,
a short inward step contradicts the infinitesimal distance estimate. -/
private theorem ballBound (m : CartanMetric c K h) (F : B → G ⧸ K)
    {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (der : ∀ b ∈ Metric.closedBall (0 : B) r, ∃ T : B →L[ℝ] V,
      HasFDerivAt (fun u => centeredLog m (F b) (F u)) T b ∧ ‖T‖ ≤ L) :
    ∀ u ∈ Metric.closedBall (0 : B) r, m.d (F 0) (F u) ≤ (L+2)*r := by
  letI : ProperSpace B := FiniteDimensional.proper ℝ B
  let C := Metric.closedBall (0 : B) r
  let φ := fun u => m.d (F 0) (F u)
  have hc : ContinuousOn φ C := by
    intro b hb
    obtain ⟨T,hT,_⟩ := der b hb
    have lim : Tendsto (fun u => m.d (F b) (F u)) (𝓝 b) (𝓝 0) := by
      simpa only [norm_centeredLog, m.diag] using hT.continuousAt.norm.tendsto
    have cont : ContinuousAt φ b := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) ?_ lim)
      intro u
      change dist (m.d (F 0) (F u)) (m.d (F 0) (F b)) ≤ m.d (F b) (F u)
      rw [Real.dist_eq, abs_le]
      have h₁ := m.triangle (F 0) (F b) (F u)
      have h₂ := m.triangle (F 0) (F u) (F b)
      rw [m.symmetric (F u) (F b)] at h₂
      constructor <;> linarith only [h₁,h₂]
    exact cont.continuousWithinAt
  have hpen : ContinuousOn (fun u => φ u - (L+2) * ‖u‖) C :=
    hc.sub (continuousOn_const.mul continuous_norm.continuousOn)
  obtain ⟨b,hb,hmax⟩ := (isCompact_closedBall (0 : B) r).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self hr.le⟩ hpen
  have hb0 : b = 0 := by
    by_contra hn
    have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hn
    have hv : Tendsto (fun t : ℝ => (1-t) • b) (𝓝[>] 0) (𝓝 b) := by
      have hcont : Continuous (fun t : ℝ => (1-t) • b) :=
        (continuous_const.sub continuous_id).smul continuous_const
      have ht : Tendsto (fun t : ℝ => (1-t) • b) (𝓝 0) (𝓝 b) := by
        simpa only [sub_zero, one_smul] using hcont.tendsto (0 : ℝ)
      exact ht.mono_left nhdsWithin_le_nhds
    have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 from Iio_mem_nhds zero_lt_one).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t,ht,hlt,hbound⟩ := (ht₀.and (ht₁.and
      (hv.eventually (nearbyDistance m F L b (der b hb))))).exists
    have hb' : ‖b‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hb
    have h₁ : ‖(1-t) • b‖ = (1-t)*‖b‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)]
    have h₂ : ‖(1-t) • b - b‖ = t*‖b‖ := by
      rw [show (1-t) • b - b = -(t • b) by
        rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub],
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hu : (1-t) • b ∈ Metric.closedBall (0 : B) r := by
      rw [Metric.mem_closedBall, dist_zero_right, h₁]
      nlinarith only [hb', mul_pos ht hnorm]
    have hm : φ ((1-t) • b) - (L+2) * ‖(1-t) • b‖ ≤ φ b - (L+2) * ‖b‖ := hmax hu
    have htri : φ b ≤ φ ((1-t) • b) + m.d (F b) (F ((1-t) • b)) := by
      rw [m.symmetric (F b) (F ((1-t) • b))]
      exact m.triangle _ _ _
    change m.d (F b) (F ((1-t) • b)) ≤ (L+1) * ‖(1-t) • b - b‖ at hbound
    rw [h₁] at hm
    rw [h₂] at hbound
    nlinarith only [hm, htri, hbound, mul_pos ht hnorm]
  subst b
  intro u hu
  have he := hmax hu
  change m.d (F 0) (F u) - (L+2) * ‖u‖ ≤
    m.d (F 0) (F 0) - (L+2) * ‖(0 : B)‖ at he
  rw [m.diag, norm_zero, mul_zero, sub_zero] at he
  have hur : ‖u‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  exact (sub_nonpos.mp he).trans (mul_le_mul_of_nonneg_left hur (by linarith))

private theorem coefficientBounds {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : B → W} {U C : Set B} {k : ℕ}
    (hp : ContDiffOn ℝ k p U) (hc : IsCompact C) (hne : C.Nonempty)
    (hs : C ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ C, 0 ≤ ‖p u‖ + 1 ∧ ‖p u‖ + 1 ≤ M := by
  have cg : ContinuousOn (fun u => ‖p u‖) C :=
    (hp.continuousOn.mono hs).norm
  obtain ⟨b,_,hm⟩ := hc.exists_isMaxOn hne cg
  have nn (u : B) : 0 ≤ ‖p u‖ + 1 := add_nonneg (norm_nonneg _) zero_le_one
  refine ⟨‖p b‖ + 1,nn b,?_⟩
  intro u hu
  exact ⟨nn u,add_le_add (hm hu) le_rfl⟩

/-- A uniform differential bound on every nonempty compact set gives
a uniform oscillation estimate in a neighborhood of each point. -/
theorem localOscillation (m : CartanMetric c K h) (A : SourceCoordinates S B)
    (e : OrthonormalBasis ι ℝ B) (f : ℕ → S → G ⧸ K)
    (hf : ∀ n, SmoothMap m A (f n))
    (bd : ∀ D : Set S, IsCompact D → D.Nonempty →
      ∃ R : ℝ, ∀ n, ∀ y ∈ D, differentialNorm m A e (f n) y ≤ R)
    (x : S) : ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (f n x) (f n y) ≤ R := by
  letI : ProperSpace B := FiniteDimensional.proper ℝ B
  let X := A.chart x
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (X.open_target.mem_nhds (A.zero_mem x))
  let C := Metric.closedBall (0 : B) r
  have hc : IsCompact C := isCompact_closedBall _ _
  have h0 : (0 : B) ∈ C := Metric.mem_closedBall_self hr.le
  have hi : IsCompact (X.symm '' C) :=
    hc.image_of_continuousOn (X.symm.continuousOn.mono hsub)
  obtain ⟨R,hR⟩ := bd _ hi ⟨X.symm 0,0,h0,rfl⟩
  obtain ⟨M,hM,hm⟩ := coefficientBounds (k := 1) (A.regular x 1) hc ⟨0,h0⟩ hsub
  have hscale : 0 ≤ (Fintype.card ι : ℝ) * |R| :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  let L := ((Fintype.card ι : ℝ) * |R|) * M
  have hL : 0 ≤ L := mul_nonneg hscale hM
  refine ⟨(L+2)*r,?_⟩
  have hn : C ∈ 𝓝 (X x) := by
    rw [show X x = 0 from A.center x]
    exact Metric.closedBall_mem_nhds _ hr
  have ht : ∀ᶠ y in 𝓝 x, X y ∈ C :=
    (X.continuousAt (A.center_mem x)).tendsto.eventually hn
  filter_upwards [X.open_source.mem_nhds (A.center_mem x), ht] with y hy hxy
  intro n
  let F : B → G ⧸ K := fun u => f n (X.symm u)
  have der : ∀ u ∈ C, ∃ T : B →L[ℝ] V,
      HasFDerivAt (fun w => centeredLog m (F u) (F w)) T u ∧ ‖T‖ ≤ L := by
    intro u hu
    obtain ⟨T,hT,hb⟩ := relativeDerivative m A e (f n) (hf n) x u (hsub hu)
    refine ⟨T,hT,hb.trans ?_⟩
    have hru := hR n (X.symm u) ⟨u,hu,rfl⟩
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hru.trans (le_abs_self R)) (Nat.cast_nonneg _))
      (hm u hu).2 (hm u hu).1 hscale
  have he := ballBound m F hr hL der (X y) hxy
  change m.d (f n (X.symm 0)) (f n (X.symm (X y))) ≤ (L+2)*r at he
  rw [show X.symm 0 = x from A.symm_zero x, X.left_inv hy] at he
  exact he

end ComplexFiberBundle.Analysis.HarmonicMaps.ImageBounds
end
