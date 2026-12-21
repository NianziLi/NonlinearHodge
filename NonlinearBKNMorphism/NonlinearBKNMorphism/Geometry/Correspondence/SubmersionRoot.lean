import NonlinearBKNMorphism.Geometry.Correspondence.BaseRoot
import NonlinearBKNMorphism.Geometry.Correspondence.SmoothChartJ

/-!
# The positive root of a bivector density on the base of a submersion

The construction in Remark 5.36 uses the local coefficients of the
fiber integral in arbitrary real charts. Its density change formula
identifies the positive roots on overlaps. A choice of a chart at
each point then gives a global Hermitian metric with smooth coordinate
expressions. The density-weighted inverse is the original tensor.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter FiberBlocks
open scoped Manifold ContDiff Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [MeasurableSpace B]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {σ : Measure S} {τ : Measure B}

/-- The smooth, closed, positive bivector density produced by fiber integration.
The base coordinate Jacobian acts once, with the two vector slots transformed
by the derivative of the coordinate change. -/
structure SubmersionTensor (A : VolumeAtlas σ τ) where
  D : Fin A.count → Fin A.dim → Fin A.dim → B → ℝ
  smooth : ∀ i j l b, b ∈ (A.patch i).chart.target → ContDiffAt ℝ ∞ (D i j l) b
  closed : ∀ i l b, b ∈ (A.patch i).chart.target →
    ∑ j, fderiv ℝ (D i j l) b (A.basis j) = 0
  raw : ∀ i s, s ∈ (A.patch i).chart.source → PositiveBivector A.basis (chartJ A i s)
  raw_coeff : ∀ i s hs j l, (raw i s hs).D j l = D i j l ((A.patch i).chart s)
  change : ∀ i j s hi hj,
    let t := A.baseChange i j s hi hj
    ∀ q : B →L[ℝ] B →L[ℝ] ℝ,
      A.baseAbsDet t * (∑ k, ∑ l, (raw j s hj).D k l * q (A.basis k) (A.basis l)) =
        ∑ k, ∑ l, (raw i s hi).D k l * q (t (A.basis k)) (t (A.basis l))

namespace SubmersionTensor

variable {A : VolumeAtlas σ τ} (P : SubmersionTensor A)

private theorem complex_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (u : B) :
    let t := A.baseChange i j s hi hj
    t (chartJ A i s u) = chartJ A j s (t u) := by
  let a : B ≃L[ℝ] B := A.tangentCoords i s hi
  let b : B ≃L[ℝ] B := A.tangentCoords j s hj
  change b (a.symm (a (Complex.I • a.symm u))) =
    b (Complex.I • b.symm (b (a.symm u)))
  rw [a.symm_apply_apply,b.symm_apply_apply]

variable [FiniteDimensional ℝ B] (hm : 2 < A.dim)

/-- Pull the local root back to the actual tangent space at a point. -/
def baseMetric (s : S) : BaseHermitian B := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let a : B ≃L[ℝ] B := A.tangentCoords i s hi
  let H := (P.raw i s hi).root.metric
  refine ⟨H.form.compl₁₂ a.toLinearEquiv.toLinearMap a.toLinearEquiv.toLinearMap,
    ?_,fun u v => H.symm _ _,fun u hu => H.pos _ ((map_ne_zero_iff a a.injective).mpr hu)⟩
  intro u v
  change H.form (a u) (a (Complex.I • v)) = Complex.I * H.form (a u) (a v)
  have e : a (Complex.I • v) = (chartJ A i s).toLinearMap (a v) := by
    change a (Complex.I • v) = a (Complex.I • a.symm (a v))
    rw [a.symm_apply_apply]
  rw [e]
  exact H.linear_I _ _

include hm

/-- The local roots in two overlapping charts correspond to the same form. -/
theorem metric_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (u v : B) :
    let t := A.baseChange i j s hi hj
    (P.raw j s hj).root.metric.form (t u) (t v) = (P.raw i s hi).root.metric.form u v :=
  (P.raw i s hi).metric_change (P.raw j s hj) hm _ (A.baseAbsDet_pos _) (A.baseAbsDet_sq _)
    ((P.raw i s hi).matrix_change (P.raw j s hj) _ _ (P.change i j s hi hj))
    (complex_change i j s hi hj) u v

theorem coord_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (u v : B) :
    BaseHermitian.coord P.baseMetric A i ((A.patch i).chart s) u v =
      (P.raw i s hi).root.metric.form u v := by
  let c := (A.patch i).chart
  let e := Coupling.Global.D B B c.symm (c s)
  change (P.baseMetric (c.symm (c s))).form (e u) (e v) = _
  rw [c.left_inv hi]
  let j := (A.covers s).choose
  have hj : s ∈ (A.patch j).chart.source := (A.covers s).choose_spec
  exact P.metric_change hm i j s hi hj u v

theorem fundamental_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    BaseHermitian.fundamental P.baseMetric A i ((A.patch i).chart s) =
      (P.raw i s hi).root.fundamental := by
  ext j l
  simp only [BaseHermitian.fundamental, Matrix.of_apply, P.coord_eq hm i s hi,
    PositiveBivector.fundamental]

/-- Recover the coefficients from the global metric and its own volume. -/
theorem weighted_eq (i : Fin A.count) (j l : Fin A.dim) (y : B)
    (hy : y ∈ (A.patch i).chart.target) :
    BaseHermitian.weighted P.baseMetric A i j l y = P.D i j l y := by
  let c := (A.patch i).chart
  let s := c.symm y
  have hi := c.map_target hy
  let R := P.raw i s hi
  have h : IsUnit R.root.fundamental.transpose.det := by
    rw [Matrix.det_transpose, R.root_volume hm]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ R.density_positive.ne')
  have e := congrArg (· * R.root.fundamental.transpose⁻¹) R.root_inverse
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul] at e
  rw [← c.right_inv hy, ← P.raw_coeff i s hi, BaseHermitian.weighted,
    P.fundamental_eq hm i s hi,R.root_volume hm,Real.sqrt_sq R.density_positive.le]
  exact congrArg (fun M : Matrix (Fin A.dim) (Fin A.dim) ℝ => M j l) e.symm

theorem balanced (i : Fin A.count) (l : Fin A.dim) (y : B)
    (hy : y ∈ (A.patch i).chart.target) :
    ∑ j, fderiv ℝ (BaseHermitian.weighted P.baseMetric A i j l) y (A.basis j) = 0 := by
  refine Eq.trans ?_ (P.closed i l y hy)
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : BaseHermitian.weighted P.baseMetric A i j l =ᶠ[𝓝 y] P.D i j l :=
    ((A.patch i).chart.open_target.eventually_mem hy).mono fun z => P.weighted_eq hm i j l z
  exact DFunLike.congr_fun e.fderiv_eq (A.basis j)

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]

/-- Smoothness follows from the matrix root formula in any real chart. -/
theorem coord_smooth (hA : A.Regular) (i : Fin A.count) (y : B)
    (hy : y ∈ (A.patch i).chart.target) (u v : B) :
    ContDiffAt ℝ ∞ (fun z => BaseHermitian.coord P.baseMetric A i z u v) y := by
  classical
  let c := (A.patch i).chart
  let point (z : B) : {s // s ∈ c.source} :=
    if hz : z ∈ c.target then ⟨c.symm z,c.map_target hz⟩ else ⟨c.symm y,c.map_target hy⟩
  let J (z : B) := chartJ A i (point z).val
  let R : ∀ z, PositiveBivector A.basis (J z) := fun z =>
    P.raw i (point z).val (point z).property
  have he (z : B) (hz : z ∈ c.target) : (A.patch i).chart (point z).val = z := by
    dsimp [point]
    rw [dite_eq_left hz]
    exact c.right_inv hz
  have hR (j l) : ContDiffAt ℝ ∞ (fun z => (R z).D j l) y := by
    apply (P.smooth i j l y hy).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    dsimp only [R]
    rw [P.raw_coeff, he z hz]
  have hJ : ContDiffAt ℝ ∞ J y := by
    apply (chartJ_smooth hA i y hy).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    simp only [J, point, dite_eq_left hz, c]
  apply (PositiveBivector.metric_regular R hR hJ (contDiffAt_const (c := u))
    (contDiffAt_const (c := v))).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  have e := P.coord_eq hm i (point z).val (point z).property u v
  rw [he z hz] at e
  exact e

omit hm
include P in
/-- The positive root gives a semi-Kähler metric on the base in complex
dimension at least two. -/
theorem baseMetric_balanced (hA : A.Regular) (hm : 2 < A.dim) :
    ∃ b : S → BaseHermitian B, BaseHermitian.BalancedIn b A :=
  ⟨P.baseMetric,hA,P.coord_smooth hm hA,P.balanced hm⟩

end SubmersionTensor
end NonlinearBKNMorphism.Bochner
