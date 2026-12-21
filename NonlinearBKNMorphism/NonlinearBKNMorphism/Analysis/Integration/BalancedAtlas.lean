import NonlinearBKNMorphism.Analysis.Integration.BalancedOverlap

/-!
# The globally normalized Hermitian metric in Remark 5.36

The Hermitian form is constructed on the real tangent space, and its
coordinate expression in every base chart is identified with the
positive root of the integrated block. The imaginary part has the
required determinant, and its density-weighted inverse is closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Graphs MeasureTheory Filter
open scoped Manifold Topology ContDiff

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace FiberBlocks

/-- Changes of trivialization on all nonempty base overlaps. -/
abbrev Transitions (P : FiberBlocks g A C π) :=
  ∀ i j s hi hj, P.Overlap i j s hi hj

namespace ComplexProjection

variable {P : FiberBlocks g A C π} (D : ComplexProjection P)
    [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]

/-- Remove the reference-volume factor before taking the root. -/
def raw (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    PositiveBivector A.basis (D.J i s) :=
  (D.normalized i s hs).scale ((A.patch i).jac s)⁻¹ (inv_pos.mpr ((A.patch i).positive s hs))

theorem raw_coeff (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source)
    (j l : Fin A.dim) :
    (D.raw i s hs).D j l = P.push i j l ((A.patch i).chart s) := by
  simp only [raw, PositiveBivector.scale, normalized, inv_mul_cancel_left₀ ((A.patch i).positive s hs).ne']

variable [FiniteDimensional ℝ B] (O : P.Transitions) (hm : 2 < A.dim)

include O in
theorem raw_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    let t := A.baseChange i j s hi hj
    let M := PositiveBivector.change A.basis t
    A.baseAbsDet t • (D.raw j s hj).matrix = M * (D.raw i s hi).matrix * M.transpose := by
  apply PositiveBivector.matrix_change
  intro q
  simp_rw [D.raw_coeff]
  exact (O i j s hi hj).push q

include O hm in
theorem density_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    A.baseAbsDet (A.baseChange i j s hi hj) * (D.raw j s hj).density =
      (D.raw i s hi).density :=
  (D.raw i s hi).density_change (D.raw j s hj) hm (A.baseAbsDet_pos _) (A.baseAbsDet_sq _)
    (D.raw_change O i j s hi hj)

include O hm in
theorem metric_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (u v : B) :
    let t := A.baseChange i j s hi hj
    (D.raw j s hj).root.metric.form (t u) (t v) = (D.raw i s hi).root.metric.form u v :=
  (D.raw i s hi).metric_change (D.raw j s hj) hm _ (A.baseAbsDet_pos _) (A.baseAbsDet_sq _)
    (D.raw_change O i j s hi hj) ((O i j s hi hj).complex D) u v

/-- The complex structure on the real tangent space, initially defined
using one volume chart at each point. -/
def globalJ (s : S) : TangentSpace 𝓘(ℝ,B) s →ₗ[ℝ] TangentSpace 𝓘(ℝ,B) s :=
  let i := (A.covers s).choose
  let e := (A.tangentCoords i s (A.covers s).choose_spec).toLinearEquiv
  e.symm.toLinearMap.comp ((D.J i s).toLinearMap.comp e.toLinearMap)

omit [FiniteDimensional ℝ B] [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] in
include O in
theorem globalJ_chart (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (u : TangentSpace 𝓘(ℝ,B) s) :
    A.tangentCoords j s hj (D.globalJ s u) = D.J j s (A.tangentCoords j s hj u) := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  have h := (O i j s hi hj).complex D (A.tangentCoords i s hi u)
  change A.baseChange i j s hi hj (D.J i s (A.tangentCoords i s hi u)) = _
  simpa only [VolumeAtlas.baseChange, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h

omit [FiniteDimensional ℝ B] [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV]
    [Nonempty F] in
theorem globalJ_square (s : S) (u : TangentSpace 𝓘(ℝ,B) s) :
    D.globalJ s (D.globalJ s u) = -u := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e := A.tangentCoords i s hi
  change e.symm (D.J i s (e (e.symm (D.J i s (e u))))) = -u
  rw [e.apply_symm_apply, D.square i s hi, map_neg, e.symm_apply_apply]

def globalMetric (s : S) : Hermitian _ (D.globalJ s) := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  let e := A.tangentCoords i s hi
  let H := (D.raw i s hi).root.metric
  refine ⟨H.form.compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap,
    ?_, fun a b => H.symm _ _, ?_⟩
  · intro a b
    change H.form (e a) (e (e.symm (D.J i s (e b)))) = Complex.I * H.form (e a) (e b)
    rw [e.apply_symm_apply]
    exact H.linear_I _ _
  · intro a ha
    exact H.pos _ ((map_ne_zero_iff e e.injective).mpr ha)

include O hm in
/-- Every chart gives the same Hermitian form on actual tangent vectors. -/
theorem globalMetric_chart (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source)
    (u v : TangentSpace 𝓘(ℝ,B) s) :
    (D.globalMetric s).form u v = (D.raw j s hj).root.metric.form
      (A.tangentCoords j s hj u) (A.tangentCoords j s hj v) := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  have h := D.metric_change O hm i j s hi hj (A.tangentCoords i s hi u) (A.tangentCoords i s hi v)
  change (D.raw i s hi).root.metric.form (A.tangentCoords i s hi u) (A.tangentCoords i s hi v) = _
  simpa only [VolumeAtlas.baseChange, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply] using h.symm

/-- Evaluate the global form on the coordinate vectors u and v. -/
def localMetric (i : Fin A.count) (y : B) (u v : B) : ℂ :=
  let c := (A.patch i).chart
  let e : B →L[ℝ] TangentSpace 𝓘(ℝ,B) (c.symm y) := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm y
  (D.globalMetric (c.symm y)).form (e u) (e v)

include O hm in
theorem localMetric_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (u v : B) :
    D.localMetric i ((A.patch i).chart s) u v = (D.raw i s hi).root.metric.form u v := by
  let c := (A.patch i).chart
  let e : B →L[ℝ] B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s)
  let f (x : S) (u v : B) := (D.globalMetric x).form u v
  change f (c.symm (c s)) (e u) (e v) = _
  rw [c.left_inv hi]
  change (D.globalMetric s).form ((A.tangentCoords i s hi).symm u)
    ((A.tangentCoords i s hi).symm v) = _
  rw [D.globalMetric_chart O hm i s hi, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Matrix of the fundamental form in the given chart. -/
def omega (i : Fin A.count) (y : B) : Matrix (Fin A.dim) (Fin A.dim) ℝ :=
  Matrix.of fun a b => (D.localMetric i y (A.basis a) (A.basis b)).im

def volume (i : Fin A.count) (y : B) : ℝ := Real.sqrt (D.omega i y).det

def inverseDensity (i : Fin A.count) (j l : Fin A.dim) (y : B) : ℝ :=
  D.volume i y * (D.omega i y).transpose⁻¹ j l

include O hm

theorem omega_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    D.omega i ((A.patch i).chart s) = (D.raw i s hi).root.fundamental := by
  ext a b
  simp only [omega, Matrix.of_apply, D.localMetric_eq O hm i s hi, PositiveBivector.fundamental]

theorem volume_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    D.volume i ((A.patch i).chart s) = (D.raw i s hi).density := by
  rw [volume, D.omega_eq O hm i s hi, PositiveBivector.root_volume _ hm,
    Real.sqrt_sq (D.raw i s hi).density_positive.le]

theorem volume_change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    A.baseAbsDet (A.baseChange i j s hi hj) * D.volume j ((A.patch j).chart s) =
      D.volume i ((A.patch i).chart s) := by
  rw [D.volume_eq O hm _ _ hj, D.volume_eq O hm _ _ hi, D.density_change O hm i j s hi hj]

theorem inverseDensity_eq (i : Fin A.count) (j l : Fin A.dim) (y : B)
    (hy : y ∈ (A.patch i).chart.target) :
    D.inverseDensity i j l y = P.push i j l y := by
  let c := (A.patch i).chart
  let s := c.symm y
  have hi := c.map_target hy
  let R := D.raw i s hi
  have h : IsUnit R.root.fundamental.transpose.det := by
    rw [Matrix.det_transpose, R.root_volume hm]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ R.density_positive.ne')
  have e := congrArg (· * R.root.fundamental.transpose⁻¹) R.root_inverse
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul] at e
  have ez := congrArg (fun M : Matrix (Fin A.dim) (Fin A.dim) ℝ => M j l) e.symm
  change R.density * R.root.fundamental.transpose⁻¹ j l = R.D j l at ez
  rw [← c.right_inv hy]
  unfold inverseDensity
  rw [D.volume_eq O hm i s hi, D.omega_eq O hm i s hi, ← D.raw_coeff i s hi]
  exact ez

/-- Closedness of the density-weighted inverse of the global metric.
All derivatives are taken after forming the actual metric volume. -/
theorem balanced (i : Fin A.count) (l : Fin A.dim) (y : B)
    (hy : y ∈ (A.patch i).chart.target) :
    ∑ j, fderiv ℝ (D.inverseDensity i j l) y (A.basis j) = 0 := by
  have h (j) : D.inverseDensity i j l =ᶠ[𝓝 y] P.push i j l :=
    ((A.patch i).chart.open_target.eventually_mem hy).mono fun z hz =>
      D.inverseDensity_eq O hm i j l z hz
  refine Eq.trans ?_ (P.closed i l y hy)
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (h j).fderiv_eq (A.basis j)

theorem inverseDensity_regular (i : Fin A.count) (j l : Fin A.dim) (y : B)
    (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (D.inverseDensity i j l) y := by
  apply (P.smooth i j l y hy).congr_of_eventuallyEq
  exact ((A.patch i).chart.open_target.eventually_mem hy).mono fun z hz =>
    D.inverseDensity_eq O hm i j l z hz

/-- The coordinate density and metric retain all orders of regularity
available for the integrated coefficients and the complex structure.
The auxiliary point outside the chart is irrelevant to the germ. -/
theorem regular {r : ℕ∞ω} (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    (h : ∀ j l, ContDiffAt ℝ r (P.push i j l) y)
    (hJ : ContDiffAt ℝ r (fun z => D.J i ((A.patch i).chart.symm z)) y)
    {u v : B → B} (hu : ContDiffAt ℝ r u y) (hv : ContDiffAt ℝ r v y) :
    ContDiffAt ℝ r (D.volume i) y ∧
      ContDiffAt ℝ r (fun z => D.localMetric i z (u z) (v z)) y := by
  classical
  let c := (A.patch i).chart
  let point (z : B) : {s // s ∈ c.source} :=
    if hz : z ∈ c.target then ⟨c.symm z,c.map_target hz⟩ else ⟨c.symm y,c.map_target hy⟩
  let J (z : B) := D.J i (point z).val
  let R : ∀ z, PositiveBivector A.basis (J z) := fun z =>
    D.raw i (point z).val (point z).property
  have he (z : B) (hz : z ∈ c.target) : (A.patch i).chart (point z).val = z := by
    dsimp [point]
    rw [dite_eq_left hz]
    exact c.right_inv hz
  have hR (j l) : ContDiffAt ℝ r (fun z => (R z).D j l) y := by
    apply (h j l).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    dsimp only [R]
    rw [D.raw_coeff, he z hz]
  have hL : ContDiffAt ℝ r J y := by
    apply hJ.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    simp only [J, point, dite_eq_left hz, c]
  constructor
  · apply (PositiveBivector.density_regular R hR).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    have e := D.volume_eq O hm i (point z).val (point z).property
    rw [he z hz] at e
    exact e
  · apply (PositiveBivector.metric_regular R hR hL hu hv).congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    have e := D.localMetric_eq O hm i (point z).val (point z).property (u z) (v z)
    rw [he z hz] at e
    exact e

theorem regular_one (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target)
    (hJ : ContDiffAt ℝ 1 (fun z => D.J i ((A.patch i).chart.symm z)) y)
    {u v : B → B} (hu : ContDiffAt ℝ 1 u y) (hv : ContDiffAt ℝ 1 v y) :
    ContDiffAt ℝ 1 (D.volume i) y ∧
      ContDiffAt ℝ 1 (fun z => D.localMetric i z (u z) (v z)) y :=
  D.regular O hm i y hy (fun j l => P.smooth i j l y hy) hJ hu hv

end ComplexProjection
end FiberBlocks
end NonlinearBKNMorphism.Bochner
