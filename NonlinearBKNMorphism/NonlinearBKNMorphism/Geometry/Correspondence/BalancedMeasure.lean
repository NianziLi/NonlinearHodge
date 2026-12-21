import NonlinearBKNMorphism.Geometry.Correspondence.BalancedCoherent

/-!
# The volume measure of the globally normalized balanced metric

Multiply the reference measure by the quotient of the new and old
volume densities. The ratio is independent of the chart. The atlas
transfer formula and finite partition of unity imply its integrability.
The new volume charts have Jacobian equal to the reciprocal square
root of the determinant of the global fundamental form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Graphs.Hamiltonian MeasureTheory Filter
open scoped Manifold ContDiff Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace VolumeAtlas

/-- Change the reference measure while retaining the atlas, basis and
partition of unity. -/
structure Reweight (A : VolumeAtlas σ τ) where
  factor : S → ℝ
  positive : ∀ s, 0 < factor s
  integrable : Integrable factor σ

namespace Reweight
variable (R : A.Reweight)

def measure : Measure S := σ.withDensity fun s => ENNReal.ofReal (R.factor s)

theorem finite : IsFiniteMeasure R.measure :=
  isFiniteMeasure_withDensity ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt R.integrable.2).ne

def patch (i : Fin A.count) : DensityChart R.measure τ where
  chart := (A.patch i).chart
  jac s := (A.patch i).jac s / R.factor s
  outside s hs := by rw [(A.patch i).outside s hs, zero_div]
  positive s hs := div_pos ((A.patch i).positive s hs) (R.positive s)
  transfer f hf hc ht := by
    have hm := R.integrable.aemeasurable.ennreal_ofReal
    have hlt : ∀ᵐ s ∂σ, ENNReal.ofReal (R.factor s) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have he (s : S) :
        (ENNReal.ofReal (R.factor s)).toReal •
          ((A.patch i).jac s / R.factor s * f ((A.patch i).chart s)) =
          (A.patch i).jac s * f ((A.patch i).chart s) := by
      rw [ENNReal.toReal_ofReal (R.positive s).le, smul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ (R.positive s).ne']
    unfold measure
    rw [integrable_withDensity_iff_integrable_smul₀' hm hlt,
      integral_withDensity_eq_integral_toReal_smul₀ hm hlt]
    simp_rw [he]
    exact (A.patch i).transfer f hf hc ht

def atlas : VolumeAtlas R.measure τ where
  count := A.count
  dim := A.dim
  basis := A.basis
  patch := R.patch
  chart_diff := A.chart_diff
  inverse_diff := A.inverse_diff
  weight := A.weight
  nonneg := A.nonneg
  partition := A.partition
  subordinate := A.subordinate
  cutoff := A.cutoff
  regular := A.regular
  compact := A.compact
  inside := A.inside
  represents := A.represents

theorem jacobianLaw (jac : A.JacobianLaw) : R.atlas.JacobianLaw := by
  intro i j s hi hj
  change (A.patch j).jac s / R.factor s = (A.patch i).jac s / R.factor s *
    |(fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart s)).det|
  rw [jac i j s hi hj, div_mul_eq_mul_div]

/-- The horizontal and vertical source blocks do not depend on the
choice of the base reference measure. -/
def blocks (P : FiberBlocks g A C π) : FiberBlocks g R.atlas C π where
  patch := P.patch
  index := P.index
  base := P.base
  vertical := P.vertical
  fiber := P.fiber
  inside := P.inside
  product := P.product
  H := P.H
  Z := P.Z
  horizontal_block := P.horizontal_block
  vertical_block := P.vertical_block

variable {P : FiberBlocks g A C π}

def transitions (O : P.Transitions) : (R.blocks P).Transitions := by
  intro i j s hi hj
  let o := O i j s hi hj
  exact ⟨o.e,o.same,o.weight,o.measurable,o.volume,o.product,o.frame⟩

def projection (D : P.ComplexProjection) : (R.blocks P).ComplexProjection where
  J := D.J
  square := D.square
  pair := D.pair
  spans := D.spans

end Reweight
end VolumeAtlas

namespace FiberBlocks.ComplexProjection
variable {P : FiberBlocks g A C π} (D : P.ComplexProjection)
    [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure dV] [Nonempty F]
    [FiniteDimensional ℝ B] (O : P.Transitions) (jac : A.JacobianLaw) (hm : 2 < A.dim)

/-- Quotient of the metric volume by the reference volume. -/
def ratio (s : S) : ℝ :=
  let i := (A.covers s).choose
  (A.patch i).jac s * (D.raw i s (A.covers s).choose_spec).density

theorem ratio_pos (s : S) : 0 < D.ratio s :=
  mul_pos ((A.patch _).positive s (A.covers s).choose_spec)
    (D.raw _ s (A.covers s).choose_spec).density_positive

include O hm in
theorem volume_pos (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    0 < D.volume i ((A.patch i).chart s) := by
  rw [D.volume_eq O hm i s hi]
  exact (D.raw i s hi).density_positive

include O hm in
theorem volume_regular (i : Fin A.count) (y : B) (hy : y ∈ (A.patch i).chart.target) :
    ContDiffAt ℝ 1 (D.volume i) y := by
  let M (z : B) := Matrix.of (fun a b => P.push i a b z)
  have h (z : B) (hz : z ∈ (A.patch i).chart.target) :
      D.volume i z = (M z).det ^ ((↑(A.dim - 2) : ℝ)⁻¹) := by
    rw [← (A.patch i).chart.right_inv hz, D.volume_eq O hm i _ ((A.patch i).chart.map_target hz)]
    simp only [PositiveBivector.density, PositiveBivector.matrix, M,
      funext (fun a => funext (D.raw_coeff i _ ((A.patch i).chart.map_target hz) a))]
  have hp : 0 < (M y).det := by
    have hi := (A.patch i).chart.map_target hy
    have e : M y = (D.raw i _ hi).matrix := by
      ext j l
      simp only [M, PositiveBivector.matrix, Matrix.of_apply, D.raw_coeff,
        (A.patch i).chart.right_inv hy]
    rw [e]
    exact PositiveBivector.det_positive _
  have hd := PositiveBivector.det_regular (M := M) (fun j l => P.smooth i j l y hy)
  apply (hd.rpow_const_of_ne (p := (↑(A.dim - 2) : ℝ)⁻¹) hp.ne').congr_of_eventuallyEq
  exact ((A.patch i).chart.open_target.eventually_mem hy).mono h

include O jac hm in
theorem ratio_eq (j : Fin A.count) (s : S) (hj : s ∈ (A.patch j).chart.source) :
    D.ratio s = (A.patch j).jac s * D.volume j ((A.patch j).chart s) := by
  let i := (A.covers s).choose
  have hi : s ∈ (A.patch i).chart.source := (A.covers s).choose_spec
  rw [A.jac_baseChange jac i j s hi hj, mul_assoc, D.volume_change O hm i j s hi hj,
    D.volume_eq O hm i s hi]
  rfl

/-- No regularity of the original Jacobians is needed to construct
the new measure, once the overlap law holds. -/
def metricWeight (O : P.Transitions) (jac : A.JacobianLaw) (hm : 2 < A.dim) :
    A.Reweight where
  factor := D.ratio
  positive := D.ratio_pos
  integrable := (A.density_integral D.ratio D.volume
    (fun i y hy => (D.volume_regular O hm i y hy).continuousAt) (D.ratio_eq O jac hm)).1

theorem metric_jac (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    ((D.metricWeight O jac hm).atlas.patch i).jac s = (D.volume i ((A.patch i).chart s))⁻¹ := by
  change (A.patch i).jac s / D.ratio s = _
  rw [D.ratio_eq O jac hm i s hi]
  exact div_mul_cancel_left₀ ((A.patch i).positive s hi).ne' _

theorem metric_jac_continuous (i : Fin A.count) :
    ContinuousOn ((D.metricWeight O jac hm).atlas.patch i).jac
      ((D.metricWeight O jac hm).atlas.patch i).chart.source := by
  have hc : ContinuousOn (fun s => D.volume i ((A.patch i).chart s))
      (A.patch i).chart.source :=
    fun s hs => ((D.volume_regular O hm i _ ((A.patch i).chart.map_source hs)).continuousAt.comp
      ((A.patch i).chart.continuousAt hs)).continuousWithinAt
  exact (hc.inv₀ (fun s hs => (D.volume_pos O hm i s hs).ne')).congr (D.metric_jac O jac hm i)

omit [MeasurableSpace B] [FiniteDimensional ℝ B] in
private theorem tensor_ext {m : ℕ} {b : Module.Basis (Fin m) ℝ B} {J : B →L[ℝ] B}
    {Q Q' : PositiveBivector b J} (h : ∀ i j, Q.D i j = Q'.D i j) : Q = Q' := by
  cases Q
  cases Q'
  congr 1
  exact funext fun i => funext (h i)

/-- After changing the measure, the normalized bivector is exactly
the volume-normalized root constructed before changing the measure. -/
theorem metric_normalized (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    (((D.metricWeight O jac hm).projection D).normalized i s hi : PositiveBivector A.basis (D.J i s)) =
      (D.raw i s hi).root := by
  apply tensor_ext (b := A.basis) (J := D.J i s)
  intro j l
  change ((D.metricWeight O jac hm).atlas.patch i).jac s * P.push i j l ((A.patch i).chart s) =
    (D.raw i s hi).density⁻¹ * (D.raw i s hi).D j l
  rw [D.metric_jac O jac hm i s hi, D.volume_eq O hm i s hi, D.raw_coeff]

local notation "N" => Module.finrank ℝ B / 2

/-- The balanced input for integration with respect to the volume
of the global Hermitian metric. -/
def metricBalance (O : P.Transitions) (jac : A.JacobianLaw) (hm : 2 < A.dim) :
    Balanced (D.metricWeight O jac hm).atlas N :=
  let w := D.metricWeight O jac hm
  (w.projection D).coherentBalance (w.transitions O) (w.jacobianLaw jac)

theorem metric_columns (i : Fin A.count) (j l : Fin A.dim) :
    (D.metricBalance O jac hm).D i j l = P.push i j l := rfl

theorem metric_unitary (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (r l : Fin N) :
    D.localMetric i ((A.patch i).chart s) ((D.metricBalance O jac hm).v i s r)
      ((D.metricBalance O jac hm).v i s l) = if r = l then 1 else 0 := by
  rw [D.localMetric_eq O hm i s hi, ← D.metric_normalized O jac hm i s hi]
  let w := D.metricWeight O jac hm
  exact (w.projection D).coherent_unitary (w.transitions O) (w.jacobianLaw jac) i s hi r l

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    (hI : D.InverseComplex)

/-- The degree frame for the normalized metric. -/
def metricBasis (O : P.Transitions) (jac : A.JacobianLaw) (hm : 2 < A.dim)
    (hI : D.InverseComplex) : S → Module.Basis (Fin N) ℂ B :=
  ((D.metricWeight O jac hm).projection D).coherentBasis hI

theorem metricFrameCharts
    (smooth : ∀ i, ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (A.patch i).chart.symm
      (A.patch i).chart.target) :
    FrameCharts (D.metricBalance O jac hm) (D.metricBasis O jac hm hI) :=
  let w := D.metricWeight O jac hm
  (w.projection D).coherentFrameCharts (w.transitions O) (w.jacobianLaw jac) hI
    smooth (D.metric_jac_continuous O jac hm)

/-- The resulting complex basis is orthonormal for the global metric
on the tangent space, independently of all chart indices. -/
theorem metricBasis_unitary (s : S) (r l : Fin N) :
    (D.globalMetric s).form (D.metricBasis O jac hm hI s r) (D.metricBasis O jac hm hI s l) =
      if r = l then 1 else 0 := by
  obtain ⟨i,hi⟩ := A.covers s
  let w := D.metricWeight O jac hm
  have hv (k : Fin N) :
      A.tangentCoords i s hi (D.metricBasis O jac hm hI s k) =
        (D.metricBalance O jac hm).v i s k := by
    unfold metricBasis
    rw [(w.projection D).coherentBasis_eq hI s]
    rfl
  refine (D.globalMetric_chart O hm i s hi (D.metricBasis O jac hm hI s r)
    (D.metricBasis O jac hm hI s l)).trans ?_
  rw [hv r, hv l, ← D.localMetric_eq O hm i s hi]
  exact D.metric_unitary O jac hm i s hi r l

end FiberBlocks.ComplexProjection
end NonlinearBKNMorphism.Bochner
