import ComplexFiberBundle.Geometry.Mabuchi.DensityDivergence
import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry
import ComplexFiberBundle.Geometry.KahlerFibrations.SmoothAdaptedKahlerFrame
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.Mabuchi.NormalizedVolumeCoefficient

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeOrientation
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
namespace ComplexFiberBundle.Geometry.Mabuchi

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {n : ℕ}

open private density_change patchVolume patch_apply param_measurable
  from ComplexFiberBundle.Geometry.KahlerFibrations.KahlerVolumeDensity

namespace PotentialEstimate

lemma axis_eq_frame (i : Fin n × Bool) : realFrame n i = axis i := by
  rw [← realAxes_ray]
  change complexify (Pi.basisFun ℝ (Fin n × Bool) i) = complexify (basisRay i)
  simp [Pi.basisFun_apply,basisRay]

lemma repr_eq_axes (z : Coord n) (i : Fin n × Bool) :
    (realFrame n).repr z i = (realAxes n).symm z i := by
  rfl

lemma matrix_eq (P : Coord n →L[ℝ] Coord n) :
    frameMatrix P = LinearMap.toMatrix (realFrame n) (realFrame n) P.toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix_apply,repr_eq_axes,axis_eq_frame]
  rfl

lemma frameTrace_eq (P : Coord n →L[ℝ] Coord n) :
    frameTrace P = ∑ i, (realFrame n).coord i (P (realFrame n i)) := by
  unfold frameTrace
  rw [matrix_eq]
  simp only [LinearMap.toMatrix_apply,Module.Basis.coord_apply]
  rfl

lemma canonical_density (B : Bilinear n) (hb : ∀ i j : Fin n × Bool,
    B (axis i) (axis j) = if i.1 = j.1 ∧ i.2 ≠ j.2 then
      (if i.2 then (-1:ℝ) else 1) else 0) :
    symplecticDensity B = 1 := by
  let T := formMatrix B
  have he (i j : Fin n × Bool) :
      T i j = if j = (i.1,!i.2) then (if i.2 then (1:ℝ) else -1) else 0 := by
    change B (realFrame n j) (realFrame n i) = _
    rw [axis_eq_frame,axis_eq_frame,hb]
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,b⟩
    cases a <;> cases b <;> simp
  have ht : T * T.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (i.1,!i.2)]
    · rw [Matrix.transpose_apply,he,he]
      rcases i with ⟨i,a⟩
      rcases j with ⟨j,b⟩
      cases a <;> cases b <;> simp
    · intro k _ hk
      rw [he,ite_eq_right hk,zero_mul]
    · simp
  have hh := congrArg Matrix.det ht
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hh
  have h : |T.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, pow_two,hh,Real.sqrt_one]
  change Real.sqrt |T.det| = 1
  rw [h,Real.sqrt_one]

lemma adapted_change {B : Bilinear n} (ha : ∀ a, B a a = 0)
    (hj : ∀ a b, B (Complex.I • a) (Complex.I • b) = B a b)
    {e : Fin n → Coord n} (he : Adapted B e) :
    ∃ P : Coord n →L[ℝ] Coord n, ∀ i j : Fin n × Bool,
      frameForm B P (axis i) (axis j) = if i.1 = j.1 ∧ i.2 ≠ j.2 then
        (if i.2 then (-1:ℝ) else 1) else 0 := by
  let f := fun i : Fin n × Bool => if i.2 then Complex.I • e i.1 else e i.1
  let P := ((realFrame n).constr ℝ f).toContinuousLinearMap
  have hp (i : Fin n × Bool) : P (axis i) = f i := by
    rw [← axis_eq_frame]
    exact (realFrame n).constr_basis ℝ f i
  refine ⟨P,?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [frameForm_apply,hp,hp]
  cases a <;> cases b <;> simp [f,hj,he.1,he.2.1]
  rw [skewOfAlt ha,he.1]
  by_cases h : i = j <;> simp [h,eq_comm]

lemma chartLebesgue_eq (n : ℕ) :
    chartLebesgue n = Measure.map (realAxes n).toHomeomorph.toMeasurableEquiv
      (volume : Measure (RealCoord n)) := by
  change chartLebesgue n = Measure.map (realAxes n) (volume : Measure (Fin n × Bool → ℝ))
  rw [← addHaarMeasure_eq_volume_pi, ← Module.Basis.parallelepiped_basisFun,
    ← Module.Basis.addHaar_def, Module.Basis.map_addHaar]
  rfl

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
    {Ω A : Forms n Y}

/-- A change to a unitary frame reduces the exterior-power coefficient
and the determinant density to their common value on the standard axes. -/
theorem coeff_eq_density (hΩ : Kahler Ω)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    volumeCoefficient (Ω c z) = symplecticDensity (Ω c z) := by
  obtain ⟨e,-,he⟩ := smoothAdaptedChartFrame hΩ c
  have h := (hΩ.1 c).2.2 z hz
  have hp := positiveVolumeCoefficient _ h.1 h.2.1 h.2.2.1
  obtain ⟨P,hP⟩ := adapted_change h.1 h.2.1 (he z hz)
  have hdet : (frameMatrix P).det = P.det := by
    rw [matrix_eq, LinearMap.det_toMatrix]
  have h₁ := normalized_coefficient _ hP
  rw [volumeInFrame,hdet] at h₁
  have hd : 0 < P.det := pos_of_mul_pos_left (h₁.symm ▸ zero_lt_one : 0 < P.det * volumeCoefficient (Ω c z)) hp.le
  have h₂ := canonical_density _ hP
  rw [density_change P (frameForm_apply _ _),abs_of_pos hd] at h₂
  exact mul_left_cancel₀ hd.ne' (h₁.trans h₂.symm)

end PotentialEstimate

/-- The exterior-power volume agrees with the real determinant volume. -/
theorem dV_eq_kahlerVolume {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} (hΩ : Kahler Ω) :
    dV Ω = kahlerVolume Ω := by
  have h := PotentialEstimate.coeff_eq_density hΩ
  have he (c : Patch n Y) : chartVolume Ω c = patchVolume Ω c := by
    ext S hS
    have hD : MeasurableSet (c.dom ∩ c.param ⁻¹' S) :=
      c.openDom.measurableSet.inter (param_measurable c hS)
    rw [patch_apply Ω c hS,PotentialEstimate.chartLebesgue_eq,Measure.restrict_map
      (realAxes n).toHomeomorph.toMeasurableEquiv.measurable hD,lintegral_map_equiv,
      chartVolume,Measure.map_apply c.meas hS,coordinateVolume,
      withDensity_apply _ (c.meas hS),Measure.restrict_restrict (c.meas hS), Set.inter_comm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ((realAxes n).toHomeomorph.toMeasurableEquiv.measurable hD)]
      with z hz
    exact congrArg ENNReal.ofReal (h c hz.1)
  unfold dV kahlerVolume
  rw [show chartVolume Ω = patchVolume Ω from funext he]

end ComplexFiberBundle.Geometry.Mabuchi
end
