import NonlinearBKNMorphism.Analysis.ChernLu.CurveCoordinateNorm
import NonlinearBKNMorphism.Cohomology.Sections.ChernDegree
import NonlinearBKNMorphism.Cohomology.Sections.TwoFormDegree
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integration in a plane chart of a complex curve

The real Gram density of the frame (1,i) is the conformal coefficient
itself. Its reference Haar measure is usual Lebesgue area.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Hermitian (baseComplex ℂ S) Ω)

attribute [local instance] realAtlas
local notation "c" => chartAt ℂ


private theorem chart_vectors (i x : S) (hx : x ∈ (c i).source) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) i).symmL ℝ x v = backD i (c i x) v := by
  rw [TangentBundle.symmL_trivializationAt hx]
  change mfderivWithin 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (c i).symm (Set.range (id : ℂ → ℂ)) (c i x) v = _
  rw [Set.range_id, mfderivWithin_univ]
  exact backD_real i (c i x) ((c i).map_source hx) v

theorem density_eq_coordinateNorm (i x : S) (hx : x ∈ (c i).source) :
    (baseMetric Ω hΩ).density basisOneI 1 i x = coordinateNorm Ω hΩ i (c i x) := by
  let g := baseMetric Ω hΩ
  let u := backD i (c i x) 1
  let v (j : Fin 2) : ℂ := (trivializationAt ℂ (TangentSpace 𝓘(ℝ,ℂ)) i).symmL ℝ x (basisOneI j)
  have hv : v 0 = u := by
    rw [show v 0 = _ from chart_vectors i x hx (basisOneI 0)]
    simp [u]
  have hw : v 1 = I • u := by
    rw [show v 1 = _ from chart_vectors i x hx (basisOneI 1)]
    rw [show basisOneI 1 = I by simp, show u = backD i (c i x) 1 from rfl,
      ← map_smul,smul_eq_mul,mul_one]
  have h10 : g.form x (I • u) u = 0 := by
    rw [show g.form x (I • u) u = _ from baseMetric_form Ω hΩ x u u]
    exact (val Ω x).map_eq_zero_of_eq ![u,u] (i := 0) (j := 1) rfl (by decide)
  have h01 := (g.symm x u (I • u)).trans h10
  have h11 : g.form x (I • u) (I • u) = g.form x u u :=
    baseMetric_form Ω hΩ x u (I • u)
  have h00 : g.form x u u = coordinateNorm Ω hΩ i (c i x) := by
    rw [coordinateNorm, (c i).left_inv hx, unitary_norm]
    rfl
  rw [MetricTensor.density, Matrix.det_fin_two]
  simp only [LinearMap.BilinForm.toMatrix_apply]
  change (Nat.factorial 1 : ℝ) * Real.sqrt
    |g.form x (v 0) (v 0) * g.form x (v 1) (v 1) -
     g.form x (v 0) (v 1) * g.form x (v 1) (v 0)| = _
  rw [hv,hw,h11,h01,h10,h00,zero_mul,sub_zero,← sq,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (coordinateNorm_pos Ω hΩ i ((c i).map_source hx)).le]
  simp

private theorem scaled_two (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (a v : ℂ) :
    A ![a • v,I • (a • v)] = ‖a‖ ^ 2 * A ![v,I • v] := by
  let M := Graphs.Hamiltonian.bilinear A
  have hv (u : ℂ) : M u u = 0 :=
    A.map_eq_zero_of_eq ![u,u] (i := 0) (j := 1) rfl (by decide)
  have he : M (I * v) v = - M v (I * v) := by
    have hs := hv (I * v + v)
    simp only [map_add,LinearMap.add_apply,hv,zero_add,add_zero] at hs
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hs)
  have h : a • v = a.re • v + a.im • (I • v) :=
    NonlinearHodge.PaperGeometry.complex_smul_split a v
  change M (a • v) (I • (a • v)) = ‖a‖ ^ 2 * M v (I • v)
  rw [h,smul_add,smul_comm I a.re,smul_comm I a.im,smul_smul,I_mul_I,neg_one_smul]
  simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hv, he, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem trace_coordinateNorm (α : Subfibrations.TwoForm ℂ S) (x : S) :
    coordinateNorm Ω hΩ x (c x x) *
      contraction (unitaryFrame Ω hΩ x) (fun a b => val α x ![a,b]) = val α x ![1,I] := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index ℂ) = 1 by simp [Index]))
  let v := unitaryFrame Ω hΩ x default
  let a := coeff Ω hΩ x 1
  have h : a • v = (1 : ℂ) := coeff_mul Ω hΩ x 1
  have hΩv : val Ω x ![v,I • v] = 1 := by
    simpa only [realFrame, Sum.elim_inl, ite_true] using!
      unitaryFrame_spec Ω hΩ x (.inl default) (.inl default)
  have hc : coordinateNorm Ω hΩ x (c x x) = ‖a‖ ^ 2 := by
    rw [coordinateNorm_center, unitary_norm, ← h, scaled_two, hΩv, mul_one]
  have he := scaled_two (val α x) a v
  rw [h,smul_eq_mul,mul_one] at he
  rw [hc, contraction, Fintype.sum_unique]
  exact he.symm

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

theorem setIntegral_coordinateNorm (i : S) {f : S → ℝ} (hf : Continuous f) :
    (∫ x in (c i).source, f x ∂wedgeVolume Ω hΩ) =
      ∫ z in (c i).target, coordinateNorm Ω hΩ i z * f ((c i).symm z) := by
  let g := baseMetric Ω hΩ
  let e := c i
  have hv : basisOneI.addHaar = (volume : Measure ℂ) :=
    (Module.Basis.addHaar_eq_iff _ _).mpr orthonormalBasisOneI.volume_parallelepiped
  have he := e.open_target.measurableSet
  have hm : AEMeasurable e.symm ((volume.withDensity (g.weight basisOneI 1 i)).restrict e.target) :=
    e.symm.continuousOn.aemeasurable he
  have hw : AEMeasurable (g.weight basisOneI 1 i) (volume.restrict e.target) :=
    ((g.density_continuous basisOneI 1 i).comp e.symm.continuousOn
      (fun _ hz => e.map_target hz)).aemeasurable he |>.ennreal_ofReal
  rw [wedgeVolume_eq_metric, Module.finrank_self,
    g.volume_basis (Module.finBasis ℝ ℂ) 1 basisOneI, g.restrict_volume, MetricTensor.chartMeasure, hv]
  rw [integral_map hm hf.aestronglyMeasurable, restrict_withDensity he,
    integral_withDensity_eq_integral_toReal_smul₀ hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) he] with z hz
  change (ENNReal.ofReal (g.density basisOneI 1 i (e.symm z))).toReal • _ = _
  rw [ENNReal.toReal_ofReal (g.density_pos basisOneI 1 i _ (e.map_target hz)).le,
    smul_eq_mul, show g.density basisOneI 1 i (e.symm z) = _ from
      density_eq_coordinateNorm Ω hΩ i _ (e.map_target hz), e.right_inv hz]

end NonlinearBKNMorphism.ChernLu.Normal.Curve
