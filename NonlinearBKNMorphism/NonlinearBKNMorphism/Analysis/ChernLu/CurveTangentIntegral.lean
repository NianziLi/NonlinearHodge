import NonlinearBKNMorphism.Analysis.ChernLu.CurveAtlasDegree

/-!
# The coefficient of the tangent first Chern form

The mixed derivative of a real logarithmic potential has real part one
quarter of its real Levi form. The unitary rescaling of a coordinate
frame contributes only a constant to this potential.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve
open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff ComplexConjugate

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open HiggsHamiltonianDescent LineCurvature SurfaceMarking

/-- The normalization of the scalar mixed derivative in the plane. -/
theorem lap_real {f : ℂ → ℝ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) :
    (lap f z).re = levi f z ![1,I] / 4 := by
  let L := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp (Bochner.Line.holPart (B := ℂ))
  have he : del f =ᶠ[𝓝 z] L ∘ fderiv ℝ f := by
    filter_upwards [hf] with w hw
    have hd := (ofRealCLM.hasFDerivAt.comp w
      (hw.differentiableAt (by simp)).hasFDerivAt).fderiv
    change conj ((2 : ℂ)⁻¹ * (fderiv ℝ (ofRealCLM ∘ f) w 1 +
      I * fderiv ℝ (ofRealCLM ∘ f) w I)) = Bochner.Line.holPart (fderiv ℝ f w) 1
    rw [hd, Bochner.Line.holPart_apply, div_eq_inv_mul]
    simp [smul_eq_mul,sub_eq_add_neg]
    left
    exact map_ofNat _ _
  have hz := hf.self_of_nhds
  have hd := (L.hasFDerivAt.comp z
    ((hz.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hh (v : ℂ) : fderiv ℝ (del f) z v = Bochner.Line.holPart
      (fderiv ℝ (fderiv ℝ f) z v) 1 := by
    rw [he.fderiv_eq,hd]
    rfl
  have hv := levi_diag hz 1
  rw [smul_eq_mul,mul_one] at hv
  rw [lap,delBar,hh,hh,hv, Bochner.Line.holPart_apply, Bochner.Line.holPart_apply,← ofReal_ofNat]
  simp [-ofReal_ofNat,smul_eq_mul]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ,ℂ) 1 S]
    (Ω : Subfibrations.TwoForm ℂ S) (hΩ : Hermitian (baseComplex ℂ S) Ω)

local notation "c" => chartAt ℂ

theorem coordinate_lap_tangent (x : S) :
    (-lap (fun z => Real.log (coordinateNorm Ω hΩ x z)) (c x x)).re =
      Real.pi * val (tangentAtlas Ω hΩ (by simp)).c₁ x ![1,I] := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index ℂ) = 1 by simp [Index]))
  let v := unitaryFrame Ω hΩ x default
  let F := (tangent Ω hΩ).weightChart x x
  let f := fun z => Real.log (coordinateNorm Ω hΩ x z)
  let k := Real.log (‖v‖ ^ 2)
  have hF : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ F z := by
    filter_upwards [in_target x] with z hz
    exact (tangent Ω hΩ).chart_log x hz ((c x).map_target hz)
  have hf : ∀ᶠ z in 𝓝 (c x x), ContDiffAt ℝ ∞ f z := by
    filter_upwards [in_target x] with z hz
    exact (coordinateNorm_smooth Ω hΩ x hz).log (coordinateNorm_pos Ω hΩ x hz).ne'
  have he : F =ᶠ[𝓝 (c x x)] fun z => k + f z := by
    filter_upwards [in_target x] with z hz
    change Real.log (‖unitary Ω hΩ ((c x).symm z)
      (backD x (c x ((c x).symm z)) v)‖ ^ 2) = k + f z
    have hv : v ≠ 0 := (unitaryFrame Ω hΩ x).ne_zero _
    have hd : backD x z v = v • backD x z 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [(c x).right_inv hz,hd,map_smul,norm_smul,mul_pow]
    exact Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) (coordinateNorm_pos Ω hΩ x hz).ne'
  have hL : lap F (c x x) = lap f (c x x) := by
    rw [lap_congr he,lap_add (Eventually.of_forall fun _ => contDiffAt_const) hf,
      lap_const,zero_add]
  change (-lap f (c x x)).re = Real.pi * (-(4 * Real.pi)⁻¹ * levi F (c x x) ![1,I])
  rw [neg_re,← hL,lap_real hF]
  field_simp

variable [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [CompactSpace S]

/-- Integration of the first Chern form of the actual tangent line.
The metric and the atlas on both sides are the original ones. -/
theorem atlasIntegral_tangentDegree (h : ComplexAtlas S)
    {A : Type*} (U : AtlasPartition (charts h) A) {D : S → ℂ → ℂ}
    (hd : Density h D)
    (he : ∀ x, D x (c x x) = -lap (fun z => Real.log (coordinateNorm Ω hΩ x z)) (c x x)) :
    (atlasIntegral U D).re = Real.pi * tangentDegree Ω hΩ (by simp) := by
  let L := tangentAtlas Ω hΩ (by simp)
  have hval (x : S) : (D x (c x x)).re = coordinateNorm Ω hΩ x (c x x) *
      (Real.pi * contraction (unitaryFrame Ω hΩ x) (fun a b => val L.c₁ x ![a,b])) := by
    rw [he, coordinate_lap_tangent, mul_left_comm, trace_coordinateNorm]
  have hc := continuous_two_trace Ω hΩ L.smooth_c₁
  change _ = Real.pi * twoDegree Ω hΩ L.c₁
  rw [atlasIntegral_real Ω hΩ h U hd (continuous_const.mul hc) hval]
  simp only [Pi.mul_apply]
  rw [integral_const_mul,
    twoDegree_eq_integral Ω hΩ (by simp), ← wedgeVolume_eq_metric hΩ]
  simp only [Module.finrank_self,Nat.cast_one,div_one]

end NonlinearBKNMorphism.ChernLu.Normal.Curve
