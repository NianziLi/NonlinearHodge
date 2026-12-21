import NonlinearBKNMorphism.Geometry.HarmonicMetrics.QuotientGram

noncomputable section

open Filter Matrix ChartedSpace IsManifold
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Frobenius
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.CentralExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanHorizontalCurvature
open ComplexFiberBundle.Analysis.HarmonicMaps.CartanGeometry

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G : Type*} [Group G] (K : Subgroup G)
    (ρ : G →* HMat n) (hu : ∀ k ∈ K, (ρ k)ᴴ = ρ (k⁻¹))

local instance gdTopology {r : ℕ} : TopologicalSpace (HMat r) := gramTopology
local instance gdModule {r : ℕ} : Module ℝ (HMat r) := gramModule
local instance gdCModule {r : ℕ} : Module ℂ (HMat r) := gramCModule
local instance gdCharts {r : ℕ} : ChartedSpace (HMat r) (HMat r) := gramCharts

local notation "pK" => (QuotientGroup.mk : G → G ⧸ K)


section differential
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}

theorem fdMul {F H : U → HMat n} (hF : DifferentiableAt ℝ F x)
    (hH : DifferentiableAt ℝ H x) (v : U) :
    fderiv ℝ (fun z => F z * H z) x v =
      F x * fderiv ℝ H x v + fderiv ℝ F x v * H x := by
  rw [fderiv_fun_mul' hF hH]
  rfl

theorem fdStar {F : U → HMat n} (v : U) :
    fderiv ℝ (fun z => (F z)ᴴ) x v = (fderiv ℝ F x v)ᴴ := by
  change fderiv ℝ (fun z => star (F z)) x v = _
  rw [fderiv_star]
  rfl

theorem starDiff {F : U → HMat n} (hF : ContDiffAt ℝ ∞ F x) :
    ContDiffAt ℝ ∞ (fun z => (F z)ᴴ) x :=
  (starL' ℝ : HMat n ≃L[ℝ] HMat n).contDiff.contDiffAt.comp x hF

/-- Logarithmic derivative of an inverse Gram matrix in any smooth local
frame. The right hand side is computed from the moving frame, without
differentiating a matrix inverse. -/
theorem gramVariation {F H : U → HMat n} {v : U} {P T : HMat n}
    (hF : DifferentiableAt ℝ F x) (hH : DifferentiableAt ℝ H x)
    (e : ∀ᶠ y in 𝓝 x, F y * (F y)ᴴ * H y = 1)
    (eP : (F x)ᴴ * H x = P)
    (d : fderiv ℝ F x v = F x * T) :
    F x * (F x)ᴴ * fderiv ℝ H x v = -(F x * (Tᴴ + T) * P) := by
  have hSt : DifferentiableAt ℝ (fun z => (F z)ᴴ) x := hF.star
  have h := congrArg (fun f : U →L[ℝ] HMat n => f v)
    (Filter.EventuallyEq.fderiv_eq (show (fun z => F z * (F z)ᴴ * H z) =ᶠ[𝓝 x]
      (fun _ => (1 : HMat n)) from e) (𝕜 := ℝ))
  have hP : DifferentiableAt ℝ (fun z => F z * (F z)ᴴ) x := hF.mul hSt
  rw [fdMul hP hH, fdMul hF hSt, fdStar, d, conjTranspose_mul, fderiv_const_apply] at h
  apply eq_neg_of_add_eq_zero_left
  rw [← eP]
  simpa only [mul_add, add_mul, mul_assoc, zero_apply] using h

end differential


variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G]
    (hρ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (σ : E →L[ℂ] HMat n)
    (hσ : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G) σ)

local notation "u₀" => unitCoord E G


omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hσ in
theorem repAtOne {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a : U → G} {x : U} (ha : ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,E) ∞ a x)
    (hx : a x = 1) :
    HasFDerivAt (fun z => ρ (a z))
      ((σ.restrictScalars ℝ).comp (fderiv ℝ (fun z => chartAt E (1 : G) (a z)) x)) x := by
  let c := chartAt E (1 : G)
  have hc := (contMDiffAt_iff.mp ha).2
  rw [modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ,hx] at hc
  have hc' : ContDiffAt ℝ ∞ (fun z => c (a z)) x := hc
  have hd := repDerivative ρ E σ hσ
  have hd' : HasFDerivAt (fun z => ρ (c.symm z)) (σ.restrictScalars ℝ) (c (a x)) := by
    rw [hx]
    exact hd
  apply (hd'.comp x (hc'.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
  have hne : a x ∈ c.source := by rw [hx]; exact mem_chart_source E _
  filter_upwards [ha.continuousAt (c.open_source.mem_nhds hne)] with z hz
  exact congrArg ρ (c.left_inv hz).symm

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)

omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hσ hu hi in
theorem rep_skew (v : X) :
    (σ (differential X E K.subtype v))ᴴ = -σ (differential X E K.subtype v) := by
  let c := chartAt X (1 : K)
  let b := unitCoord X K
  let a := fun z => K.subtype (c.symm z)
  let F := fun z => ρ (a z)
  have hb : b ∈ c.target := c.map_source (mem_chart_source X _)
  have ha : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ a b := by
    have hs : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (hi _).comp b (hs.contMDiffAt (c.open_target.mem_nhds hb))
  have ho : a b = 1 := by
    unfold a
    rw [show c.symm b = 1 from c.left_inv (mem_chart_source X _), map_one]
  have h := repAtOne ρ E σ hσ ha ho
  have hF : F b = 1 := by rw [show F b = ρ (a b) from rfl, ho, map_one]
  have he (z : X) : F z * (F z)ᴴ * 1 = 1 := by
    change ρ (a z) * (ρ (a z))ᴴ * 1 = 1
    rw [hu (a z) (c.symm z).property, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have d : fderiv ℝ F b v = F b * σ (differential X E K.subtype v) := by
    rw [hF,one_mul]
    exact congrArg (fun f : X →L[ℝ] HMat n => f v) h.fderiv
  have h0 : (F b)ᴴ * 1 = 1 := by simp [hF]
  have h' := gramVariation (H := fun _ => (1 : HMat n)) h.differentiableAt
    (differentiableAt_const _) (Eventually.of_forall he) h0 d
  change F b * (F b)ᴴ * fderiv ℝ (fun _ : X => (1 : HMat n)) b v = _ at h'
  apply eq_neg_of_add_eq_zero_left
  simpa only [ho, map_one, fderiv_const_apply, zero_apply, mul_zero, mul_one, one_mul,
    neg_eq_zero] using h'.symm

omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hσ hu hi in
theorem rep_selfAdjoint (v : X) :
    (σ (Complex.I • differential X E K.subtype v))ᴴ =
      σ (Complex.I • differential X E K.subtype v) := by
  rw [map_smul, conjTranspose_smul, rep_skew K ρ hu E σ hσ X hi]
  simp
omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hρ in
theorem repRealSmooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,HMat n) ∞ (fun g => ρ g) := by
  intro g
  have h := contMDiffAt_iff.mp (hρ g)
  exact contMDiffAt_iff.mpr ⟨h.1, h.2.restrict_scalars ℝ⟩

include hρ in
theorem repRealInvSmooth :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,HMat n) ∞ (fun g : G => ρ g⁻¹) := by
  intro g
  have h := contMDiffAt_iff.mp ((hρ.comp (contMDiff_inv 𝓘(ℂ,E) ∞)) g)
  exact contMDiffAt_iff.mpr ⟨h.1, h.2.restrict_scalars ℝ⟩

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)]
    (hs : SmoothQuotientSections E K W)

include hρ hu hs in
theorem gramInChart_smooth (a : G ⧸ K) (t : W) (ht : t ∈ (chartAt W a).target) :
    ContDiffAt ℝ ∞ (gram K ρ ∘ (chartAt W a).symm) t ∧
    ContDiffAt ℝ ∞ (gramInv K ρ ∘ (chartAt W a).symm) t := by
  let c := chartAt W a
  obtain ⟨s,hsd,he⟩ := hs (c.symm t)
  have hc : ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ c.symm c.target := contMDiffOn_chart_symm
  have ht' := hc.contMDiffAt (c.open_target.mem_nhds ht)
  have hd := hsd.comp t ht'
  have df := ((repRealSmooth ρ E hρ _).comp t hd).contDiffAt
  have di := ((repRealInvSmooth ρ E hρ _).comp t hd).contDiffAt
  have he' := ht'.continuousAt.eventually he
  constructor
  · apply ((starDiff di).mul di).congr_of_eventuallyEq
    filter_upwards [he'] with z hz
    exact (congrArg (gram K ρ) hz.symm).trans (gram_mk K ρ hu _)
  · apply (df.mul (starDiff df)).congr_of_eventuallyEq
    filter_upwards [he'] with z hz
    exact (congrArg (gramInv K ρ) hz.symm).trans (gramInv_mk K ρ hu _)

omit [LieGroup 𝓘(ℂ,E) ∞ G] in
include hσ in
theorem rep_germ (g : G) :
    DifferentiableAt ℝ (germ E ρ g) u₀ ∧
    ∀ v : E, fderiv ℝ (germ E ρ g) u₀ v = ρ g * σ v := by
  let F := fun z => ρ ((chartAt E (1 : G)).symm z)
  have d : HasFDerivAt F (σ.restrictScalars ℝ) u₀ := repDerivative ρ E σ hσ
  have he : germ E ρ g = fun z => ρ g * F z := funext fun z => map_mul ρ g _
  rw [he]
  refine ⟨(differentiableAt_const _).mul d.differentiableAt, ?_⟩
  intro v
  rw [fdMul (differentiableAt_const _) d.differentiableAt, d.fderiv,
    fderiv_const_apply, zero_apply, zero_mul, add_zero]
  rfl


end ComplexFiberBundle.Geometry.HarmonicMetrics
