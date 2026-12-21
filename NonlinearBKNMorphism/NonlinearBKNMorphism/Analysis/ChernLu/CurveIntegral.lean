import NonlinearBKNMorphism.Analysis.ChernLu.CurveTangent

/-!
# The curvature integral and the degree of the tangent line

The analytic part of Gauss–Bonnet is proved by comparing the Chern
form of the actual tangent line with the Laplacian of the logarithm
of the conformal factor. The topological identification of its Chern
number with the Euler characteristic is a separate input.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.Curve

open Complex Filter Bochner Coupling.Global Subfibrations MeasureTheory
open scoped Manifold Topology ContDiff

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Hermitian (baseComplex B S) Ω)

attribute [local instance] complexAtlas realAtlas realFinite

local notation "c" => chartAt B

section Line

variable [Unique (Index B)]

theorem weight_log (s : S) :
    Real.log ∘ conformalFactor Ω hΩ s (axes B default) =ᶠ[𝓝 (position Ω hΩ s s)]
      (tangent Ω hΩ).weightChart s s ∘ (unitary Ω hΩ s).symm := by
  let U := unitary Ω hΩ s
  have hv : U.symm (position Ω hΩ s s) ∈ (c s).target := by
    change U.symm (U (c s s)) ∈ _
    rw [U.symm_apply_apply]
    exact (c s).map_source (mem_chart_source B s)
  filter_upwards [U.symm.continuousAt.preimage_mem_nhds ((c s).open_target.mem_nhds hv)]
    with z hz
  let y := U.symm z
  let t := (c s).symm y
  change Real.log (‖unitary Ω hΩ t (backD s y (U.symm (axes B default)))‖ ^ 2) =
    Real.log (‖unitary Ω hΩ t (backD s (c s t) (unitaryFrame Ω hΩ s default))‖ ^ 2)
  have he : c s t = y := (c s).right_inv hz
  rw [he, show U.symm (axes B default) = _ from unitary_symm_axis Ω hΩ s default]

theorem tangent_value (s : S) :
    let v := unitaryFrame Ω hΩ s default
    (tangent Ω hΩ).c₁ s ![v,I • v] = gaussian Ω hΩ s / (2 * Real.pi) := by
  intro v
  let x := c s s
  let y := position Ω hΩ s s
  let F := (tangent Ω hΩ).weightChart s s
  let U := unitary Ω hΩ s
  let f := Real.log ∘ conformalFactor Ω hΩ s (axes B default)
  let e := axes B default
  let P := U.symm.toContinuousLinearMap.restrictScalars ℝ
  have he : U.symm y = x := U.symm_apply_apply x
  have hs := mem_chart_source B s
  have hh : (c s).symm (c s s) ∈ (tangent Ω hΩ).U s := by
    rw [(c s).left_inv hs]
    exact (tangent Ω hΩ).center s
  have hF : ContDiffAt ℝ ∞ F x := (tangent Ω hΩ).chart_log s ((c s).map_source hs) hh
  have hF' : ContDiffAt ℝ 2 F (P y) := by
    change ContDiffAt ℝ 2 F (U.symm y)
    rw [he]
    exact hF.of_le (by simp)
  have eq : f =ᶠ[𝓝 y] F ∘ P := weight_log Ω hΩ s
  have eq₂ (w : Model B) : second f y w = second F x (U.symm w) := by
    have hv : dir f w =ᶠ[𝓝 y] dir (F ∘ P) w :=
      eq.eventuallyEq_nhds.mono fun t ht => DFunLike.congr_fun ht.fderiv_eq _
    have hh' : second f y w = second (F ∘ P) y w := DFunLike.congr_fun hv.fderiv_eq _
    rw [hh',second_pre _ hF', show P y = x from he]
    rfl
  change -(4 * Real.pi)⁻¹ * levi F x ![v,I • v] = _
  rw [levi_diag hF, ← second_eq_d2 (hF.of_le (by simp)), ← second_eq_d2 (hF.of_le (by simp)),
    gaussian, Fintype.sum_unique]
  change _ = (-(second f y e + second f y (I • e)) / 2) / _
  have hu : U.symm e = v := unitary_symm_axis Ω hΩ s default
  rw [eq₂,eq₂,map_smul,hu]
  ring

end Line

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

def tangentAtlas (hn : Module.finrank ℂ B = 1) : Line.Atlas B S :=
  letI := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  tangent Ω hΩ

def tangentDegree (hn : Module.finrank ℂ B = 1) : ℝ :=
  wedgeDegree Ω hΩ (fun s a b => (tangentAtlas Ω hΩ hn).c₁ s ![a,b])

theorem tangentDegree_eq (hn : Module.finrank ℂ B = 1) :
    tangentDegree Ω hΩ hn = ∫ s, gaussian Ω hΩ s / (2 * Real.pi) ∂wedgeVolume Ω hΩ := by
  let _ := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Index B) = 1 by simpa [Index] using hn))
  have hn' : 0 < Module.finrank ℂ B := by rw [hn]; decide
  rw [tangentDegree,wedgeDegree_eq_degree hΩ hn',← wedgeVolume_eq_metric hΩ, Bochner.degree]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Bochner.contraction,Fintype.sum_unique, show (Module.finrank ℂ B : ℝ) = 1 by exact_mod_cast hn,
    div_one]
  exact tangent_value Ω hΩ s

theorem area_of_degree [CompactSpace S] (hn : Module.finrank ℂ B = 1)
    {genus : ℕ} (hK : ∀ s, gaussian Ω hΩ s = -1)
    (hc : tangentDegree Ω hΩ hn = 2 - 2 * genus) :
    (wedgeVolume Ω hΩ).real Set.univ = 4 * Real.pi * (genus - 1) := by
  rw [tangentDegree_eq] at hc
  simp only [hK,integral_const,smul_eq_mul] at hc
  field_simp at hc
  linarith

end NonlinearBKNMorphism.ChernLu.Normal.Curve
