import NonlinearBKNMorphism.Geometry.Correspondence.SimpsonWirtinger
import NonlinearBKNMorphism.Geometry.Correspondence.RightLogOverlap
import NonlinearBKNMorphism.Geometry.Correspondence.AdjointGauge
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity

/-!
# Holomorphic transition and Higgs overlap for the Simpson coefficients

The real form transforms by the constant adjoint change of flat frames.
Complex linearity makes the same formula hold for both parts of the
form. The antilinear part gives a holomorphic gauge transition. The
linear part then satisfies the Higgs field overlap rule.
-/

noncomputable section
namespace NonlinearBKNMorphism.Dolbeault

open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.ComplexGeometry.AssociatedBundle NzLean.DifferentialGeometry.Lemma232
open NzLean.NonlinearHarmonicMetrics.Lemma54
open ComplexFiberBundle.Geometry.HarmonicMetrics
open scoped Manifold ContDiff

universe u

variable {E L : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedSpace ℂ L]
    {x : E} {f : E → E}

/-- Both type components transform through the complex derivative of the
base coordinate change. -/
theorem form_overlap {α β : E → E →L[ℝ] L} (J : L →L[ℂ] L)
    (hf : DifferentiableAt ℂ f x)
    (hα : ∀ v, α x v = J (β (f x) (fderiv ℝ f x v))) (v : E) :
    form01 α x v = J (form01 β (f x) (fderiv ℂ f x v)) ∧
    form10 α x v = J (form10 β (f x) (fderiv ℂ f x v)) := by
  have he (w : E) : α x w = J (β (f x) (fderiv ℂ f x w)) := by
    rw [hα,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  unfold form01 form10
  rw [he,he,map_smul]
  exact ⟨coeff_linear J _ _,splitC_map J.toLinearMap true _ _⟩

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    {α β : E → E →L[ℝ] G.model} {g b : E → G.carrier}

open NonlinearBKNMorphism.Subfibrations

theorem real_lie_group : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := by
  let _ : ChartedSpace (G.model × G.model) (G.carrier × G.carrier) :=
    prodChartedSpace G.model G.carrier G.model G.carrier
  have h : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  refine {
    toIsManifold := realAtlasOfComplex _ _
    contMDiff_mul := ?_
    contMDiff_inv := smooth_of_complex h.contMDiff_inv }
  have hm := h.contMDiff_mul
  rw [← modelWithCornersSelf_prod] at hm ⊢
  exact smooth_of_complex hm

local notation "W" => chartAt G.model (1 : G.carrier)

/-- In the two corrected frames the transition is holomorphic, and the
transformed (1,0)-coefficients agree under the adjoint action. -/
theorem group_overlap (c : G.carrier)
    (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ g x)
    (hb : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ b (f x))
    (hf : ContDiffAt ℂ ∞ f x)
    (hα : ∀ v, α x v = localAd G c (β (f x) (fderiv ℝ f x v)))
    (hg' : ∀ v, barD (fun y => W (g y * (g x)⁻¹)) x v = form01 α x v)
    (hb' : ∀ v, barD (fun y => W (b y * (b (f x))⁻¹)) (f x) v = form01 β (f x) v) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,G.model) (fun y => (g y)⁻¹ * c * b (f y)) x ∧
      ∀ v, localAd G (g x)⁻¹ (form10 α x v) =
        localAd G ((g x)⁻¹ * c * b (f x))
          (localAd G (b (f x))⁻¹ (form10 β (f x) (fderiv ℂ f x v))) := by
  let _ := real_lie_group G
  have hd := hf.differentiableAt (by simp)
  have he := form_overlap (localAd G c) hd hα
  constructor
  · apply right_log_transition_comp G c hg hb hf
    intro v
    rw [hg',hb',(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact (he v).1
  · have mul (a d : G.carrier) (w : G.model) :
        localAd G a (localAd G d w) = localAd G (a*d) w := by
      rw [localAd_mul G]
      rfl
    intro v
    rw [(he v).2,mul,mul,mul_inv_cancel_right]

end NonlinearBKNMorphism.Dolbeault
