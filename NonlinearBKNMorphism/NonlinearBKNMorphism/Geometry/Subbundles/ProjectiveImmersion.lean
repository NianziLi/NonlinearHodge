import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveInclusion

/-!
# The canonical immersed family of lines

The inclusion is an immersion independently of the horizontal splitting.
In the preferred coordinates it has a complex linear differential on each
fibre. This gives a family over the original base for every total almost
complex structure extending the vertical one.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData.Preserves

open Subbundles Subbundles.Projective537 Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Graphs Graphs.ComplexCoordinates Subfibrations

variable {B : Type} {E G S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {m k : ℕ} {D : ProjectiveData B S E ι m} {j : G →ₗᵢ[ℂ] E}


variable [IsManifold 𝓘(ℝ,B) ∞ S] (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

local notation "F" => h.data hk
local notation "A₀" => B × Model k
local notation "X₀" => B × Model m

theorem inclusion_derivative (x : (F).Space) (v : A₀) :
    let t := h.inclusion hk x
    let e := (F).preferred x
    let d := D.preferred t
    let i := D.frames.indexAt (D.proj t)
    let q := (F).coordinate i e
    realD A₀ X₀ (h.inclusion hk) x v =
      (v.1, fderiv ℝ (ratioInclusion j e d) (q x) v.2) := by
  let t := h.inclusion hk x
  let e := (F).preferred x
  let d := D.preferred t
  let i := D.frames.indexAt (D.proj t)
  let q := (F).coordinate i e
  let r := D.coordinate i d
  let f := ratioInclusion j e d
  have hu := (h.smooth_inclusion hk x).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,Model m) r (h.inclusion hk x) :=
    (D.smooth_coord i d (x := t) (D.frames.mem_baseSet_at _)
      (show t ∈ (chartAt X₀ t).source from mem_chart_source _ _).2.2).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt 𝓘(ℝ,A₀) 𝓘(ℝ,Model k) q x :=
    ((F).smooth_coord i e (x := x) ((F).frames.mem_baseSet_at _)
      (show x ∈ (chartAt A₀ x).source from mem_chart_source _ _).2.2).mdifferentiableAt (by simp)
  obtain ⟨hz,hh⟩ := h.chart_inclusion hk x
  have hf : DifferentiableAt ℝ f (q x) :=
    ((ratio_smooth_at j e d hz).restrict_scalars ℝ).differentiableAt (by simp)
  apply Prod.ext
  · have he := realD_comp x ((D.smooth_proj (h.inclusion hk x)).mdifferentiableAt
      (by simp)) hu
    have hv := DFunLike.congr_fun he v
    rw [ContinuousLinearMap.comp_apply,D.base_deriv] at hv
    exact hv.symm.trans ((F).base_deriv x v)
  · have he : r ∘ h.inclusion hk =ᶠ[𝓝 x] f ∘ q := hh.mono fun _ hy => hy.2
    have hd := realD_congr (D := A₀) (A := Model m) he
    rw [realD_comp _ ht hu,realD_comp _ hf.mdifferentiableAt hq,realD_model] at hd
    have hv := DFunLike.congr_fun hd v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hv
    exact (D.coord_preferred t _).symm.trans (hv.trans
      (congrArg (fderiv ℝ f (q x)) ((F).coord_preferred x v)))

theorem inclusion_injective_derivative (x : (F).Space) {v : A₀}
    (hz : realD A₀ X₀ (h.inclusion hk) x v = 0) : v = 0 := by
  rw [h.inclusion_derivative hk x v] at hz
  have hfst := congrArg Prod.fst hz
  apply Prod.ext
  · exact hfst
  exact ratio_injective _ _ _ (h.chart_inclusion hk x).1 (congrArg Prod.snd hz)

theorem inclusion_complex (x : (F).Space) (v : A₀) :
    realD A₀ X₀ (h.inclusion hk) x (Complex.I • v) =
      Complex.I • realD A₀ X₀ (h.inclusion hk) x v := by
  rw [h.inclusion_derivative hk x (Complex.I • v),h.inclusion_derivative hk x v]
  let e := (F).preferred x
  let d := D.preferred (h.inclusion hk x)
  let i := D.frames.indexAt ((F).proj x)
  let q := (F).coordinate i e
  have hd : DifferentiableAt ℂ (ratioInclusion j e d) (q x) :=
    (ratio_smooth_at j e d (h.chart_inclusion hk x).1).differentiableAt (by simp)
  refine Prod.ext rfl ?_
  change fderiv ℝ (ratioInclusion j e d) (q x) (Complex.I • v.2) =
    Complex.I • fderiv ℝ (ratioInclusion j e d) (q x) v.2
  rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ _ _) _ _

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData.Preserves
