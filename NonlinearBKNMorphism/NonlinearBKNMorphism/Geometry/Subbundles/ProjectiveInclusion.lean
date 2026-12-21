import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveRestriction

/-!
# Smooth and immersive projectivization of a subbundle

The actual inclusion of total spaces is a smooth map. Its derivative
in centred product charts is the identity on base directions and the
derivative of an ordinary projective linear embedding in the fibre.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData.Preserves

open Subbundles Subbundles.Projective537 Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Graphs.ComplexCoordinates

variable {B : Type} {E G S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {m k : ℕ} {D : ProjectiveData B S E ι m} {j : G →ₗᵢ[ℂ] E}

section Model

variable (j : G →ₗᵢ[ℂ] E) (e : Ambient k ≃ₗᵢ[ℂ] G) (d : Ambient m ≃ₗᵢ[ℂ] E)

def ratioInclusion (z : Model k) : Model m := ratioCoord d (j (AffineLines.realize e z))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem ratio_read (z : Model k) :
    affineChart d (projectiveMap j (point e z)) = ratioInclusion j e d z := by
  rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem ratio_smooth_at {z : Model k} (hz : index d (j (AffineLines.realize e z)) ≠ 0) :
    ContDiffAt ℂ ∞ (ratioInclusion j e d) z :=
  (ratio_smooth d _ hz).comp z (j.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (AffineLines.realize_smooth e).contDiffAt)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem ratio_injective {z : Model k} (hz : index d (j (AffineLines.realize e z)) ≠ 0)
    {v : Model k} (hv : fderiv ℝ (ratioInclusion j e d) z v = 0) : v = 0 := by
  let J := j.toContinuousLinearMap.restrictScalars ℝ
  let w := j (AffineLines.realize e z)
  let r := AffineLines.realize e
  have hr : DifferentiableAt ℝ r z :=
    ((AffineLines.realize_smooth e).restrict_scalars ℝ).contDiffAt.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (ratioCoord d) ((J ∘ r) z) :=
    ((ratio_smooth d _ hz).restrict_scalars ℝ).differentiableAt (by simp)
  change fderiv ℝ (ratioCoord d ∘ (J ∘ r)) z v = 0 at hv
  rw [fderiv_comp _ hd (J.differentiableAt.comp z hr),
    fderiv_comp _ J.differentiableAt hr,J.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,show fderiv ℝ r z v = _ from AffineLines.realize_deriv e z v] at hv
  obtain ⟨a,ha⟩ := ratio_deriv d w hz
  have h := ha (j (e (direction v)))
  change fderiv ℝ (ratioCoord d) w (j (e (direction v))) = 0 at hv
  rw [hv,show direction (0 : Model m) = 0 by rfl,map_zero] at h
  let b := a (j (e (direction v)))
  have he : (0 : Ambient k) = (index d w)⁻¹ • direction v + b • representative z := by
    apply e.injective
    apply j.injective
    rw [map_zero,map_zero,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    exact h
  have hc := congrArg (fun u : Ambient k => u.ofLp.1) he
  change (0 : ℂ) = (index d w)⁻¹ * 0 + b * 1 at hc
  rw [mul_zero,zero_add,mul_one] at hc
  rw [← hc,zero_smul,add_zero] at he
  have hv' := (smul_eq_zero.mp he.symm).resolve_left (inv_ne_zero hz)
  exact congrArg (fun u : Ambient k => u.ofLp.2) hv'

end Model

variable [IsManifold 𝓘(ℝ,B) ∞ S] (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

local notation "F" => h.data hk
local notation "A₀" => B × Model k
local notation "X₀" => B × Model m

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem chart_inclusion (x : (F).Space) :
    let t := h.inclusion hk x
    let e := (F).preferred x
    let d := D.preferred t
    let i := D.frames.indexAt (D.proj t)
    let q := (F).coordinate i e
    index d (j (AffineLines.realize e (q x))) ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, h.inclusion hk y ∈ (chartAt X₀ t).source ∧
      D.coordinate i d (h.inclusion hk y) = ratioInclusion j e d (q y) := by
  let t := h.inclusion hk x
  let e := (F).preferred x
  let d := D.preferred t
  let i := D.frames.indexAt (D.proj t)
  let q := (F).coordinate i e
  have hi : (F).proj x ∈ D.frames.baseSet i := D.frames.mem_baseSet_at _
  have hp : (F).product i x = ((F).proj x,(F).ray x) := (F).prod_center x
  have he : ((F).product i x).2 ∈ (affineChart e).source := by
    rw [hp]
    exact (F).preferred_mem x
  have hb (y : (F).Space) (hy : (F).proj y ∈ D.frames.baseSet i)
      (hy' : ((F).product i y).2 ∈ (affineChart e).source) :
      (D.product i (h.inclusion hk y)).2 = Projectivization.mk ℂ
        (j (AffineLines.realize e (q y))) ((map_ne_zero_iff j j.injective).mpr
          (frame_ne_zero e (q y))) := by
    rw [h.reads hk i y hy]
    exact congrArg (projectiveMap j) ((affineChart e).left_inv hy').symm
  have hx : index d (j (AffineLines.realize e (q x))) ≠ 0 := by
    apply (chart_source d _ ((map_ne_zero_iff j j.injective).mpr
      (frame_ne_zero e (q x)))).mp
    erw [← hb x hi he]
    exact (show t ∈ (chartAt X₀ t).source from mem_chart_source _ _).2.2
  refine ⟨hx,?_⟩
  have hc : ContinuousAt q x := ((chartAt A₀ x).continuousAt (mem_chart_source _ _)).snd
  have hq := ((index_smooth d).continuous.continuousAt.comp
    (j.continuous.continuousAt.comp ((AffineLines.realize_smooth e).continuous.continuousAt.comp hc)))
  filter_upwards [(chartAt A₀ x).open_source.eventually_mem (mem_chart_source _ _),
    hq.eventually_ne hx] with y hy hn
  have hz := hb y hy.1 hy.2.2
  refine ⟨⟨hy.1,hy.2.1,?_⟩,?_⟩
  · change (D.product i (h.inclusion hk y)).2 ∈ (affineChart d).source
    rw [hz]
    exact (chart_source d _ _).mpr hn
  · change affineChart d (D.product i (h.inclusion hk y)).2 = _
    rw [hz]
    rfl

theorem smooth_inclusion : ContMDiff 𝓘(ℝ,A₀) 𝓘(ℝ,X₀) ∞ (h.inclusion hk) := by
  intro x
  let t := h.inclusion hk x
  let e := (F).preferred x
  let d := D.preferred t
  let i := D.frames.indexAt (D.proj t)
  let q := (F).coordinate i e
  let c := chartAt A₀ x
  let a := chartAt X₀ t
  let f := fun y => ((c y).1,ratioInclusion j e d (q y))
  obtain ⟨hx,hy⟩ := h.chart_inclusion hk x
  have hc : ContMDiffAt 𝓘(ℝ,A₀) 𝓘(ℝ,A₀) ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source _ _))
  have hq : ContMDiffAt 𝓘(ℝ,A₀) 𝓘(ℝ,Model k) ∞ q x :=
    contDiffAt_snd.contMDiffAt.comp x hc
  have hf : ContMDiffAt 𝓘(ℝ,A₀) 𝓘(ℝ,X₀) ∞ f x :=
    (contDiffAt_fst.contMDiffAt.comp x hc).prodMk_space
      (((ratio_smooth_at j e d hx).restrict_scalars ℝ).contMDiffAt.comp x hq)
  have hm : f x = a t := Prod.ext rfl hy.self_of_nhds.2.symm
  have ha : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ a.symm (f x) := by
    rw [hm]
    exact contMDiffOn_chart_symm.contMDiffAt
      (a.open_target.mem_nhds (a.map_source (mem_chart_source _ _)))
  apply (ha.comp x hf).congr_of_eventuallyEq
  filter_upwards [hy] with y hh
  have hy' : f y = a (h.inclusion hk y) := Prod.ext rfl hh.2.symm
  exact (a.left_inv hh.1).symm.trans (congrArg a.symm hy'.symm)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData.Preserves
