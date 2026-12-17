import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothReconstruction

/-! # Smooth splitting of the total tangent space along the flat connection -/

noncomputable section

open scoped Manifold ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2500000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.LocallyMarked)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TB" => (ModelWithCorners.tangent IB)

abbrev proj (x : D.total.carrier) : D.total.model →ₗ[ℝ] S.model :=
  (TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x).restrictScalars ℝ

variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace T] [ChartedSpace H T] {p : T} {f : T → D.total.carrier}
  {b : ∀ t, TangentSpace 𝓘(ℝ,D.total.model) (f t)}

include h

theorem proj_smooth
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p) :
    ContMDiffAt I TB ∞ (fun t => (⟨D.projection (f t),proj (D := D) (f t) (b t)⟩ :
      TangentBundle IB S.carrier)) p := by
  have hs : ContMDiff IX IB ∞ D.projection := a.projection_smooth h
  have ht : ContMDiff TX TB ∞ (tangentMap IX IB D.projection) :=
    hs.contMDiff_tangentMap (by simp)
  apply (ht.contMDiffAt.comp p hb).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  change _ = (⟨D.projection (f t),mfderiv IX IB D.projection (f t) (b t)⟩ :
    TangentBundle IB S.carrier)
  rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic (f t))).mfderiv]
  rfl

theorem verticalPart_smooth
    (hb : ContMDiffAt I TX ∞ (fun t => (⟨f t,b t⟩ : TangentBundle IX D.total.carrier)) p) :
    SmoothVerticalAt I f (fun t => (a.descend (f t)).verticalPart (b t)) p := by
  have hf := (tangent_smooth_along_iff (M := D.total) (f := f) (w := b)).mp hb |>.1
  have hp := a.proj_smooth h hb
  have hg := a.gm_smooth_along h (u := fun t => proj (D := D) (f t) (b t)) hf hp
  exact tangent_sub_smooth_along (M := D.total) hb hg

theorem gm_complex_smooth {μ : ∀ t, TangentSpace IB (D.projection (f t))}
    (hf : ContMDiffAt I IX ∞ f p)
    (hμ : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),μ t⟩ : TangentBundle IB S.carrier)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,(a.descend (f t)).gm.val
      (Complex.I • (show S.model from μ t))⟩ : TangentBundle IX D.total.carrier)) p := by
  have hi := tangent_I_smooth_along (M := S) (f := fun t => D.projection (f t)) (w := μ) hμ
  exact a.gm_smooth_along h (u := fun t => Complex.I • (show S.model from μ t)) hf hi

theorem holPart_smooth {μ : ∀ t, TangentSpace IB (D.projection (f t))}
    (hf : ContMDiffAt I IX ∞ f p)
    (hμ : ContMDiffAt I TB ∞
      (fun t => (⟨D.projection (f t),μ t⟩ : TangentBundle IB S.carrier)) p) :
    ContMDiffAt I TX ∞ (fun t => (⟨f t,(nativeHolPart D (f t) (a.descend (f t)).gm).val
      (μ t)⟩ : TangentBundle IX D.total.carrier)) p := by
  have gm := a.gm_smooth_along h hf hμ
  have hi := tangent_I_smooth_along (M := D.total) (a.gm_complex_smooth h hf hμ)
  have hs := tangent_sub_smooth_along (M := D.total) gm hi
  exact tangent_complex_smul_smooth_along (M := D.total) (2 : ℂ)⁻¹ hs

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
