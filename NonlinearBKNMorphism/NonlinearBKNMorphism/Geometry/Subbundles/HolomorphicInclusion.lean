import NonlinearBKNMorphism.Geometry.Subbundles.ProjectivePresentation
import NonlinearBKNMorphism.Geometry.Subbundles.AdaptedHolomorphic

/-!
# Holomorphicity of the canonical projective inclusion

The antiholomorphic part of the connection preserves the subspace of
an adapted holomorphic frame. In the projective charts the differential
of the inclusion therefore carries the induced complex structure of
the subbundle to the induced complex structure of the ambient bundle.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations Subbundles.Projective537
open Graphs Graphs.ComplexCoordinates Sections
open NzLean.DifferentialGeometry.Definition216

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance inclusionJBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance inclusionJRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000



open private retraction from NonlinearBKNMorphism.Geometry.Subbundles.AdaptedHolomorphic

def antiMatrix (L : D.frames.Connection) (s : S) (v : B) : E →L[ℂ] E :=
  L.form (D.frames.indexAt s) s (Complex.I • v) -
    Complex.I • L.form (D.frames.indexAt s) s v

variable [T2Space S] [SecondCountableTopology S] (L : D.frames.Connection)
local instance inclusionJT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance inclusionJSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

theorem intrinsicJ_read (x : D.Space) (v : X₀) :
    D.intrinsicJ L x v = Complex.I • v +
      (0,fderiv ℝ (ratioCoord (D.preferred x)) (D.lineFrame x x)
        (-(D.antiMatrix L (D.proj x) v.1 (D.lineFrame x x)))) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let b := bundleD (B := B) (V := W₀) D.proj x v
  let e := D.preferred x
  let w := D.lineFrame x x
  let A := L.form (D.frameIndex x) (D.proj x)
  let R := fderiv ℝ (ratioCoord e) w
  have hb : b = v.1 := D.base_deriv x v
  have hw : index e w ≠ 0 := by
    change index (D.preferred x) (D.lineFrame x x) ≠ 0
    rw [D.frame_index_one];exact one_ne_zero
  change ((0 : B),Complex.I • (v.2 - R (-(A b w)))) +
      (Complex.I • b, R (-(A (Complex.I • b) w))) =
    (Complex.I • v.1,Complex.I • v.2) +
      (0,R (-(A (Complex.I • v.1) w - Complex.I • A v.1 w)))
  rw [hb]
  refine Prod.ext ?_ ?_
  · exact (zero_add _).trans (add_zero _).symm
  · change Complex.I • (v.2 - R (-(A v.1 w))) + R (-(A (Complex.I • v.1) w)) =
      Complex.I • v.2 + R (-(A (Complex.I • v.1) w - Complex.I • A v.1 w))
    have hr (z : E) : R (Complex.I • z) = Complex.I • R z := ratio_linear e w hw z
    rw [smul_sub,map_neg,map_neg,map_neg,map_sub,hr,smul_neg]
    abel

theorem holomorphic_projection (f : D.HolomorphicFrames L) :
    MDifferentiable 𝓘(ℂ,X₀) 𝓘(ℂ,B)
      (show D.HolomorphicSource L f → S from D.proj) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  exact (D.holomorphicCover L f).holomorphic_base (D.smooth_proj.mdifferentiable (by simp))
    (fun x v => (inducedJ D.bundle (D.hLift L)).base x v)

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {k : ℕ} {j : G →ₗᵢ[ℂ] E} {D L}

local notation "A₀" => B × Subbundles.Projective537.Affine.Model k

namespace Preserves

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
private theorem inclusion_ratio_deriv
    (j : G →ₗᵢ[ℂ] E) (e : Ambient k ≃ₗᵢ[ℂ] G) (d : Ambient m ≃ₗᵢ[ℂ] E)
    (z : Subbundles.Projective537.Affine.Model k) (hz : index d (j (AffineLines.realize e z)) ≠ 0)
    (P : E →L[ℂ] E) (Q : G →L[ℂ] G) (hp : ∀ u, j (Q u) = P (j u)) :
    let w := AffineLines.realize e z
    let r := AffineLines.realize d (ratioInclusion j e d z)
    fderiv ℝ (ratioInclusion j e d) z
      (fderiv ℝ (ratioCoord e) w (-(Q w))) =
        fderiv ℝ (ratioCoord d) r (-(P r)) := by
  let w := AffineLines.realize e z
  let J := j.toContinuousLinearMap.restrictScalars ℝ
  let f := AffineLines.realize e
  let u := fderiv ℝ (ratioCoord e) w (-(Q w))
  have df := ((AffineLines.realize_smooth e).restrict_scalars ℝ).differentiable
    (by simp) z
  have dr : DifferentiableAt ℝ (ratioCoord d) ((J ∘ f) z) :=
    ((ratio_smooth _ _ hz).restrict_scalars ℝ).differentiableAt (by simp)
  have he : fderiv ℝ (ratioInclusion j e d) z u =
      fderiv ℝ (ratioCoord d) (j w) (j (e (direction u))) := by
    change fderiv ℝ (ratioCoord d ∘ (J ∘ f)) z u = _
    rw [fderiv_comp z dr (J.differentiableAt.comp z df),fderiv_comp z J.differentiableAt df,
      J.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ f z u = e (direction u) from AffineLines.realize_deriv e z u]
    rfl
  have hw : index e w = 1 := index_realize _ _
  obtain ⟨M,hM⟩ := ratio_deriv e w (hw ▸ one_ne_zero)
  refine he.trans (ratio_velocity d hz P _ ?_)
  refine ⟨M (-(Q w)),?_⟩
  change j (e (direction (fderiv ℝ (ratioCoord e) w (-(Q w))))) + P (j w) = _ • j w
  rw [hM,hw,inv_one,one_smul,map_add,map_neg,map_smul,hp]
  abel

variable (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)
local notation "H" => h.data hk

omit [T2Space S] [SecondCountableTopology S] in
theorem anti_restrict (f : D.AdaptedFrames j L) (s : S) (v : B) (w : G) :
    j ((H).antiMatrix (h.connection L) s v w) = D.antiMatrix L s v (j w) := by
  obtain ⟨g,_,ht⟩ := f s
  have hg := ht.self_of_nhds
  have hr := retraction j _ (gauge_preserves hg.2.1 hg.1 (ht.mono fun _ hy => hy.2.2) v w)
  rw [map_sub j.toContinuousLinearMap.adjoint, map_smul j.toContinuousLinearMap.adjoint] at hr
  exact hr

theorem inclusion_intertwines (f : D.AdaptedFrames j L) (x : (H).Space) (v : A₀) :
    realD A₀ X₀ (h.inclusion hk) x ((H).intrinsicJ (h.connection L) x v) =
      D.intrinsicJ L (h.inclusion hk x) (realD A₀ X₀ (h.inclusion hk) x v) := by
  let t := h.inclusion hk x
  let d := D.preferred t
  let e := (H).preferred x
  let s := (H).proj x
  let i := D.frames.indexAt s
  let z := (H).coordinate i e x
  let P := D.antiMatrix L s v.1
  let Q := (H).antiMatrix (h.connection L) s v.1
  obtain ⟨hz,hc⟩ := h.chart_inclusion hk x
  have he : D.coordinate i d t = ratioInclusion j e d z := hc.self_of_nhds.2
  have hr := inclusion_ratio_deriv j e d z hz P Q (h.anti_restrict hk f s v.1)
  have hf : (realD A₀ X₀ (h.inclusion hk) x v).1 = v.1 :=
    congrArg Prod.fst (h.inclusion_derivative hk x v)
  erw [(H).intrinsicJ_read (h.connection L) x v,D.intrinsicJ_read L,hf,map_add,h.inclusion_complex]
  apply congrArg (fun u : X₀ => Complex.I • realD A₀ X₀ (h.inclusion hk) x v + u)
  rw [h.inclusion_derivative hk x]
  refine Prod.ext rfl ?_
  change fderiv ℝ (ratioInclusion j e d) z
      (fderiv ℝ (ratioCoord e) (AffineLines.realize e z) (-(Q (AffineLines.realize e z)))) =
    fderiv ℝ (ratioCoord d) (AffineLines.realize d (D.coordinate i d t))
      (-(P (AffineLines.realize d (D.coordinate i d t))))
  rw [he]
  exact hr

omit [T2Space S] [SecondCountableTopology S] in
theorem connection_metric (hl : L.Metric) : (h.connection L).Metric := by
  intro i s hs v u w
  let J := j.toContinuousLinearMap
  let A := L.form i s v
  change ⟪J.adjoint (A (J u)),w⟫_ℂ + ⟪u,J.adjoint (A (J w))⟫_ℂ = 0
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact hl i s hs v (J u) (J w)

/-- Holomorphicity between the two reconstructed complex spaces. -/
theorem holomorphic_inclusion (f : D.AdaptedFrames j L) :
    MDifferentiable 𝓘(ℂ,A₀) 𝓘(ℂ,X₀)
      (show (H).HolomorphicSource (h.connection L) (f.subbundle h hk) →
        D.HolomorphicSource L f.ambient from h.inclusion hk) :=
  ((H).holomorphicCover (h.connection L) (f.subbundle h hk)).holomorphic
    (D.holomorphicCover L f.ambient) ((h.smooth_inclusion hk).mdifferentiable (by simp))
    (h.inclusion_intertwines hk f)

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
