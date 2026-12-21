import NonlinearBKNMorphism.Geometry.Subbundles.ProjectivePresentation
import NonlinearBKNMorphism.Geometry.Subbundles.FubiniStudy

/-!
# Curvature of the hyperplane bundle on a subbundle

The pullback of the ambient curvature equals the curvature for the
orthogonally projected connection. This holds on all real tangent vectors
without any parallelism hypothesis.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles Subbundles.Projective537 Subbundles.Projective537.Affine
open Subfibrations
open Graphs Graphs.SmoothMorphism Transgression
open Subfibrations.ImmersedFamily.Projective
open Graphs.Hamiltonian.GeometricData
open Bochner MetricTensor MeasureTheory Coupling Coupling.Global Graphs.Hamiltonian
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance restrictionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance restrictionRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance restrictionT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance restrictionSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

open Graphs.ComplexCoordinates
local notation "X₀" => B × Subbundles.Projective537.Affine.Model m
set_option maxHeartbeats 950000


open private NonlinearBKNMorphism.Subfibrations.ImmersedFamily.Projective.AffineLines.eval_eq
  from NonlinearBKNMorphism.Geometry.Subbundles.AffineCurvature

/-- Compute the dual curvature in a preferred affine frame. -/
theorem dual_preferred (L : D.frames.Connection) (x : D.Space) (u v : X₀) :
    let e := D.preferred x
    let s := D.proj x
    let z := D.coordinate (D.frames.indexAt s) e x
    val (D.dualForm L) x ![u,v] =
      Subbundles.chernForm ((-1 : ℝ) • coefficient (L.gaugeAt s)) (0,e (representative z))
        (u.1,e (direction u.2)) (v.1,e (direction v.2)) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  have hx : x ∈ D.inFrame x := mem_chart_source _ _
  have he := D.affine.eval_eq L.gaugeAt x (D.lineFrame x) (D.frame_smooth hx)
    (((chartAt X₀ x).open_source.eventually_mem hx).mono
      fun y hy => ⟨D.frame_nonzero x y,D.frame_reads hy⟩) (L.diff _) u v
  have h (w : X₀) : realD X₀ E (D.lineFrame x) x w = D.preferred x (direction w.2) := by
    rw [D.lineFrame_deriv hx]
    exact congrArg (fun t => D.preferred x (direction t)) (D.coord_preferred x w)
  erw [D.base_deriv,D.base_deriv,h,h] at he
  exact he

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {D} (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)

namespace Preserves
local notation "H" => h.data hk
local notation "A₀" => B × Subbundles.Projective537.Affine.Model k

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ G] in
theorem ratioInclusion_deriv (j : G →ₗᵢ[ℂ] E) (e : Ambient k ≃ₗᵢ[ℂ] G)
    (d : Ambient m ≃ₗᵢ[ℂ] E) {z : Model k} (hz : index d (j (AffineLines.realize e z)) ≠ 0)
    (v : Model k) :
    fderiv ℝ (ratioInclusion j e d) z v =
      fderiv ℝ (ratioCoord d) (j (AffineLines.realize e z)) (j (e (direction v))) := by
  let J := j.toContinuousLinearMap.restrictScalars ℝ
  let r := AffineLines.realize e
  have hr : DifferentiableAt ℝ r z :=
    ((AffineLines.realize_smooth e).restrict_scalars ℝ).contDiffAt.differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (ratioCoord d) ((J ∘ r) z) :=
    ((ratio_smooth d _ hz).restrict_scalars ℝ).differentiableAt (by simp)
  change fderiv ℝ (ratioCoord d ∘ (J ∘ r)) z v = _
  rw [fderiv_comp _ hd (J.differentiableAt.comp z hr),
    fderiv_comp _ J.differentiableAt hr,J.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,AffineLines.realize_deriv]
  rfl

/-- Restriction of the Chern form of O(1) to the projectivized subbundle. -/
theorem inclusion_dualForm (L : D.frames.Connection) (x : (H).Space) (u v : A₀) :
    val (D.dualForm L) (h.inclusion hk x)
      ![realD A₀ X₀ (h.inclusion hk) x u,realD A₀ X₀ (h.inclusion hk) x v] =
        val ((H).dualForm (h.connection L)) x ![u,v] := by
  let t := h.inclusion hk x
  let e := (H).preferred x
  let d := D.preferred t
  let s := (H).proj x
  let i := D.frames.indexAt s
  let z := (H).coordinate i e x
  let r := AffineLines.realize e z
  have hr : r ≠ 0 := frame_ne_zero e z
  have hw : j r ≠ 0 := (map_ne_zero_iff j j.injective).mpr hr
  have hz : index d (j r) ≠ 0 := (h.chart_inclusion hk x).1
  have he : D.coordinate i d t = ratioCoord d (j r) := (h.chart_inclusion hk x).2.self_of_nhds.2
  have hi (w : A₀) : realD A₀ X₀ (h.inclusion hk) x w =
      (w.1,fderiv ℝ (ratioCoord d) (j r) (j (e (direction w.2)))) :=
    (h.inclusion_derivative hk x w).trans (Prod.ext rfl (ratioInclusion_deriv j e d hz w.2))
  erw [D.dual_preferred,(H).dual_preferred (h.connection L) x u v,hi,hi]
  change Subbundles.chernForm ((-1 : ℝ) • coefficient (L.gaugeAt s))
    (0,d (representative (D.coordinate i d t)))
    (u.1,d (direction (fderiv ℝ (ratioCoord d) (j r) (j (e (direction u.2))))))
    (v.1,d (direction (fderiv ℝ (ratioCoord d) (j r) (j (e (direction v.2)))))) = _
  rw [he,ratio_curvature d _ (L.diff s) _ hz hw]
  exact inclusion_pullback _ j (L.diff s) hr (u.1,e (direction u.2)) (v.1,e (direction v.2))

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
