import NonlinearBKNMorphism.Geometry.Subbundles.InclusionCurvature

/-!
# The split form of the projectivized subbundle

The metric used in the degree integral comes from the Fubini–Study
form of the subbundle, extended by zero on the horizontal spaces of
its own projected connection, plus the scaled base form.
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

local instance splitProjectiveBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance splitProjectiveRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance splitProjectiveT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance splitProjectiveSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

open Graphs.ComplexCoordinates
local notation "X₀" => B × Subbundles.Projective537.Affine.Model m
set_option maxHeartbeats 950000


variable (L : D.frames.Connection) (η : Subfibrations.TwoForm B S) (l : ℝ)

/-- The vertical component for the projectivized connection. -/
def projectiveProjection (x : D.Space) : X₀ →L[ℝ] X₀ :=
  (LinearMap.id - ((D.hLift L).lift x).comp
    (LinearMap.fst ℝ B (Subbundles.Projective537.Affine.Model m))).toContinuousLinearMap

omit [T2Space S] [SecondCountableTopology S] in
theorem projectiveProjection_eq (x : D.Space) (v : X₀) :
    D.projectiveProjection L x v = (verticalProjection (D.hLift L) x v).val := by
  change v - (show X₀ from (D.hLift L).lift x v.1) =
    v - (show X₀ from (D.hLift L).lift x (realD X₀ B D.proj x v))
  rw [D.base_deriv]

/-- The split form in the original smooth charts. -/
def splitProjective : Subfibrations.TwoForm X₀ D.Space :=
  (show Subfibrations.TwoForm X₀ D.Space from fun x =>
    (val (D.dualForm L) x).compContinuousLinearMap (D.projectiveProjection L x)) +
    l • pullTwo X₀ D.proj η

theorem splitProjective_eval (x : D.Space) (v w : X₀) :
    val (D.splitProjective L η l) x ![v,w] =
      val (D.dualForm L) x ![D.projectiveProjection L x v,D.projectiveProjection L x w] +
      l * val η (D.proj x) ![v.1,w.1] := by
  change (val (D.dualForm L) x).compContinuousLinearMap (D.projectiveProjection L x) ![v,w] +
    l * val (pullTwo X₀ D.proj η) x ![v,w] = _
  erw [eval_comp,val_pull,D.base_deriv,D.base_deriv]

theorem splitProjective_apply (x : D.Space) (v w : X₀) :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    val (D.splitProjective L η l) x ![v,w] =
      (D.fubiniStudy L).omegaRel.form x (verticalProjection (D.hLift L) x v)
        (verticalProjection (D.hLift L) x w) + l * val η (D.proj x) ![v.1,w.1] := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  rw [D.splitProjective_eval,D.projectiveProjection_eq,D.projectiveProjection_eq,
    D.fubiniStudy_apply L]

variable (f : D.HolomorphicFrames L)

/-- Transport of the vertical projector under the complex recharting. -/
theorem source_projection :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let C := D.holomorphicCover L f
    ∀ (x : D.HolomorphicSource L f) (v : X₀),
      C.realFrame (D.toOriginal C x) ((D.sourcePure L f).projection x v) =
        D.projectiveProjection L (D.toOriginal C x) (C.realFrame (D.toOriginal C x) v) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro C x v
  let y := D.toOriginal C x
  let b := (C.realFrame y v).1
  change C.realFrame y (v - D.sourceLift L f x b) =
    C.realFrame y v - (show X₀ from (D.hLift L).lift y b)
  rw [map_sub]
  exact congrArg (fun a : X₀ => C.realFrame y v - a) (D.sourceLift_eq L f x b)

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {k : ℕ} {j : G →ₗᵢ[ℂ] E}
    {D} (h : D.Preserves j) (hk : Module.finrank ℂ G = k+1)
local instance splitSubT2 : T2Space (ℙ ℂ G) := Subbundles.Projective537.projective_t2
local instance splitSubSC : SecondCountableTopology (ℙ ℂ G) := ProjectiveModel.secondCountable

namespace Preserves
local notation "H" => h.data hk
local notation "A₀" => B × Subbundles.Projective537.Affine.Model k
variable (L : D.frames.Connection) (hG : (h.data hk).HolomorphicFrames (h.connection L))

theorem subFamily_dual :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let C := (H).holomorphicCover (h.connection L) hG
    pullTwo A₀ (h.subFamily hk L hG).u (D.dualForm L) =
      pullTwo A₀ ((H).toOriginal C) ((H).dualForm (h.connection L)) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let C := (H).holomorphicCover (h.connection L) hG
  let p := (H).toOriginal C
  funext x
  apply two_ext (A := A₀)
  intro v w
  have he (v : A₀) : realD A₀ X₀ (h.subFamily hk L hG).u x v =
      realD A₀ X₀ (h.inclusion hk) (p x) (realD A₀ A₀ p x v) :=
    DFunLike.congr_fun (realD_comp x ((h.smooth_inclusion hk (p x)).mdifferentiableAt (by simp))
      (((H).original_smooth C ((H).holomorphicCover_smooth (h.connection L) hG) x).mdifferentiableAt
        (by simp))) v
  exact (val_pull (h.subFamily hk L hG).u (D.dualForm L) x v w).trans (by
    erw [he,he]
    exact (h.inclusion_dualForm hk L (p x) _ _).trans
      (val_pull p ((H).dualForm (h.connection L)) x v w).symm)

/-- The form in Corollary 5.38, transported from the actual projective
bundle of the subbundle and its projected connection. -/
theorem subPure_splitForm :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    let C := (H).holomorphicCover (h.connection L) hG
    (h.subPure hk L hG).splitForm (D.dualForm L) η l =
      pullTwo A₀ ((H).toOriginal C) ((H).splitProjective (h.connection L) η l) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  let := ProjectiveModel.charts (H).rank
  let := ProjectiveModel.manifold (H).rank
  let N := h.connection L
  let C := (H).holomorphicCover N hG
  let p := (H).toOriginal C
  let F := h.subFamily hk L hG
  let R := h.subPure hk L hG
  funext x
  apply two_ext (A := A₀)
  intro v w
  have hd := (H).original_deriv C ((H).holomorphicCover_smooth N hG) x
  have hu (a : A₀) : realD A₀ A₀ p x (R.projection x a) =
      (H).projectiveProjection N (p x) (realD A₀ A₀ p x a) := by
    rw [hd,hd]
    exact (H).source_projection N hG x a
  have hb (a : A₀) : F.π x a = (realD A₀ A₀ p x a).1 :=
    congrArg Prod.fst (hd a).symm
  refine (R.split_apply (Ω := D.dualForm L) η l x v w).trans ?_
  erw [h.subFamily_dual hk L hG,val_pull p,val_pull p,hu,hu,hb,hb]
  exact ((H).splitProjective_eval N η l (p x) _ _).symm

end Preserves
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
