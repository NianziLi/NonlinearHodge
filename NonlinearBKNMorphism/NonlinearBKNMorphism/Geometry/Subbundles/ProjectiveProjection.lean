import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveSource

/-!
# Smooth projection in the complex presentation

Conjugating the original vertical projector by the two tangent maps
gives the vertical projector in the holomorphic atlas. This identifies
its horizontal distribution without a partition of unity.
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

local instance transportBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance transportRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance transportT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance transportSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable



open Graphs.ComplexCoordinates
local notation "X₀" => B × Subbundles.Projective537.Affine.Model m
set_option maxHeartbeats 750000


variable {J : D.Space → (B × Subbundles.Projective537.Affine.Model m) →ₗ[ℝ]
    (B × Subbundles.Projective537.Affine.Model m)}
    (C : Cover J (B × Subbundles.Projective537.Affine.Model m)) (hc : C.Smooth)

local notation "W₀" => Subbundles.Projective537.Affine.Model m
local notation "D₀" => 𝓘(ℝ,X₀)

include hc

omit [T2Space S] [SecondCountableTopology S] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] in
theorem intoSource_smooth : ContMDiff D₀ D₀ ∞ (D.toOriginal C).symm := by
  intro x
  apply contMDiffAt_iff_target.mpr
  exact ⟨continuousAt_id,(hc x).contMDiffAt ((C.atPoint x).e.open_source.mem_nhds (C.mem x))⟩

omit [T2Space S] [SecondCountableTopology S] in
theorem intoSource_deriv (x : D.Space) (v : X₀) :
    realD X₀ X₀ (D.toOriginal C).symm x v = (C.realFrame x).symm v := by
  let u := (D.toOriginal C).symm x
  have e := realD_comp x ((D.original_smooth C hc u).mdifferentiableAt (by simp))
    ((D.intoSource_smooth C hc x).mdifferentiableAt (by simp))
  have h := DFunLike.congr_fun e v
  change realD X₀ X₀ id x v =
    realD X₀ X₀ (D.toOriginal C) u (realD X₀ X₀ (D.toOriginal C).symm x v) at h
  rw [realD_id, ContinuousLinearMap.id_apply,D.original_deriv C hc] at h
  exact (C.realFrame x).injective (h.symm.trans ((C.realFrame x).apply_symm_apply v).symm)

omit [T2Space S] [SecondCountableTopology S] in
theorem project_smooth (R : RealConnection B W₀ D.proj) :
    ContMDiff (𝓘(ℝ,X₀).prod 𝓘(ℝ,X₀)) (𝓘(ℝ,X₀).prod 𝓘(ℝ,X₀)) ∞ (fun q : TangentBundle D₀ (D.Source C) =>
      let y := D.toOriginal C q.1
      let v := (C.realFrame y) (show X₀ from q.2)
      (⟨q.1, (show X₀ from q.2) - (C.realFrame y).symm (R.lift y v.1)⟩ :
        TangentBundle D₀ (D.Source C))) := by
  let : IsManifold D₀ ∞ (D.Source C) := Graphs.realBaseSmooth X₀ _
  have he := ((D.intoSource_smooth C hc).contMDiff_tangentMap (m := ∞) (by simp)).comp
    (R.smooth.comp ((D.original_smooth C hc).contMDiff_tangentMap (m := ∞) (by simp)))
  apply he.congr
  intro q
  let x := D.toOriginal C q.1
  let u : X₀ := q.2
  let v := C.realFrame x u
  have h : realD X₀ X₀ (D.toOriginal C) q.1 u = v := D.original_deriv C hc _ _
  have hv : realD X₀ X₀ (D.toOriginal C).symm x
        (realD X₀ X₀ (D.toOriginal C) q.1 u -
          (show X₀ from R.lift x
            (realD X₀ B D.proj x (realD X₀ X₀ (D.toOriginal C) q.1 u)))) =
      u - (C.realFrame x).symm (R.lift x v.1) := by
    rw [h,D.base_deriv,D.intoSource_deriv C hc,map_sub]
    exact congrArg (fun t => t - (C.realFrame x).symm (R.lift x v.1))
      ((C.realFrame x).symm_apply_apply u)
  exact congrArg (fun t : X₀ => (⟨q.1,t⟩ : TangentBundle D₀ (D.Source C))) hv.symm

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
