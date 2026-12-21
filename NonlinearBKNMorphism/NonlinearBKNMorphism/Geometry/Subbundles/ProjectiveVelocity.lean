import NonlinearBKNMorphism.Geometry.Subbundles.DualFrames
import NonlinearBKNMorphism.Examples.ProjectiveTangent

/-!
# Velocity of a projective line in a moving base chart

The base velocity can be chosen freely. In the vector frame fixed at the
center the curve of lines is the ray of the affine curve w + t Nw.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations
open Subbundles.Projective537

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance velocityBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance velocityRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
open Graphs.ComplexCoordinates
open private chart_identity from NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVertical

local notation "X₀" => B × Model m

set_option maxHeartbeats 900000

omit [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem frame_index (x : D.Space) : index (D.preferred x) (D.lineFrame x x) ≠ 0 := by
  have h := D.frame_ray (a := x) (x := x) (mem_chart_source X₀ x)
  rw [D.frame_reads (a := x) (x := x) (mem_chart_source X₀ x)] at h
  exact h

omit [FiniteDimensional ℂ B] [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem center_ratio (x : D.Space) :
    ratioCoord (D.preferred x) (D.lineFrame x x) = (chartAt X₀ x x).2 := by
  change _ = affineChart (D.preferred x) (D.product (D.frameIndex x) x).2
  rw [D.frame_reads (a := x) (x := x) (mem_chart_source X₀ x)]
  rfl

omit [T2Space S] [SecondCountableTopology S] in
/-- The tangent of the matrix action on lines, together with an arbitrary
tangent on the base, is realized by a differentiable curve. -/
theorem center_velocity (x : D.Space) (a : B) (N : E →L[ℂ] E) :
    LineVelocity (fun y => (D.product (D.frameIndex x) y).2) x N
      (a, fderiv ℝ (ratioCoord (D.preferred x)) (D.lineFrame x x) (N (D.lineFrame x x))) := by
  let e := D.preferred x
  let w := D.lineFrame x x
  let c := chartAt X₀ x
  let u := fun t : ℝ => w + t • N w
  let b := fun t : ℝ => (c x).1 + t • a
  let v := fun t : ℝ => (b t,ratioCoord e (u t))
  let p := c.symm ∘ v
  have h₀ : u 0 = w := by simp [u]
  have hv : v 0 = c x := Prod.ext (by simp [v,b]) (by
    change ratioCoord e (u 0) = _
    rw [h₀]
    exact D.center_ratio x)
  have hx := mem_chart_source X₀ x
  have hp : p 0 = x := by
    unfold p
    rw [Function.comp_apply,hv,c.left_inv hx]
  have du : HasDerivAt u (N w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (N w)).const_add w
  have db : HasDerivAt b a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add (c x).1
  have dr : DifferentiableAt ℝ (ratioCoord e) w :=
    ((ratio_smooth e w (D.frame_index x)).differentiableAt (by simp)).restrictScalars ℝ
  have dv : HasDerivAt v (a,fderiv ℝ (ratioCoord e) w (N w)) 0 :=
    db.prodMk ((h₀.symm ▸ dr.hasFDerivAt : HasFDerivAt (ratioCoord e)
      (fderiv ℝ (ratioCoord e) w) (u 0)).comp_hasDerivAt 0 du)
  have ht : v 0 ∈ c.target := hv.symm ▸ c.map_source hx
  have hm : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X₀) p 0 :=
    (((contMDiffOn_chart_symm (x := x) (I := 𝓘(ℝ,X₀)) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)).comp 0
      (mdifferentiableAt_iff_differentiableAt.mpr dv.differentiableAt)
  refine ⟨w,D.frame_nonzero x x,p,hp,hm,?_,?_⟩
  · have e₁ : c ∘ p =ᶠ[𝓝 (0 : ℝ)] v := by
      filter_upwards [dv.continuousAt.eventually (c.open_target.eventually_mem ht)] with t ht'
      exact c.right_inv ht'
    have dc : MDifferentiableAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) c (p 0) := by
      rw [hp]
      exact (mdifferentiable_chart x).mdifferentiableAt hx
    have hd := realD_congr (D := ℝ) (A := X₀) e₁
    rw [realD_comp 0 dc hm,realD_model] at hd
    have he := DFunLike.congr_fun hd 1
    rw [ContinuousLinearMap.comp_apply,hp] at he
    change realD X₀ X₀ (chartAt X₀ x) x _ = _ at he
    rw [chart_identity] at he
    exact he.trans (dv.differentiableAt.hasFDerivAt.hasDerivAt.unique dv)
  · have hne : index e (u 0) ≠ 0 := by rw [h₀]; exact D.frame_index x
    filter_upwards [dv.continuousAt.eventually (c.open_target.eventually_mem ht),
      ((index_smooth e).continuous.continuousAt.comp du.continuousAt).eventually_ne hne] with t ht' hu
    have h : u t ≠ 0 := fun he => hu (by simp [he,index])
    refine ⟨h,?_⟩
    have hv' : p t ∈ c.source := c.map_target ht'
    apply (affineChart e).injOn (D.frame_ray (a := x) hv') ((chart_source e (u t) h).mpr hu)
    exact congrArg Prod.snd (c.right_inv ht')

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
