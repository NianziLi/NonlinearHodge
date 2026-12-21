import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVelocity
import NonlinearBKNMorphism.Geometry.ClassicalBundles.VectorHiggs
import NonlinearBKNMorphism.Geometry.Correspondence.HiggsTensorLift

/-!
# Change of coordinates for the infinitesimal projective action

Differentiate the same curve of lines in two vector bundle frames.
The matrices need only intertwine at the single base point being tested.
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

local instance actionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance actionRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
open Graphs.ComplexCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles
open private chart_identity from NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVertical

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "IX" => 𝓘(ℝ,X₀)
set_option maxHeartbeats 1200000

def actionValue (x y : D.Space) (M : E →L[ℂ] E) : W₀ :=
  fderiv ℝ (ratioCoord (D.preferred x)) (D.lineFrame x y) (M (D.lineFrame x y))

section
omit [T2Space S] [SecondCountableTopology S]

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
theorem frame_index_at {x y : D.Space} (hy : y ∈ D.inFrame x) :
    index (D.preferred x) (D.lineFrame x y) ≠ 0 := by
  have h := D.frame_ray hy
  rw [D.frame_reads hy] at h
  exact h

private def path (x y : D.Space) (M : E →L[ℂ] E) (t : ℝ) : X₀ :=
  ((chartAt X₀ x y).1,ratioCoord (D.preferred x) (D.lineFrame x y + t • M (D.lineFrame x y)))

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem path_deriv {x y : D.Space} (hy : y ∈ D.inFrame x) (M : E →L[ℂ] E) :
    HasDerivAt (D.path x y M) (0,D.actionValue x y M) 0 := by
  let w := D.lineFrame x y
  let u := fun t : ℝ => w + t • M w
  have h₀ : u 0 = w := by simp [u]
  have du : HasDerivAt u (M w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (M w)).const_add w
  have dr : DifferentiableAt ℝ (ratioCoord (D.preferred x)) w :=
    ((ratio_smooth _ w (D.frame_index_at hy)).differentiableAt (by simp)).restrictScalars ℝ
  exact (hasDerivAt_const 0 _).prodMk
    ((h₀.symm ▸ dr.hasFDerivAt : HasFDerivAt (ratioCoord (D.preferred x))
      (fderiv ℝ (ratioCoord (D.preferred x)) w) (u 0)).comp_hasDerivAt 0 du)

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem path_change {x y : D.Space} (hy : y ∈ D.inFrame x) (M N : E →L[ℂ] E)
    (h : N.comp (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)) =
      (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)).comp M) :
    (chartAt X₀ x ∘ (chartAt X₀ y).symm) ∘ D.path y y M =ᶠ[𝓝 (0 : ℝ)] D.path x y N := by
  let e := D.preferred y
  let f := D.preferred x
  let w := D.lineFrame y y
  let v := D.lineFrame x y
  let u := fun t : ℝ => w + t • M w
  let z := fun t : ℝ => v + t • N v
  let g := D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)
  let l := D.scale y x y
  have hu : Continuous u := by unfold u; fun_prop
  have hz : Continuous z := by unfold z; fun_prop
  have hn : index e (u 0) ≠ 0 := by simpa [u,w,e] using D.frame_index y
  have hm : z 0 ≠ 0 := by simpa [z,v] using D.frame_nonzero x y
  have hi : y ∈ D.inFrame y := mem_chart_source _ _
  have hg : g w = l • v := D.translate_eq_smul hi hy
  filter_upwards [((index_smooth e).continuous.comp hu).continuousAt.eventually_ne hn,
    hz.continuousAt.eventually_ne hm] with t ht hk
  have ht₀ : u t ≠ 0 := fun ht' => ht (by simp [ht',index])
  have h₁ : (affineChart e).symm (ratioCoord e (u t)) = Projectivization.mk ℂ (u t) ht₀ :=
    (affineChart e).left_inv ((chart_source e _ ht₀).mpr ht)
  have h₂ : g (u t) = l • z t := by
    have hh : g (M w) = N (g w) := DFunLike.congr_fun h.symm w
    unfold u z
    rw [map_add,g.map_smul_of_tower,hh,hg,map_smul,smul_add,smul_comm l t]
  have h₃ : (chartAt B (D.proj y)).symm ((chartAt X₀ y y).1) = D.proj y :=
    (chartAt B (D.proj y)).left_inv (mem_chart_source _ _)
  change chartAt X₀ x ((D.product (D.frameIndex y)).symm
    ((chartAt B (D.proj y)).symm ((chartAt X₀ y y).1),
      (affineChart e).symm (ratioCoord e (u t)))) = _
  rw [h₁,h₃]
  have hc := D.change (q := (D.proj y,Projectivization.mk ℂ (u t) ht₀))
    (D.frame_mem hi) (D.frame_mem hy)
  obtain ⟨hgu,he⟩ := D.unitary.lineChange_mk (D.frame_mem hi) (D.frame_mem hy) (u t) ht₀
  have hr : Projectivization.mk ℂ (g (u t)) hgu = Projectivization.mk ℂ (z t) hk :=
    (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨l,h₂.symm⟩
  apply Prod.ext
  · rfl
  · change affineChart f (D.product (D.frameIndex x) ((D.product (D.frameIndex y)).symm
      (D.proj y,Projectivization.mk ℂ (u t) ht₀))).2 = ratioCoord f (z t)
    rw [hc]
    exact congrArg (affineChart f) (he.trans hr)

/-- The chart formula for the infinitesimal action is independent of the
unitary frame once the matrix is conjugated by its transition matrix. -/
theorem action_change {x y : D.Space} (hy : y ∈ D.inFrame x) (M N : E →L[ℂ] E)
    (h : N.comp (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)) =
      (D.frames.coordChange (D.frameIndex y) (D.frameIndex x) (D.proj y)).comp M) :
    chartD B W₀ x y (0,D.actionValue y y M) = (0,D.actionValue x y N) := by
  let c := chartAt X₀ y
  let d := chartAt X₀ x
  have hc : y ∈ c.source := mem_chart_source _ _
  have e : D.path y y M 0 = c y := by
    exact Prod.ext rfl (by simpa only [path,zero_smul,add_zero] using D.center_ratio y)
  have hd : MDifferentiableAt IX IX d y := (mdifferentiable_chart x).mdifferentiableAt hy
  have hi : MDifferentiableAt IX IX c.symm (c y) :=
    ((contMDiffOn_chart_symm (x := y) (I := IX) (n := ∞)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hc))).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt IX IX d (c.symm (c y)) := by rw [c.left_inv hc];exact hd
  have hl : DifferentiableAt ℝ (d ∘ c.symm) (c y) :=
    mdifferentiableAt_iff_differentiableAt.mp (hd'.comp _ hi)
  have he := D.path_change hy M N h
  have dh : HasFDerivAt (d ∘ c.symm) (fderiv ℝ (d ∘ c.symm) (c y)) (D.path y y M 0) :=
    e.symm ▸ hl.hasFDerivAt
  have k := (dh.comp_hasDerivAt 0 (D.path_deriv hc M)).unique
    ((D.path_deriv hy N).congr_of_eventuallyEq he)
  rw [← realD_model,realD_comp _ hd' hi,ContinuousLinearMap.comp_apply,c.left_inv hc] at k
  have h₀ := realD_left_inv c hc ((mdifferentiable_chart y).mdifferentiableAt hc) hi
    (0,D.actionValue y y M)
  rw [chart_identity] at h₀
  rw [h₀] at k
  exact k

end
end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
