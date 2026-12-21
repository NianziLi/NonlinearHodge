import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedLiftDescent
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalFrame

/-!
# Vertical tangents of a smooth principal bundle

The differential of the orbit map identifies the Lie algebra with the kernel
of the differential of the projection. This identification uses no connection.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

local instance baseReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _

/-- A local frame through a prescribed point of the total space. -/
theorem exists_frame_through (p : P) : ∃ i : Frame D (D.proj p), i.sec (D.proj p) = p := by
  let _ := principalLieGroup D
  obtain ⟨i⟩ := D.charts (D.proj p)
  let g := i.coord p
  have hm : ContMDiff C C ∞ (fun z : G.carrier => g⁻¹ * z) :=
    contMDiff_const.mul contMDiff_id
  refine ⟨⟨i.dom,i.open_dom,i.mem,fun s => D.right (i.sec s) g,fun q => g⁻¹ * i.coord q,
    (right_smooth D g).comp_contMDiffOn i.smooth_sec,
    (smooth_of_complex hm).comp_contMDiffOn i.smooth_coord,?_,?_,?_⟩,i.recover p i.mem⟩
  · intro t ht
    rw [D.over,i.over t ht]
  · intro t ht k
    rw [D.right_mul,i.coord_sec t ht,inv_mul_cancel_left]
  · intro q hq
    rw [D.right_mul,mul_inv_cancel_left,i.recover q hq]

def orbitD (p : P) : G.model →L[ℝ] E :=
  mfderiv K J (D.right p) (1 : G.carrier)

theorem verticalVelocity_eq (p : P) (a : G.model) :
    (show E from verticalVelocity D p a) = orbitD D p a := by
  have hc (x y : P) (h : x = y) (v : TangentSpace J x) :
      (show E from cast (congrArg (fun r : P => TangentSpace J r) h) v) = v := by
    subst y
    rfl
  exact hc _ _ (D.right_one p) _

/-- The vertical subspace of the actual tangent at p. -/
def verticalSpace (p : P) : Submodule ℝ E :=
  (mfderiv J B D.proj p : E →L[ℝ] S.model).ker

private theorem chartVelocity_zero (s : S.carrier) (i : Frame D s) (a : G.model) :
    (show E from chartVelocity D s i 0 a) = orbitD D (i.sec s) a := by
  have h : chartVelocity D s i 0 a = verticalVelocity D (i.sec s) a := by
    exact (congrArg (fun v : TangentSpace J (i.sec s) => v + verticalVelocity D (i.sec s) a)
      (mfderiv B J i.sec s).map_zero).trans (zero_add _)
  exact h.trans (verticalVelocity_eq D (i.sec s) a)

theorem orbit_mem (p : P) (a : G.model) : orbitD D p a ∈ verticalSpace D p := by
  obtain ⟨i,hi⟩ := exists_frame_through D p
  rw [← hi,← chartVelocity_zero]
  exact projection_velocity D _ i 0 a

def verticalMap (p : P) : G.model →ₗ[ℝ] verticalSpace D p :=
  (orbitD D p).toLinearMap.codRestrict _ (orbit_mem D p)

private theorem verticalMap_bijective_at (s : S.carrier) (i : Frame D s) :
    Function.Bijective (verticalMap D (i.sec s)) := by
  let _ := D.smoothTotal
  have he : (sectionChart D s i).MDifferentiable L J :=
    ⟨(smooth_parametrization D s i).mdifferentiableOn (by simp),
      (smooth_parameters D s i).mdifferentiableOn (by simp)⟩
  constructor
  · intro a b hab
    have h : orbitD D (i.sec s) a = orbitD D (i.sec s) b := congrArg Subtype.val hab
    rw [← chartVelocity_zero,← chartVelocity_zero,← sectionChart_velocity,
      ← sectionChart_velocity] at h
    exact congrArg Prod.snd (he.mfderiv_injective (sectionChart_mem D s i) h)
  · rintro ⟨u,hu⟩
    obtain ⟨⟨w,a⟩,h⟩ := he.mfderiv_surjective (sectionChart_mem D s i) u
    have hw : chartVelocity D s i w a = u :=
      (sectionChart_velocity D s i w a).symm.trans h
    have hw' : w = 0 := (projection_velocity D s i w a).symm.trans
      ((congrArg (mfderiv J B D.proj (i.sec s)) hw).trans hu)
    subst w
    exact ⟨a,Subtype.ext ((chartVelocity_zero D s i a).symm.trans hw)⟩

theorem verticalMap_bijective (p : P) : Function.Bijective (verticalMap D p) := by
  obtain ⟨i,hi⟩ := exists_frame_through D p
  rw [← hi]
  exact verticalMap_bijective_at D _ i

def verticalEquiv (p : P) : G.model ≃ₗ[ℝ] verticalSpace D p :=
  LinearEquiv.ofBijective (verticalMap D p) (verticalMap_bijective D p)

theorem verticalEquiv_apply (p : P) (a : G.model) :
    (verticalEquiv D p a).val = verticalVelocity D p a :=
  (verticalVelocity_eq D p a).symm

end NonlinearBKNMorphism.ClassicalBundles.Principal
