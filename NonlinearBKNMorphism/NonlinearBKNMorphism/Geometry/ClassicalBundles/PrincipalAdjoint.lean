import NonlinearBKNMorphism.Geometry.ClassicalBundles.PrincipalVertical
import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow
import NonlinearBKNMorphism.Geometry.Correspondence.AdjointGauge

/-!
# Complex vertical tangent spaces and equivariance

Transporting scalar multiplication by the orbit differential gives the
vertical space its complex structure. Right translation acts on fundamental
fields by the adjoint of the inverse group element.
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

open ComplexFiberBundle.Geometry.HarmonicMetrics
open NzLean.Algebra.RealFormDifferentialExtension
open NonlinearBKNMorphism.Dolbeault

instance verticalComplex (p : P) : Module ℂ (verticalSpace D p) :=
  let e := verticalEquiv D p
  let _ : SMul ℂ (verticalSpace D p) := ⟨fun z v => e (z • e.symm v)⟩
  Function.Injective.module ℂ e.symm.toAddEquiv.toAddMonoidHom e.symm.injective
    (fun z v => e.symm_apply_apply (z • e.symm v))

def fundamentalEquiv (p : P) : G.model ≃ₗ[ℂ] verticalSpace D p where
  toFun := verticalEquiv D p
  invFun := (verticalEquiv D p).symm
  left_inv := (verticalEquiv D p).left_inv
  right_inv := (verticalEquiv D p).right_inv
  map_add' := (verticalEquiv D p).map_add
  map_smul' := by
    intro z a
    change verticalEquiv D p (z • a) =
      verticalEquiv D p (z • (verticalEquiv D p).symm (verticalEquiv D p a))
    rw [LinearEquiv.symm_apply_apply]

theorem fundamentalEquiv_apply (p : P) (a : G.model) :
    (fundamentalEquiv D p a).val = verticalVelocity D p a :=
  verticalEquiv_apply D p a

theorem omega_vertical (Ω : PrincipalConnection D) (p : P) (v : verticalSpace D p) :
    Ω.omega p v.val = (fundamentalEquiv D p).symm v := by
  obtain ⟨a,rfl⟩ := (fundamentalEquiv D p).surjective v
  rw [LinearEquiv.symm_apply_apply,fundamentalEquiv_apply,Ω.reproduces]

include D in
private theorem conjugation_smooth (g : G.carrier) :
    ContMDiff C C ∞ (fun k : G.carrier => g⁻¹ * k * g) := by
  let _ := principalLieGroup D
  exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const

include D in
set_option maxHeartbeats 600000 in
theorem mfderiv_conjugation (g : G.carrier) (a : G.model) :
    mfderiv K K (fun k : G.carrier => g⁻¹ * k * g) 1 a = localAd G g⁻¹ a := by
  let f := fun k : G.carrier => g⁻¹ * k * g
  have hc : MDifferentiableAt C C f 1 :=
    (conjugation_smooth D g).mdifferentiable (by simp) _
  have hr : MDifferentiableAt K K f 1 :=
    (smooth_of_complex (conjugation_smooth D g)).mdifferentiable (by simp) _
  refine (real_mfderiv_complex hc hr a).trans ?_
  unfold mfderiv
  rw [ite_eq_left hc]
  change fderivWithin ℂ (chartAt G.model (f 1) ∘ f ∘ (chartAt G.model 1).symm)
    (Set.range (id : G.model → G.model)) (chartAt G.model 1 1) a = _
  have h : f 1 = 1 := by simp [f]
  have h' : conjugateBy g⁻¹ = f := by funext k; simp [conjugateBy,f]
  rw [Set.range_id,fderivWithin_univ,h,localAd,h']
  rfl

/-- Equivariance before quotienting the vertical tangent space. -/
theorem right_fundamental (p : P) (g : G.carrier) (a : G.model) :
    mfderiv J J (fun z => D.right z g) p (fundamentalEquiv D p a).val =
      (fundamentalEquiv D (D.right p g) (localAd G g⁻¹ a)).val := by
  let right := fun q : P => D.right q g
  let f := fun k : G.carrier => g⁻¹ * k * g
  have hr (q : P) : MDifferentiable K J (D.right q) :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  have hf : MDifferentiableAt K K f 1 :=
    (smooth_of_complex (conjugation_smooth D g)).mdifferentiable (by simp) _
  have h : right ∘ D.right p = D.right (D.right p g) ∘ f := by
    funext k
    simp only [right,f,Function.comp_apply,D.right_mul,← mul_assoc,mul_inv_cancel,one_mul]
  have h₁ := DFunLike.congr_fun (mfderiv_comp (1 : G.carrier)
    ((right_smooth D g).mdifferentiable (by simp) (D.right p 1)) (hr p 1)) a
  have h₂ := DFunLike.congr_fun (mfderiv_comp (1 : G.carrier)
    (hr (D.right p g) (f 1)) hf) a
  change (mfderiv K J (right ∘ D.right p) 1 : G.model →L[ℝ] E) a =
    (mfderiv J J right (D.right p 1) : E →L[ℝ] E) (orbitD D p a) at h₁
  change (mfderiv K J (D.right (D.right p g) ∘ f) 1 : G.model →L[ℝ] E) a =
    (mfderiv K J (D.right (D.right p g)) (f 1) : G.model →L[ℝ] E)
      (mfderiv K K f 1 a) at h₂
  have hf₁ : f 1 = 1 := by simp [f]
  have hfa : mfderiv K K f 1 a = localAd G g⁻¹ a := mfderiv_conjugation D g a
  rw [h,D.right_one] at h₁
  rw [hf₁] at h₂
  exact h₁.symm.trans (h₂.trans (congrArg (orbitD D (D.right p g)) hfa))

end NonlinearBKNMorphism.ClassicalBundles.Principal
