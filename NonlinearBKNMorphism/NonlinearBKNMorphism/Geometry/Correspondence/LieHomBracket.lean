import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi

/-!
# Conjugation and the derivative of a Lie group homomorphism

Differentiate the identity for group conjugation twice. This identifies
the bracket of the conjugate compact subalgebra with the bracket on
the image of the subgroup derivative.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Global Filter NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff Topology

variable {G H E Z : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [ChartedSpace Z H] [LieGroup 𝓘(ℝ,Z) ∞ H]

local notation "JE" => 𝓘(ℝ,E)
local notation "JZ" => 𝓘(ℝ,Z)

def conjugate (g : G) : G →* G := (MulAut.conj g).toMonoidHom

theorem conjugate_smooth (g : G) : ContMDiff JE JE ∞ (conjugate g) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

theorem map_adjoint (f : H →* G) (hf : ContMDiff JZ JE ∞ f) (h : H) (a : Z) :
    D Z E f 1 (adjoint Z h a) = adjoint E (f h) (D Z E f 1 a) := by
  have h₁ := mfderiv_comp 1 (f := conjugate h) (g := f)
    (hf.mdifferentiable (by simp) _) ((conjugate_smooth (E := Z) h).mdifferentiable (by simp) _)
  have h₂ := mfderiv_comp 1 (f := f) (g := conjugate (f h))
    ((conjugate_smooth (E := E) (f h)).mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  have he : f ∘ conjugate h = conjugate (f h) ∘ f := by
    funext x
    change f (h * x * h⁻¹) = f h * f x * (f h)⁻¹
    rw [map_mul,map_mul,map_inv]
  rw [he] at h₁
  have e : D Z E f (conjugate h 1) (adjoint Z h a) =
      D E E (conjugate (f h)) (f 1) (D Z E f 1 a) :=
    DFunLike.congr_fun (h₁.symm.trans h₂) a
  rw [map_one,map_one] at e
  exact e

theorem map_commutator (f : H →* G) (hf : ContMDiff JZ JE ∞ f) (a b : Z) :
    D Z E f 1 (commutator H a b) = commutator G (D Z E f 1 a) (D Z E f 1 b) := by
  let A := D Z E f 1
  let j : H → Z := fun h => adjoint Z h b
  let k : G → E := fun g => adjoint E g (A b)
  have he : A ∘ j = k ∘ f := funext fun h => map_adjoint f hf h b
  have h₁ := mfderiv_comp 1 (f := j) (g := A) (A.differentiable.mdifferentiable _)
    ((smooth_adjoint_apply (K := H) b).mdifferentiable (by simp) 1)
  have h₂ := mfderiv_comp 1 (f := f) (g := k)
    ((smooth_adjoint_apply (K := G) (A b)).mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  rw [he,mfderiv_eq_fderiv,A.hasFDerivAt.fderiv] at h₁
  have e : A (commutator H a b) = D E E k (f 1) (A a) :=
    DFunLike.congr_fun (h₁.symm.trans h₂) a
  rw [map_one] at e
  exact e

theorem map_range_closed (f : H →* G) (hf : ContMDiff JZ JE ∞ f) :
    ∀ a ∈ LinearMap.range (D Z E f 1).toLinearMap,
      ∀ b ∈ LinearMap.range (D Z E f 1).toLinearMap,
        commutator G a b ∈ LinearMap.range (D Z E f 1).toLinearMap := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨_,map_commutator f hf a b⟩

theorem adjoint_inverse (g : G) (v : E) :
    adjoint E g⁻¹ (adjoint E g v) = v := by
  have he : (conjugate g⁻¹) ∘ (conjugate g) = id := by
    funext u
    change g⁻¹ * (g * u * g⁻¹) * (g⁻¹)⁻¹ = u
    simp [mul_assoc]
  have hd := mfderiv_comp 1 (f := conjugate g) (g := conjugate g⁻¹)
    ((conjugate_smooth (E := E) g⁻¹).mdifferentiable (by simp) _)
    ((conjugate_smooth (E := E) g).mdifferentiable (by simp) _)
  rw [he,mfderiv_id] at hd
  have h : D E E (conjugate g⁻¹) (conjugate g 1) (adjoint E g v) = v :=
    DFunLike.congr_fun hd.symm v
  rw [map_one] at h
  exact h

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [LieGroup 𝓘(ℂ,E) ∞ G]

def complexAdjoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [LieGroup 𝓘(ℂ,E) ∞ G] (g : G) : E →ₗ[ℂ] E where
  toFun := adjoint E g
  map_add' := map_add _
  map_smul' c v := by
    have hc : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (conjugate g) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have he : adjoint E g (Complex.I • v) = Complex.I • adjoint E g v :=
      (Graphs.Suspension.complex_iff (1 : G)
        ((conjugate_smooth (E := E) g).mdifferentiable (by simp) _)).mp
          (hc.mdifferentiable (by simp) _) v
    rw [RingHom.id_apply,complex_smul_split c v,complex_smul_split c (adjoint E g v),map_add,map_smul,map_smul,he]

theorem complexAdjoint_bijective (g : G) : Function.Bijective (complexAdjoint E g) := by
  have hi : Function.LeftInverse (complexAdjoint E g⁻¹) (complexAdjoint E g) :=
    adjoint_inverse g
  have hs : Function.RightInverse (complexAdjoint E g⁻¹) (complexAdjoint E g) := by
    intro v
    change adjoint E g (adjoint E g⁻¹ v) = v
    simpa using (adjoint_inverse g⁻¹ v)
  exact ⟨hi.injective,hs.surjective⟩

omit [LieGroup JZ ∞ H] in
theorem conjugate_range (f : H →* G) (hf : ContMDiff JZ JE ∞ f) (g : G) :
    LinearMap.range (D Z E ((conjugate g).comp f) 1).toLinearMap =
      (LinearMap.range (D Z E f 1).toLinearMap).map ((complexAdjoint E g).restrictScalars ℝ) := by
  have hd := mfderiv_comp (1 : H) (f := f) (g := conjugate g)
    ((conjugate_smooth (E := E) g).mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
  have he (v : Z) : D Z E ((conjugate g).comp f) 1 v =
      complexAdjoint E g (D Z E f 1 v) := by
    have e : D Z E ((conjugate g).comp f) 1 v =
        D E E (conjugate g) (f 1) (D Z E f 1 v) := DFunLike.congr_fun hd v
    rw [map_one] at e
    exact e
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨v,rfl⟩,(he v).symm⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,he v⟩

end NonlinearBKNMorphism.Coupling.Associated
