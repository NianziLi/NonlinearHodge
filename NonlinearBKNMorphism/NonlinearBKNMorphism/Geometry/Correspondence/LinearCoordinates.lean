import NonlinearBKNMorphism.Geometry.FlatBundles.ClosedFiberEquivarianceLocus

/-!
# Linear images of projective local coordinates

A linear map preserves polynomial lifts on the same principal opens.
The scale factor absorbs the change of homogeneous representatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open ComplexFiberBundle.Geometry.FlatBundles.Equivariance

theorem linear_coordinates {A K I J : Type} [Fintype I]
    {a : A → K → ℂ} {r : A → I → ℂ} {s : A → J → ℂ}
    (h : LocalCoordinates a r) (e : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (he : ∀ x, ∃ t : ℂ, t ≠ 0 ∧ e (r x) = t • s x) : LocalCoordinates a s := by
  intro x
  obtain ⟨d,p,hd,hx,hp,hq⟩ := h x
  refine ⟨d,e ∘ p,hd,hx,?_,?_⟩
  · intro j
    let b := Pi.basisFun ℂ I
    have hsum : (fun z => (e ∘ p) z j) = fun z => ∑ i, p z i * e (b i) j := by
      funext z
      change e (p z) j = _
      conv_lhs => rw [← b.sum_repr (p z)]
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rfl
    rw [hsum]
    exact poly_sum (fun i z => p z i * e (b i) j)
      (fun i => (hp i).mul (poly_const a _))
  · intro z hz
    obtain ⟨u,hu,hp'⟩ := hq z hz
    obtain ⟨t,ht,he'⟩ := he z
    exact ⟨u * t,mul_ne_zero hu ht,by rw [Function.comp_apply,hp',map_smul,he',smul_smul]⟩

end NonlinearBKNMorphism.ProjectiveMonodromy

