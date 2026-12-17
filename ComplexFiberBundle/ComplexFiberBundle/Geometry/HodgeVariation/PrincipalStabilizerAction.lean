import ComplexFiberBundle.Geometry.HodgeVariation.AdjointSemiharmonic
import ComplexFiberBundle.Geometry.HodgeVariation.SliceNoReflection
noncomputable section

open Complex LieAlgebra Set Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}
  {A : ι → ℂ → Module.End ℂ L}


open SignedFiber LinearizedHodge
variable [T2Space X] [CompactSpace X] (M : HitchinConnection P D)


include M in
/-- Equality of classes and equality of the actual Beltrami components
determine a semiharmonic triple. -/
theorem normalized_unique (u v : semiharmonicTriples P)
    (hc : jointClass P u = jointClass P v)
    (hb : u.val.1 = v.val.1) : u = v := by
  have hz : (u-v).val.1 = 0 := sub_eq_zero.mpr hb
  have ht : tangentClass M (u-v) = (intoKernel M 0).val := by
    rw [map_zero]
    apply sliceCoordinates_injective
    rw [sliceCoordinates_class,map_sub (jointClass P),hc,sub_self]
    exact (map_zero (sliceCoordinates M)).symm
  have he := vertical_coordinates M 0 (u-v) ht hz
  exact sub_eq_zero.mp (Subtype.ext (Prod.ext hz
    (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he)))))

namespace AdjointFamily

variable {Γ U : Type*} [Group Γ] [AddCommGroup U] [Module ℂ U]
  {F : Γ → ι → ℂ → Module.End ℂ L} (H : AdjointFamily P F)
  (e : U ≃ₗ[ℂ] SemiharmonicTangent M) (β : U →ₗ[ℂ] semiharmonicTriples P)
  (b : BaseTangent j →ₗ[ℂ] baseForms j)
  (he : ∀ x, e x = tangentClass M (β x))
  (hn : ∀ x, (β x).val.1 = (b (tangentProjection M (e x))).val)

include he hn in
theorem normalized_equivariant (a : Γ) (x y : U)
    (hc : jointClass P (β y) = jointClass P (H.τ a (β x))) :
    β y = H.τ a (β x) := by
  have hp : tangentProjection M (e y) = tangentProjection M (e x) := by
    rw [he,he]
    exact congrArg (df P) hc
  refine normalized_unique M _ _ hc ?_
  change (β y).val.1 = (β x).val.1
  rw [hn,hn,hp]

include he hn in
/-- The actual induced parameter operator is determined by classes. -/
theorem induced_equivariant (a : Γ) (x : U) :
    β (e.symm (tangentClass M (H.τ a (β x)))) = H.τ a (β x) := by
  apply H.normalized_equivariant M e β b he hn a x
  rw [← sliceCoordinates_class M,← he,e.apply_symm_apply,sliceCoordinates_class]

/-- Extension by the identity outside a chart is used only to express a
pointwise equivalence on its domain. -/
def linearAt (H : AdjointFamily P F) (a : Γ) (i : ι) (z : ℂ) : L ≃ₗ[ℂ] L := by
  classical
  exact if hz : z ∈ (j.e i).target then
    LinearEquiv.ofBijective (F a i z) ((H.symmetry a).bij i z hz)
  else LinearEquiv.refl ℂ L

omit [T2Space X] [CompactSpace X] in
theorem linearAt_apply (a : Γ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : L) :
    H.linearAt a i z u = F a i z u := by
  rw [linearAt,dite_eq_left hz]
  rfl

include he hn in
theorem class_no_reflection (a : Γ) (g : Module.End ℂ U)
    (hperiod : ∃ n : ℕ, 0 < n ∧ ∀ x, g^[n] x = x)
    (hc : ∀ x, jointClass P (β (g x)) = jointClass P (H.τ a (β x))) :
    (∀ x, tangentProjection M (e (g x)) = tangentProjection M (e x)) ∧
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  have h (x : U) := H.normalized_equivariant M e β b he hn a x (g x) (hc x)
  refine slice_no_reflection M e β b he hn g hperiod
    (fun x => by rw [h x]; rfl) (H.linearAt a) ?_ ?_
  · intro i z hz u v
    simp only [H.linearAt_apply a i z hz,(H.symmetry a).bracket i z hz]
  · intro x _
    rw [h]
    refine ⟨0,?_⟩
    intro i z hz
    simp only [H.linearAt_apply a i z hz,coefficients]
    change DbarAt (fun _ => (0 : L)) z (F a i z _ - F a i z _) ∧
      F a i z _ - F a i z _ = ⁅higgsPart P i z,(0 : L)⁆
    rw [sub_self,sub_self,lie_zero]
    exact ⟨DbarAt.zero z,rfl⟩


/-- Lift the adjoint stabilizer to the normalized slice, via the actual
quotient class of the transformed representative. -/
def parameterAction
    (H : AdjointFamily P F) (e : U ≃ₗ[ℂ] SemiharmonicTangent M)
    (β : U →ₗ[ℂ] semiharmonicTriples P) (b : BaseTangent j →ₗ[ℂ] baseForms j)
    (he : ∀ x, e x = tangentClass M (β x))
    (hn : ∀ x, (β x).val.1 = (b (tangentProjection M (e x))).val) :
    Γ →* (U ≃ₗ[ℂ] U) := by
  let k (a : Γ) : Module.End ℂ U :=
    e.symm.toLinearMap.comp ((tangentClass M).comp ((H.τ a).toLinearMap.comp β))
  have hu (x : U) : k 1 x = x := by
    change e.symm (tangentClass M (H.τ 1 (β x))) = x
    rw [map_one]
    exact (congrArg e.symm (he x).symm).trans (e.symm_apply_apply _)
  have hm (a c : Γ) (x : U) : k (a*c) x = k a (k c x) := by
    change e.symm (tangentClass M (H.τ (a*c) (β x))) =
      e.symm (tangentClass M (H.τ a (β (e.symm (tangentClass M (H.τ c (β x)))))))
    rw [map_mul,H.induced_equivariant M e β b he hn]
    rfl
  exact
    { toFun := fun a => LinearEquiv.ofLinearMap (k a) (k a⁻¹)
        (LinearMap.ext fun x => by change k a (k a⁻¹ x) = x; rw [← hm,mul_inv_cancel,hu])
        (LinearMap.ext fun x => by change k a⁻¹ (k a x) = x; rw [← hm,inv_mul_cancel,hu])
      map_one' := LinearEquiv.ext hu
      map_mul' := fun a c => LinearEquiv.ext (hm a c) }

theorem parameterAction_apply (a : Γ) (x : U) :
    β (H.parameterAction M e β b he hn a x) = H.τ a (β x) :=
  H.induced_equivariant M e β b he hn a x

/-- The representation of a finite adjoint stabilizer has no
pseudo-reflections. All identities are for the original slice directions. -/
theorem parameter_no_reflection [Finite Γ] (a : Γ) :
    let g := H.parameterAction M e β b he hn a
    (∀ x, tangentProjection M (e (g x)) = tangentProjection M (e x)) ∧
    ∀ x, g x - x ≠ 0 → ∃ y, g y - y ∉ Submodule.span ℂ {g x - x} := by
  let ρ := H.parameterAction M e β b he hn
  refine H.class_no_reflection M e β b he hn a (ρ a).toLinearMap ?_
    (fun x => congrArg (jointClass P) (H.parameterAction_apply M e β b he hn a x))
  refine ⟨orderOf a,orderOf_pos a,fun x => ?_⟩
  have eq (n : ℕ) : (ρ a).toLinearMap^[n] x = ρ (a^n) x := by
    induction n with
    | zero =>
        rw [pow_zero,map_one]
        rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply',ih,pow_succ',map_mul]
        rfl
  rw [eq,pow_orderOf_eq_one,map_one]
  rfl

end AdjointFamily

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
