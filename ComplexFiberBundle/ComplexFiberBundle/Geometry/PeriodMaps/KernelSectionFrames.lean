import ComplexFiberBundle.Geometry.PeriodMaps.FlatSectionFrames

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open scoped TensorProduct
open LocalSheaf
namespace Flat

open MovingData
variable {S X D E I : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (family : SmoothProjectiveCurves f)
  {s : S} {V : Opens S} [Fintype I]

section Elimination

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  (z : I ⊕ I → M) (L : M →ₗ[R] N)
  (hz : Function.Bijective (combineSection (R := R) z))
  (hl : Function.Bijective (combineSection (R := R) (fun i => L (z (.inl i)))))

/-- The last coordinates of a kernel vector suffice to recover its first
coordinates. This formula does not depend on any choice of splitting. -/
def rightCoordinates : LinearMap.ker L →ₗ[R] (I → R) where
  toFun x i := (LinearEquiv.ofBijective _ hz).symm x.val (.inr i)
  map_add' x y := by
    funext i
    exact congrFun (map_add (LinearEquiv.ofBijective _ hz).symm x.val y.val) (.inr i)
  map_smul' a x := by
    funext i
    exact congrFun (map_smul (LinearEquiv.ofBijective _ hz).symm a x.val) (.inr i)

include hl in
theorem rightCoordinates_bijective : Function.Bijective (rightCoordinates z L hz) := by
  let e := LinearEquiv.ofBijective (combineSection (R := R) z) hz
  let b := combineSection (R := R) (fun i => L (z (.inl i)))
  let c := combineSection (R := R) (fun i => L (z (.inr i)))
  have hd (u : I ⊕ I → R) :
      L (e u) = b (fun i => u (.inl i)) + c (fun i => u (.inr i)) := by
    change L (∑ i, u i • z i) = _
    rw [Fintype.sum_sum_type,map_add,map_sum,map_sum]
    simp only [map_smul]
    rfl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he := hd (e.symm x.val)
    rw [LinearEquiv.apply_symm_apply,LinearMap.mem_ker.mp x.property] at he
    have h₂ : (fun i => e.symm x.val (.inr i)) = 0 := hx
    rw [h₂,map_zero,add_zero] at he
    have h₁ : (fun i => e.symm x.val (.inl i)) = 0 := hl.injective (he.symm.trans (map_zero b).symm)
    apply Subtype.ext
    apply e.symm.injective
    change e.symm x.val = e.symm 0
    rw [map_zero]
    funext i
    cases i with
    | inl i => exact congrFun h₁ i
    | inr i => exact congrFun h₂ i
  · intro a
    obtain ⟨d,hd'⟩ := hl.surjective (-c a)
    let u := Sum.elim d a
    have hx : e u ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker,hd]
      change b d + c a = 0
      exact (congrArg (· + c a) hd').trans (neg_add_cancel _)
    refine ⟨⟨e u,hx⟩,?_⟩
    funext i
    exact congrFun (e.symm_apply_apply u) (.inr i)

end Elimination

variable {U' B : Opens S}

def kernelCoordinates (h : U' ≤ V)
    (a : I ⊕ I → Code (complexCoeff X) (preOpen hf.continuous V))
    (ha : Function.Bijective (onSource hf family h a)) :
    LinearMap.ker (hodgeLinear D E family hf U') →ₗ[(ring_O E).sectionRing U']
      (I → ↥((ring_O E).sectionRing U')) :=
  rightCoordinates (fun i => lifted hf family h (a i)) (hodgeLinear D E family hf U') ha

theorem kernelCoordinates_bijective (h : U' ≤ V)
    (a : I ⊕ I → Code (complexCoeff X) (preOpen hf.continuous V))
    (ha : Function.Bijective (onSource hf family h a))
    (hb : Function.Bijective (onOpen hf h (fun i => a (.inl i)))) :
    Function.Bijective (kernelCoordinates hf family h a ha) := by
  apply rightCoordinates_bijective
  simp only [lifted_image]
  exact hb

/-- Flat coefficients are recovered from sections point by point. In
particular the recovery commutes with passage to smaller opens. -/
theorem coefficients_at (h : U' ≤ V)
    (a : I → Code (complexCoeff X) (preOpen hf.continuous V))
    (ha : Function.Bijective (onSource hf family h a))
    (x : flatModule E family U') (t : ↥U') :
    coordinates hf family (h t.property) a
      (fun i => ((LinearEquiv.ofBijective _ ha).symm x i).val t) =
      (((eta_iso E (productsOfCurve family)).onOpen U') x).val t := by
  rw [← onHol_apply]
  let e := LinearEquiv.ofBijective _ ha
  change (((eta_iso E (productsOfCurve family)).onOpen U') (e (e.symm x))).val t = _
  rw [LinearEquiv.apply_symm_apply]

theorem kernelCoordinates_at (h : U' ≤ V)
    (a : I ⊕ I → Code (complexCoeff X) (preOpen hf.continuous V))
    (ha : Function.Bijective (onSource hf family h a))
    (x : LinearMap.ker (hodgeLinear D E family hf U')) (t : ↥U')
    (ht : Function.Bijective (coordinates hf family (h t.property) a)) (i : I) :
    (kernelCoordinates hf family h a ha x i).val t =
      (LinearEquiv.ofBijective _ ht).symm
        ((((eta_iso E (productsOfCurve family)).onOpen U') x.val).val t) (.inr i) := by
  rw [← coefficients_at hf family h a ha x.val t]
  exact (congrFun ((LinearEquiv.ofBijective _ ht).symm_apply_apply
    (fun j => ((LinearEquiv.ofBijective _ ha).symm x.val j).val t)) (.inr i)).symm

end Flat
end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
end
